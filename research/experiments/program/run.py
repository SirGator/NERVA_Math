"""E-39. Run independent research tracks, with a Lean-generated paired grid."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
from itertools import product
import io
import json
import math
from pathlib import Path
import shutil
from statistics import mean
import subprocess
import sys
import tarfile
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
MATH = HERE.parents[2]
ROOT = MATH.parent
sys.path.insert(0, str(HERE.parent))
from run_active_scaling import build

BASE = "47e119ca68ebeee8a6db68bd8751ebdb49b1de26"
SOURCE = ROOT / "NERVA/examples/research_program.rs"
MODELS = "ABCDEF"
TOPOLOGIES = ("single", "isolated", "ring4", "ring12", "ring24")
DISCOVERY = (101, 103, 107)
HOLDOUT = (109, 113, 127, 131, 137, 139, 149)
CASCADE = (151, 157, 163)
PROTECTION = (167, 173, 179)
OBJECTIVES = ("acquisition", "retention", "after_outlier", "switch_accuracy", "switch_area")


def save(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, allow_nan=False, indent=2) + "\n")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def decode(table):
    projection = {}
    for line in table.splitlines():
        model, c, p, ac, ap = line.split()
        request = model, int(c), int(p)
        if request in projection:
            raise ValueError(f"duplicate Lean row {request}")
        mapped = model, int(ac), int(ap)
        if mapped != (model, int(c) if model in "DF" else 2, int(p) if model in "EF" else 2):
            raise ValueError(f"mismatched active parameters for {request}")
        projection[request] = mapped
    effective = sorted(set(projection.values()))
    if (set(projection) != set(product(MODELS, (2, 4), (2, 4))) or len(effective) != 11
            or any(projection.get(k) != k for k in effective)):
        raise ValueError("invalid projection table")
    return projection, effective


def proof_plan(out):
    subprocess.run(["lake", "build", "+Research.LocalDynamics.ParallelProgram"], cwd=MATH, check=True)
    table = subprocess.check_output(["lake", "env", "lean", "--run", HERE / "Plan.lean"],
                                    cwd=MATH, text=True)
    projection, effective = decode(table)
    (out / "projection.txt").write_text(table)
    size = len(TOPOLOGIES) * (len(DISCOVERY) + len(HOLDOUT))
    report = {"track": "A", "status": "ok", "source": "Research.LocalDynamics.ParallelProgram",
              "summary": {"requested": len(projection)*size, "effective": len(effective)*size},
              "discovery": DISCOVERY, "holdout": HOLDOUT, "topologies": TOPOLOGIES,
              "effective": effective}
    save(out / "A.json", report)
    return report


def command(config, topology, seed):
    return " ".join(map(str, (*config, topology, seed)))


def execute(binary, specs, jobs, *flags):
    def batch(lines):
        output = subprocess.check_output([binary, *flags], text=True, input="\n".join(lines)+"\n")
        rows = [json.loads(line) for line in output.splitlines()]
        if [row["request"] for row in rows] != lines:
            raise ValueError("missing, reordered or duplicate result")
        return rows
    with ThreadPoolExecutor(jobs) as pool:
        groups = pool.map(batch, [specs[i::jobs] for i in range(min(jobs,len(specs)))])
        return sorted([row for group in groups for row in group], key=lambda r:r["request"])


def validate(rows, configurations, seeds):
    expected = {command(c, t, s) for c, t, s in product(configurations,TOPOLOGIES,seeds)}
    if len(rows) != len(expected) or {r["request"] for r in rows} != expected:
        raise ValueError("incomplete or duplicated paired design")
    starts = {}
    for row in rows:
        model, c, p, top, seed = row["request"].split()
        x = row["metrics"]
        fingerprint = (x["initial_weight_quarters"], x["mapping"], x["edges"])
        if starts.setdefault((top,seed),fingerprint) != fingerprint:
            raise ValueError("unmatched initial conditions")
        if (x["cells"] != dict(zip(TOPOLOGIES,(10,40,40,120,240)))[top]
                or len(x["acquisition_curve"])!=8 or len(x["reversal_curve"])!=12
                or not math.isclose(x["selection_score"], mean(x[k] for k in OBJECTIVES))
                or not all(0<=x[k]<=1 for k in OBJECTIVES)
                or (model in "CDEF" and x["gap_drift"] != 0)
                or (top == "isolated" and x["transfer"] != 0)):
            raise ValueError(f'invalid trial: {row["request"]}')


def choose(rows, configurations):
    winners = []
    for model in MODELS:
        def key(config):
            scores = [row["metrics"]["selection_score"] for row in rows
                      if row["request"].split()[:3] == list(map(str, config))]
            return -mean(scores), *config[1:]
        winners.append(min((c for c in configurations if c[0]==model), key=key))
    return winners


def metrics(values):
    keys = (*OBJECTIVES, "unaffected", "selection_score", "null_choice", "null_conflict", "null_silent", "final_conflict")
    result = {k:mean(r[k] for r in values if r[k] is not None)
              for k in keys if any(r[k] is not None for r in values)}
    for k in ("transfer", "transfer_after"):
        selected = [r[k] for r in values if r[k] is not None]
        if selected:
            result[k] = mean(selected)
    for k in ("epochs_to_learn","epochs_to_adapt"):
        successful = [r[k] for r in values if r[k] is not None]
        result[k] = mean(successful) if successful else None
        result[k+"_completed"] = len(successful)
    result.update(n=len(values), silent_spikes=sum(x["quiet_spikes"] for x in values),
                  spikes_per_unit=mean(x["spikes"]/x["units"] for x in values),
                  peak_per_unit=max(x["peak_spikes_per_slot"]/x["units"] for x in values))
    for k in ("gap_drift","disabled","revived","dormant_after_training","active_final"):
        result[k+"_per_contact"] = mean(x[k]/x["contacts"] for x in values)
    return result


def summarize(rows):
    by_model, by_geometry, by_seed = {}, {}, {}
    for model in MODELS:
        panel = [(r["request"].split(), r["metrics"]) for r in rows if r["request"][0]==model]
        by_model[model] = metrics([v for _, v in panel])
        by_geometry[model] = {top:metrics([v for k,v in panel if k[3]==top]) for top in TOPOLOGIES}
        by_seed[model] = {s:mean(v["selection_score"] for k,v in panel if int(k[4])==s)
                          for s in HOLDOUT}
    return by_model, by_geometry, by_seed


def cascade(out, binary, configs, jobs):
    # The receiver never gets a direct cue in training. Local frozen
    # readouts separate a bad relay from a damaged downstream mapping.
    specs = [command(c,top,seed) for c,top,seed in product(configs,TOPOLOGIES[1:],CASCADE)]
    print(f"cascade: {len(specs)}",flush=True)
    rows = execute(binary,specs,jobs,"--cascade")
    for row in rows:
        top = row["request"].split()[3]
        x = row["metrics"]
        if (x["quiet_spikes"] or any(len(x[k]) != 24 for k in ("source","receiver","chain","received"))
                or any(not 0 <= v <= 1 for k in ("source","receiver","chain") for v in x[k])
                or (top == "isolated" and any(x["received"] + x["chain"] + x["receiver"]))):
            raise ValueError(f'invalid cascade response: {row["request"]}')
    save(out/"cascade.json", rows)
    panel = {}
    for model in MODELS:
        linked = [r["metrics"] for r in rows if r["request"][0]==model and "ring" in r["request"]]
        panel[model] = {
            "n_linked":len(linked),
            "chain_acquired":mean(x["chain"][11] for x in linked),
            "chain_reversed":mean(x["chain"][23] for x in linked),
            "receiver_min_after_switch":mean(min(x["receiver"][12:]) for x in linked),
            "source_reversed":mean(x["source"][23] for x in linked),
            "chain_reversal_area":mean(mean(x["chain"][12:]) for x in linked),
        }
    return {"runs":len(rows),"seeds":CASCADE,"linked":panel}


def protection(out, binary, configs, jobs):
    intrinsic = [cfg for cfg in configs if cfg[0] in "CDEF"]
    specs = [command(c,top,seed) for c,top,seed in product(intrinsic,TOPOLOGIES[2:],PROTECTION)]
    rows = execute(binary,specs,jobs,"--protect")
    arms = ("sender","sender_gate","receiver","receiver_gate","late","late_gate",
            "early_tolerant","aligned_tolerant","late_tolerant")
    for row in rows:
        records = row["metrics"]
        if set(records) != set(arms):
            raise ValueError(f'missing arm: {row["request"]}')
        for name, x in records.items():
            baseline = records["receiver" if name.startswith("receiver") else "sender"]
            if (x["quiet_spikes"] or x["source"] != baseline["source"]
                    or x["received"] != baseline["received"]):
                raise ValueError(f'unmatched upstream input: {row["request"]} {name}')
    save(out/"protection.json",rows)
    summary = {}
    for model in "CDEF":
        summary[model] = {}
        for arm in arms:
            xs = [r["metrics"][arm] for r in rows if r["request"][0]==model]
            summary[model][arm] = {
                "retained_all":sum(min(x["receiver"][12:])==1 for x in xs),
                "chain_acquired":mean(x["chain"][11] for x in xs),
                "chain_reversed":mean(x["chain"][23] for x in xs),
                "mean_hits_after_change":mean(sum(x["chain"][12:]) for x in xs),
            }
    return {"runs":len(rows)*len(arms),"pairs":len(rows),"seeds":PROTECTION,"models":summary}


def neural(out, plan, jobs):
    configs = plan["effective"]
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)
        data = subprocess.check_output(["git","archive",BASE,"Cargo.toml","Cargo.lock","src","examples"],
                                       cwd=ROOT/"NERVA")
        with tarfile.open(fileobj=io.BytesIO(data)) as archive:
            archive.extractall(path, filter="data")
        shutil.copyfile(SOURCE,path/"examples"/SOURCE.name)
        binary = build(path,"research_program")
        # A separate seed checks every rejected combination against its Lean
        # representative before the discovery and holdout seeds are used.
        projection,_ = decode((out/"projection.txt").read_text())
        audit = execute(binary,[command(c,"single",97) for c in projection],jobs)
        data = {r["request"]:r["metrics"] for r in audit}
        for c,canonical in projection.items():
            if data[command(c,"single",97)] != data[command(canonical,"single",97)]:
                raise ValueError("Lean and Rust projections disagree")
        def stage(name, settings, seeds):
            specs = [command(c,top,seed) for c,top,seed in product(settings,TOPOLOGIES,seeds)]
            print(f"{name}: {len(specs)}",flush=True)
            rows = execute(binary,specs,jobs)
            validate(rows,settings,seeds)
            save(out/(name+".json"),rows)
            return rows

        discovery = stage("discovery",configs,DISCOVERY)
        winners = choose(discovery,configs)
        save(out/"selection.json",winners)
        test = stage("holdout",winners,HOLDOUT)
        with ThreadPoolExecutor(2) as pool:
            linked = pool.submit(cascade,out,binary,winners,max(1,jobs//2))
            guarded = protection(out,binary,winners,jobs-jobs//2)
            cascades = linked.result()
    overall, by_top, by_seed = summarize(test)
    report = {"track":"BC","status":"ok","source":{"nerva":BASE,"adapter_sha256":digest(SOURCE)},
              "summary":{"discovery":len(discovery),"holdout":len(test),"projection_controls":len(audit),
                         "selected":winners,"models":overall,"cascade":cascades,"protection":guarded},
              "by_topology":by_top,"selection_score_by_seed":by_seed}
    save(out/"BC.json",report)
    return report


def external(out,track,args):
    cmd = [sys.executable,"-B",HERE/("sensory.py" if track=="D" else "tokens.py"),
           "--out",out/f"{track}.json"]
    if track=="D":
        if args.live:
            cmd.append("--live")
        elif args.guest_result:
            cmd.extend(["--guest-result",args.guest_result.resolve()])
    else:
        cmd.extend(["--raw",out/"tokens.tsv"])
    subprocess.run(cmd,check=True)
    doc=json.loads((out/f"{track}.json").read_text())
    if doc.get("track")!=track or doc.get("status")!="ok":
        raise ValueError(f"invalid {track} result")
    return doc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,required=True,help="new output directory")
    parser.add_argument("--tracks",nargs="+",choices=["A","BC","D","E"],default=["A","BC","D","E"])
    parser.add_argument("--jobs",type=int,default=4,choices=range(1,17))
    group=parser.add_mutually_exclusive_group()
    group.add_argument("--live",action="store_true",help="run a fresh isolated Debian trial")
    group.add_argument("--guest-result",type=Path,help="ingest an existing guest result")
    args=parser.parse_args()
    tracks=set(args.tracks)
    if "BC" in tracks:
        tracks.add("A")
    if "D" not in tracks and (args.live or args.guest_result):
        parser.error("Debian options require D")
    out=args.out.resolve()
    out.mkdir(exist_ok=False,parents=True)
    results,failures={},{}
    with ThreadPoolExecutor(3) as pool:
        tasks={pool.submit(external,out,t,args):t for t in tracks.intersection({"D","E"})}
        if "A" in tracks:
            tasks[pool.submit(proof_plan,out)]="A"
        while tasks:
            task=next(as_completed(tasks))
            name=tasks.pop(task)
            try:
                doc=task.result()
                results[name]={k:doc[k] for k in ("source","summary","status")}
                if name=="A" and "BC" in tracks:
                    tasks[pool.submit(neural,out,doc,args.jobs)]="BC"
            except Exception as error:
                failures[name]=str(error)
                if name=="A" and "BC" in tracks:
                    failures["BC"]="missing Lean projection"
            save(out/"summary.json",{"tracks":results,"failures":failures})
    save(out/"sources.json",{
        str(p.relative_to(ROOT)):digest(p) for p in [
            HERE/"run.py",HERE/"Protocol.md",HERE/"Plan.lean",HERE/"sensory.py",HERE/"tokens.py",
            MATH/"research/lean/Research/LocalDynamics/ParallelProgram.lean",SOURCE,
            ROOT/"Nerva_Tokens/examples/active_information/retention.rs"
        ] if p.is_file()
    })
    save(out/"manifest.json",{f.name:digest(f) for f in sorted(out.iterdir()) if f.is_file()})
    if failures:
        raise SystemExit(failures)
    print(out/"summary.json")


if __name__=="__main__":
    main()
