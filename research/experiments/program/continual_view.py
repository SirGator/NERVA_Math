"""Render E-40 from a verified result set, independent of the Rust runtime."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

if __package__:
    from .view import STYLE, pct, table
else:
    from view import STYLE, pct, table

LABELS = {"initial": "Erwerb", "new_pairs": "Neue Paare", "outage": "Ausfall",
          "ambiguous": "Mehrdeutigkeit", "outlier": "Einzelfehler", "sender": "Kontextwechsel",
          "motor": "Motorwechsel", "return": "Rückkehr"}
ARMS = {"full": "Integriert", "no_audit": "Nur bei Unsicherheit", "ungated": "Ohne Lernfreigabe",
        "no_consolidation": "Ohne Konsolidierung", "random_budget": "Zufällige Verteilung"}


def verified(out):
    manifest = json.loads((out / "manifest.json").read_text())
    for name, value in manifest.items():
        if Path(name).name != name or sha256((out / name).read_bytes()).hexdigest() != value:
            raise ValueError(f"mismatched result: {name}")
    def load(name):
        if name not in manifest:
            raise ValueError(f"unlisted result: {name}")
        return json.loads((out / name).read_text())
    s = load("summary.json")
    if s["protocol"] != "E40-1":
        raise ValueError("wrong protocol")
    for seed, check in zip(s["seeds"], s["restarts"], strict=True):
        for stem in ("memory", "resumed"):
            if manifest[f"{stem}-{seed}.json"] != check["sha256"]:
                raise ValueError("restart divergence")
        for tick in check["cuts"]:
            if load(f"cut-{seed}-{tick}.json")["tick"] != tick:
                raise ValueError("wrong checkpoint tick")
    return s, [load(f"records-{seed}.json") for seed in s["seeds"]]


def fraction(rows, k, field):
    return sum(row[k] for row in rows) / sum(row[field] for row in rows)


def plot(series, key):
    # One column per complete epoch. A bar's title gives the exact block value.
    values = [[r for r in run["full"] if r["phase"] == key] for run in series]
    width = 864 / len(values[0])
    bars = []
    for i, block in enumerate(zip(*values, strict=True)):
        for top, color, metric, name in [(0, "#167065", "correct", "Richtig"),
                                          (76, "#a5562d", "requests", "Anfragen")]:
            v = fraction(block, metric, "steps")
            x, y = 112 + i * width, top + 60*(1-v)
            bars.append(f'<rect x="{x:.2f}" y="{y:.2f}" width="{width-1}" height="{60*v:.2f}" '
                        f'fill="{color}"><title>Block {i+1} · {name} {pct(v)}</title></rect>')
    return f'''<svg viewBox="0 0 980 142" role="img" aria-label="Treffer und Anfragen je Block">
    <path d="M112 0H976V60H112Z M112 76H976V136H112Z" fill="#ecf1f0"/>
    <text y="38">Treffer</text><text y="114">Anfragen</text>{"".join(bars)}</svg>'''


def render(out):
    s, runs = verified(out)
    full = s["phases"]["full"]
    phases = [v["total"] for v in full.values()]
    steps = sum(row["steps"] for row in phases)
    formatted_steps = f"{steps:,}".replace(",", ".")
    rate = pct(fraction(phases, "correct", "steps"))
    ask = pct(fraction(phases, "requests", "steps"))
    html = [f'''<!doctype html><html lang="de"><meta charset="utf-8">
    <meta name="viewport" content="width=device-width, initial-scale=1">
    <title>E-40 · Dauerlernen im Verbund</title><style>{STYLE}
    svg{{display:block;width:100%;margin:1em 0;fill:#37525c}}article{{display:flex;flex-wrap:wrap;gap:2em}}
    strong{{font-size:1.75em;display:block;letter-spacing:-.03em}}article div{{color:#11665a}}
    </style><main><header><b>NERVA / E-40</b><h1>Ein Netz lernt weiter</h1>
    <p>Je ein Zustand pro Seed. Die nächste Entscheidung fällt vor der zugehörigen
    Rückmeldung. Auch Fehler während des Umlernens zählen.</p></header>
    <section><article><div><strong>{formatted_steps}</strong>Entscheidungen</div>
    <div><strong>{rate}</strong>richtig</div><div><strong>{ask}</strong>Nachfragen</div>
    <div><strong>{len(s["seeds"])}/{len(s["seeds"])}</strong>Endzustände identisch</div></article>
    <p style="margin-top:1.3em">Jeweils {s["restarts"][0]["steps"]} Schritte, zwei Neustarts.
    Die Hauptläufe und ihre Wiederholungen stimmen nach dem Laden bytegenau überein.
    Die Wiederholungen zählen nicht zum Umfang.</p></section>''']
    html.append('''<section><h2>Was beim Wechsel geschieht</h2>
    <p>Die beiden Reihen zeigen pro Block den Anteil richtiger Motorantworten und
    den Anteil der Nachfragen. Die volle Höhe entspricht jeweils 100 %.</p>''')
    for key in LABELS:
        v = full[key]
        hits = v["total"]["correct"]
        count = v["total"]["steps"]
        opened = " open" if key == "sender" else ""
        html.append(f'<details{opened}><summary>{LABELS[key]} · {hits}/{count} richtig</summary>'
                    + plot(runs, key) + '</details>')
    html.append('</section><section><h2>Gemeinsamer Vergleich über die ersten acht Phasen</h2>')
    rows = []
    for key, label in ARMS.items():
        panel = [s["phases"][key][phase]["total"] for phase in LABELS]
        stable = s["phases"][key]["sender"]["total"]
        rows.append([label, pct(fraction(panel, "correct", "steps")),
                     sum(r["requests"] for r in panel), sum(r["reports"] for r in panel),
                     f'{stable["stable_correct"]}/{stable["stable"]}'])
    html.append(table(["Verfahren", "Treffer", "Anfragen", "Rückmeldungen", "Unveränderte Fälle¹"], rows))
    html.append('''<small>¹ Während des Kontextwechsels. Die Varianten ohne Lernfreigabe und ohne
    Konsolidierung erhielten die Rückmeldungen des integrierten Netzes, unabhängig
    von den eigenen Anfragen. Zufall verteilt dieselbe Anzahl innerhalb des Blocks.</small></section>''')
    if s["cycles"]:
        html.append('''<section><h2>Wiederholte Wechsel im integrierten Netz</h2>
        <p>Treffer in Prozent über je 64 Blöcke. Die letzte Spalte fasst die letzten
        acht Blöcke jeder der vier Phasen zusammen.</p>''')
        rows = []
        names = ("sender", "motor", "return", "outage")
        for i in range(s["cycles"]):
            panel = [full[f"{i:02d}-{name}"] for name in names]
            rows.append([str(i+1), *[v["total"]["correct"]/v["total"]["steps"] for v in panel],
                         fraction([r["tail"] for r in panel], "correct", "steps")])
        html.append(table(["Zyklus", *[LABELS[k] for k in names], "Phasenenden"], rows, chart=True))
        html.append('</section><section><h2>Nach langen Pausen</h2>')
        rows = []
        for period in (16, 1024):
            for mode in ("leaky", "full"):
                visits = [v for trial in s["sparse"] if trial["mode"] == mode and trial["period"] == period
                          for v in trial["visits"]]
                rows.append([period, "Nur Prüfzelle" if mode == "leaky" else "Mit erholtem Kontakt",
                             len(visits), sum(v["query"] for v in visits), sum(v["correct"] for v in visits)])
        html.append(table(["Abstand", "Prüfung", "Besuche", "Anfragen", "Treffer"], rows))
        html.append('<p>Der Kontakt erholt sich zwischen zwei Besuchen. Nach langer Abwesenheit löst er bei jeder Wiederkehr eine weitere Anfrage aus.</p></section>')
    html.append('<section><h2>Vom Zeichenstrom in den Rundgang</h2>')
    t = s["transfers"]
    html.append(f'''<p>Ohne weitere Rückmeldung gelangen {sum(x["laps"] for x in t)} von
    {sum(x["episodes"] for x in t)} Runden bei bekannten Paaren. Als ein drittes Zeichen
    die richtige Antwort bestimmte, blieben {pct(fraction(t, "hidden_hits", "hidden_steps"))}
    Treffer. Der Kontextspeicher sieht nur die letzten beiden Zeichen.</p>
    <p>Nach einer Änderung der Ausgänge gibt jede Zeile einen eigenen Versuch wieder.
    Eine Runde erfordert 16 Räume Nettovorsprung in 24 Schritten.</p>''')
    rows = []
    for label, src in [("Nur bei Unsicherheit", s["world"]["no_audit"]),
                       ("Ausgang gemeldet", s["world"]["full"]),
                       ("Nur Farbe", s["effects"]["color_only"]),
                       ("Farbe und Bewegung", s["effects"]["progress"]),
                       ("Gespeichertes Netz und Bewegung", s["effects"]["continued"])]:
        r = src["changed"]
        rows.append([label, f'{r["laps"]}/{r["episodes"]}', r["queries"],
                     f'{r["last_laps"]}/{r["last_episodes"]}'])
    html.append(table(["Information / Kontrolle", "Runden", "Anfragen", "Letzte 16 je Seed"], rows))
    html.append('''<small>Bei zwei gegensätzlichen Ausgängen bestimmen eigene Handlung und
    Bewegungsrichtung den richtigen Ausgang vollständig. Die oberen beiden Versuche
    warten bei Unsicherheit. Die unteren drei probieren dann den ersten Ausgang.</small>
    </section></main></html>''')
    return "".join(html)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    folder = parser.parse_args().out
    report = folder / "continual.html"
    report.write_text(render(folder))
    print(report)
