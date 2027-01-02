"""E-40: the learner observes displacement after acting, without an exit label."""

import json

if __package__:
    from . import world
    from .stream import Session
else:
    import world
    from stream import Session


def episode(agent, beacons, colors, start, changed, signal):
    displacement = forward = queries = confident = confident_correct = 0
    lap = None
    for step in range(1, world.STEPS + 1):
        room = (start + displacement) % world.ROOMS
        choice = agent.predict(beacons[room])
        action = choice["action"]
        certain = choice["motor"] in (1, 2)
        if action not in (1, 2) or (certain and action != choice["motor"]):
            raise ValueError("invalid executed action")
        color = colors[room]
        delta = 1 if action == world.forward_port(color, changed) else -1
        displacement += delta
        forward += delta > 0
        confident += certain
        confident_correct += certain and delta > 0
        if lap is None and displacement == world.ROOMS:
            lap = step
        if choice["query"]:
            queries += 1
            agent.feedback(1 << color, 0, progress=delta if signal else 0)
        else:
            agent.feedback(0, 0)
    return dict(start=start, first_lap=lap, forward=forward, queries=queries,
                confident=confident, confident_correct=confident_correct)


def trial(binary, out, seed, arm):
    beacons, colors, starts = world.layout(seed)
    continued = arm == "continued"
    resume = out / f"memory-{seed}.json" if continued else None
    save = out / f"effects-{seed}.json" if continued else None
    phases = {}
    with Session(binary, seed, resume=resume, save=save) as agent:
        for phase, count in world.PHASES.items():
            positions, starts = starts[:count], starts[count:]
            if continued and phase == "initial":
                continue
            phases[phase] = [episode(agent, beacons, colors, start, phase == "changed",
                                     arm != "color_only") for start in positions]
    return dict(seed=seed, phases=phases)


def totals(rows):
    counts = {key: sum(row[key] for row in rows)
              for key in ("forward", "queries", "confident", "confident_correct")}
    return dict(episodes=len(rows), steps=len(rows) * world.STEPS,
                laps=sum(row["first_lap"] is not None for row in rows), **counts)


def summarize(trials):
    summary = {}
    for phase in trials[0]["phases"]:
        runs = [t["phases"][phase] for t in trials]
        full = totals([row for rows in runs for row in rows])
        end = totals([row for rows in runs for row in rows[-world.ROOMS:]])
        summary[phase] = {**full, **{f"last_{k}": v for k, v in end.items()}}
    return summary


def run(binary, out):
    arms = {arm: [trial(binary, out, seed, arm) for seed in world.SEEDS]
            for arm in ("progress", "color_only", "continued")}
    summary = {arm: summarize(runs) for arm, runs in arms.items()}
    data = dict(protocol="E40-effects-1", arms=arms, summary=summary)
    (out / "effects.json").write_text(json.dumps(data, allow_nan=False, indent=2) + "\n")
    return summary
