"""E-40: drive the same online learner through a closed loop of branching rooms."""

import json
from math import comb
from random import Random

ROOMS = 16
STEPS = 24
SEEDS = (401, 409, 419)
MODES = ("full", "no_audit")
PHASES = {"initial": 48, "changed": 64}


def layout(seed):
    """All sixteen ordered pairs, balanced colors, same starts for both agents."""
    rng = Random(40000 + seed)
    beacons = list(range(ROOMS))
    colors = list(range(4)) * 4
    rng.shuffle(beacons)
    rng.shuffle(colors)
    starts = [room for _ in range(sum(PHASES.values()) // ROOMS)
              for room in rng.sample(range(ROOMS), ROOMS)]
    return [list(divmod(b, 4)) for b in beacons], colors, starts


def forward_port(color, changed):
    # After the switch only rooms of colors 1 and 3 swap their exits.
    ports = (1, 2, 2, 1) if changed else (1, 1, 2, 2)
    return ports[color]


def episode(agent, beacons, colors, start, changed):
    progress = forward = backward = queries = 0
    lap = None
    for step in range(1, STEPS + 1):
        room = (start + progress) % ROOMS
        choice = agent.predict(beacons[room])
        color = colors[room]
        port = forward_port(color, changed)
        if choice["motor"] == port:
            forward += 1
            progress += 1
        elif choice["motor"] in (1, 2):
            backward += 1
            progress -= 1
        if lap is None and progress == ROOMS:
            lap = step
        # The decision has taken effect. Report the departed room if queried.
        if choice["query"]:
            queries += 1
            agent.feedback(1 << color, port)
        else:
            agent.feedback(0, 0)
    return dict(start=start, first_lap=lap, forward=forward, backward=backward,
                stayed=STEPS - forward - backward, queries=queries)


def trial(agent, seed):
    beacons, colors, starts = layout(seed)
    positions = iter(starts)
    phases = {}
    for phase, count in PHASES.items():
        rows = [episode(agent, beacons, colors, next(positions), phase == "changed")
                for _ in range(count)]
        perfect = 0
        first = None
        for i, row in enumerate(rows, 1):
            perfect = perfect + 1 if row["forward"] == STEPS else 0
            if perfect == ROOMS:
                first = i
                break
        phases[phase] = dict(episodes=rows, first_16_perfect_end=first)
    return dict(seed=seed, beacons=beacons, colors=colors, phases=phases)


def summarize(trials):
    result = {}
    for phase in PHASES:
        runs = [t["phases"][phase] for t in trials]
        rows = [row for r in runs for row in r["episodes"]]
        tail = [row for r in runs for row in r["episodes"][-ROOMS:]]
        result[phase] = {
            "episodes": len(rows),
            "laps": sum(row["first_lap"] is not None for row in rows),
            "last_episodes": len(tail),
            "last_laps": sum(row["first_lap"] is not None for row in tail),
            "last_forward": sum(row["forward"] for row in tail),
            "last_steps": len(tail) * STEPS,
            "first_16_perfect_end": [r["first_16_perfect_end"] for r in runs],
            "queries": sum(row["queries"] for row in rows),
            "steps": len(rows) * STEPS,
        }
    return result


def run(binary, out):
    if __package__:
        from .stream import Session
    else:
        from stream import Session

    arms = {}
    for mode in MODES:
        arms[mode] = []
        for seed in SEEDS:
            with Session(binary, seed, mode) as agent:
                arms[mode].append(trial(agent, seed))
    # For the symmetric walk, reflect paths after the first visit to +16.
    boundary = (STEPS + ROOMS) // 2
    chance = (comb(STEPS, boundary)
              + 2 * sum(comb(STEPS, i) for i in range(boundary + 1, STEPS + 1))) / 2**STEPS
    summary = {mode: summarize(runs) for mode, runs in arms.items()}
    summary["random_lap_probability"] = chance
    data = dict(protocol="E40-loop-1", seeds=SEEDS, rooms=ROOMS, steps=STEPS,
                arms=arms, summary=summary)
    (out / "world.json").write_text(json.dumps(data, allow_nan=False, indent=2) + "\n")
    return summary
