"""E-38. Exact first-confirmation probabilities under iid fair Y background.

Each pair contains 16 visits. Without a direct return, every visit can
produce a mismatch. With direct Y, only the eight pauses can do so.
The motor pattern may depend on past observations. Fresh independent
bits and balanced blocks still give a binomial error count per pair.
"""

import json
from collections import Counter
from fractions import Fraction
from math import comb


HORIZONS = (1, 2, 5, 10)


def pass_probability(bits, max_errors):
    return Fraction(sum(comb(bits, k) for k in range(max_errors + 1)), 2**bits)


def first_confirmations(bits):
    """Keep only histories that have never crossed strictly above zero."""
    e37 = pass_probability(bits // 2, 1)
    reset = pass_probability(bits, 3)
    counts = {0: 1}
    multiplicities = [comb(bits, k) for k in range(bits + 1)]
    for pairs in range(1, max(HORIZONS) + 1):
        survivors = Counter()
        for balance, count in counts.items():
            for errors, ways in enumerate(multiplicities):
                updated = balance + 4 - errors
                if updated <= 0:
                    survivors[updated] += count * ways
        counts = survivors
        if pairs not in HORIZONS:
            continue
        total = 2 ** (pairs * bits)
        remaining = sum(counts.values())
        accumulated = 1 - Fraction(remaining, total)
        pair_reset = 1 - (1 - reset) ** pairs
        assert 0 <= accumulated <= pair_reset <= 1
        if pairs == 1:
            assert accumulated == reset
        yield {
            "pairs": pairs,
            "unconfirmed_histories": remaining,
            "total_histories": total,
            "p_confirmed_accumulated": float(accumulated),
            "p_confirmed_pair_reset": float(pair_reset),
            "p_confirmed_e37": float(1 - (1 - e37) ** (2 * pairs)),
        }


def no_path_bounds(last):
    """Bound the probability of ever confirming without a direct return."""
    # For the unrestricted walk Z, E[3^Z_m] = q^m. A first crossing at m
    # requires 3^Z_m >= 3. Sum the Markov bounds for all omitted times.
    q = 3**4 * Fraction(2, 3) ** 16
    assert q == Fraction(4**8, 3**12) < 1
    tail = q ** (last["pairs"] + 1) / (3 * (1 - q))
    lower = 1 - Fraction(last["unconfirmed_histories"], last["total_histories"])
    upper = lower + tail
    assert Fraction("0.011138863") < lower <= upper < Fraction("0.011138864")
    return {
        "q": str(q),
        "omitted_probability_upper": str(tail),
        "p_ever_lower": str(lower),
        "p_ever_upper": str(upper),
        "decimal_enclosure": ["0.011138863", "0.011138864"],
    }


if __name__ == "__main__":
    no_path = list(first_confirmations(16))
    print(json.dumps({
        "no_direct_return": no_path,
        "direct_y": list(first_confirmations(8)),
        "no_direct_return_accumulated_bounds": no_path_bounds(no_path[-1]),
    }, indent=2))
