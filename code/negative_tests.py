"""Negative tests for verify.py: it must reject wrong input.

usage (from the code/ directory, after cert2.py has written cert2_state.pkl):  python3 negative_tests.py
  1. multipliers taken from 1500 other boxes are not accepted on the box containing the true solution
  2. a bisection tree with one leaf removed is detected
"""
import math
import random

import verify as v


def main():
    st = v.load()
    g = 2 * math.pi / 7
    hit = [leaf for leaf in st["leaves"] if all(leaf[1][k] <= g <= leaf[2][k] for k in range(6))]
    v.require(hit and all(leaf[0] == "S" for leaf in hit), "the regular heptagon is not in a kept box")
    _, lo, hi, _ = hit[0]

    certs = [leaf for leaf in st["leaves"] if leaf[0] == "C"]
    chosen = random.Random(1).sample(certs, 1500)

    # positive control: the checker does accept a certificate on its own box
    _, lo0, hi0, y0 = chosen[0]
    v.require(v.cert_ok(lo0, hi0, y0)[0], "positive control rejected")

    rows = v.rows_for(lo, hi)
    original = v.rows_for
    v.rows_for = lambda a, b: rows  # same box every time, so build its rows only once
    accepted = sum(v.cert_ok(lo, hi, leaf[3])[0] for leaf in chosen)
    v.rows_for = original
    v.require(accepted == 0, "%d foreign certificates accepted on the true solution" % accepted)
    print("foreign certificates: %d tried, 0 accepted" % len(chosen))

    broken = dict(st, leaves=st["leaves"][:1000] + st["leaves"][1001:])
    try:
        v.check_tree(broken)
    except SystemExit:
        print("removed leaf detected")
    else:
        v.require(False, "removed leaf not detected")
    print("NEGATIVE TESTS OK")


if __name__ == "__main__":
    main()
