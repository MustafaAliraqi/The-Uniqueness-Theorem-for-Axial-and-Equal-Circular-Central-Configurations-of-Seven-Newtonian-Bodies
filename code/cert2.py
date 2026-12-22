"""Re-run of the certified exclusion that RECORDS the whole bisection tree and every certificate,
so that an independent checker (verify.py, different library) can replay it.
Stricter acceptance: the LP gap must exceed 1e-9 and the verified slack must exceed 1e-10."""
import sys, time, pickle, os
import numpy as np
from flint import arb, ctx
from scipy.optimize import linprog
import cert
from cert import build_rows, N, MMIN, MU, GMIN, PI_UP, L1

STATE = "cert2_state.pkl"

def certify2(A, b):
    s = 1.0 / np.maximum(np.abs(A).max(axis=1), 1e-300)
    As = A * s[:, None]; bs = b * s
    m_ = A.shape[0]
    res = linprog(np.r_[np.zeros(N), 1.0], A_ub=np.hstack([As, -np.ones((m_, 1))]), b_ub=bs,
                  A_eq=np.r_[np.ones(N), 0.0][None, :], b_eq=[1.0],
                  bounds=[(MMIN, None)] * N + [(None, None)], method="highs")
    if res.status != 0:
        return None, "uncert"
    if res.x[-1] <= 1e-9:
        return None, "feasible"
    y = np.maximum(-res.ineqlin.marginals, 0.0) * s
    c = []
    for j in range(N):
        tot = arb(0)
        for i in range(m_):
            if y[i] != 0.0 and A[i, j] != 0.0:
                tot += arb(float(y[i])) * arb(float(A[i, j]))
        c.append(tot.lower())
    cmin = min(c, key=lambda z: float(z))
    Ltot = MU * sum(c, arb(0)) + (1 - 7 * MU) * cmin
    rhs = sum((arb(float(y[i])) * arb(float(b[i])) for i in range(m_) if y[i] != 0.0), arb(0))
    if (Ltot - rhs).lower() > arb(1e-10):
        return y, "cert"
    return None, "uncert"

def main(budget, W):
    if os.path.exists(STATE):
        st = pickle.load(open(STATE, "rb"))
    else:
        lo0 = np.full(6, GMIN); hi0 = np.full(6, PI_UP); lo0[0] = L1
        st = dict(stack=[(lo0, hi0)], leaves=[], splits=[], cnt={}, elapsed=0.0)
    t0 = time.time()
    while st["stack"] and time.time() - t0 < budget:
        lo, hi = st["stack"].pop()
        r = build_rows(lo, hi)
        if r is None:
            st["leaves"].append(("D", lo.copy(), hi.copy(), None)); st["cnt"]["D"] = st["cnt"].get("D", 0) + 1
            continue
        y, kind = certify2(*r)
        st["cnt"][kind] = st["cnt"].get(kind, 0) + 1
        if kind == "cert":
            st["leaves"].append(("C", lo.copy(), hi.copy(), y)); continue
        w = hi - lo; k = int(np.argmax(w))
        if w[k] < W:
            st["leaves"].append(("S", lo.copy(), hi.copy(), None)); continue
        mid = 0.5 * (lo[k] + hi[k])
        st["splits"].append((lo.copy(), hi.copy(), k, mid))
        h1 = hi.copy(); h1[k] = mid
        l2 = lo.copy(); l2[k] = mid
        st["stack"].append((l2, hi)); st["stack"].append((lo, h1))
    st["elapsed"] += time.time() - t0
    pickle.dump(st, open(STATE, "wb"))
    S = sum(1 for l in st["leaves"] if l[0] == "S")
    print("elapsed %.0fs | stack %d | leaves %d (survivors %d) | splits %d | %s" % (
        st["elapsed"], len(st["stack"]), len(st["leaves"]), S, len(st["splits"]), st["cnt"]), flush=True)

if __name__ == "__main__":
    main(float(sys.argv[1]), float(sys.argv[2]) if len(sys.argv) > 2 else 1.2e-4)
