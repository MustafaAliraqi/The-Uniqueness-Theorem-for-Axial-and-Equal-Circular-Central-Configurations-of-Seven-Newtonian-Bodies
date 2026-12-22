"""
Certified exclusion stage (resumable).

Every box excluded here carries a verified certificate:
  * coefficients of the relaxed linear system are rigorous (python-flint balls, rounded outward to doubles);
  * infeasibility of  { m_j >= 1/64, sum m_j = 1,  T-rows, radial rows, centre-of-mass rows }
    is certified by a non-negative multiplier vector y (found in floating point by HiGHS, then
    re-checked with ball arithmetic on the exact double data):
        min_{m in polytope} (y^T A) m  >  y^T b .
  * the domain tests (symmetry reduction, minimum gap) are done with ball arithmetic too.
Anything not certified is simply bisected further, so soundness never depends on the float LP.
Usage:  python3 cert.py <time_budget_s> [W]     (state in cert_state.pkl)
"""
import sys, time, pickle, os
import numpy as np
from flint import arb, ctx
from scipy.optimize import linprog

ctx.prec = 100
PI = arb.pi()
TWO_PI = 2 * PI
N = 7
GMIN = 2.6e-4          # (2 pi/7)/15^3 = 2.66e-4  (gap lemma, needs m_i > 1/64)
PI_UP = 3.1416
L1 = 0.8975            # < 2 pi / 7
MMIN = 1.0 / 64
MARGIN = 1e-7
STATE = "cert_state.pkl"
MU = arb(1) / 64


def dn(x):
    return float(np.nextafter(float(x.lower()), -np.inf))


def up(x):
    return float(np.nextafter(float(x.upper()), np.inf))


def Bball(d):   # d in (0, 2pi):  B(d) = cos(d/2) / (4 sin^2(d/2))
    h = d / 2
    s = h.sin()
    return h.cos() / (4 * s * s)


def Rball(d):
    return 1 / (4 * (d / 2).sin())


def build_rows(lo, hi):
    """returns (A, b) of the relaxed system (as doubles) or None if domain tests exclude the box"""
    A_lo = [arb(float(x)) for x in lo]
    A_hi = [arb(float(x)) for x in hi]
    s_lo = sum(A_lo, arb(0)); s_hi = sum(A_hi, arb(0))
    g7hi = up(TWO_PI - s_lo); g7lo = max(dn(TWO_PI - s_hi), GMIN)
    if g7hi < GMIN or g7lo > hi[0] or np.any(lo[1:] > hi[0]) or lo[0] >= PI_UP or hi[1] < g7lo:
        return None
    Bl = np.zeros((N, N)); Bh = np.zeros((N, N)); Rl = np.zeros((N, N)); Rh = np.zeros((N, N))
    for i in range(N):
        for j in range(i + 1, N):
            Dlo = sum(A_lo[i:j], arb(0)); Dhi = sum(A_hi[i:j], arb(0))
            # The arc is also 2*pi minus the complementary gaps (all >= their lower bounds, incl. g_7).
            # Without this clipping an upper bound >= 2*pi made B and R bounds WRONG (bug found in review).
            comp_lo = sum(A_lo[:i], arb(0)) + sum(A_lo[j:6], arb(0)) + arb(g7lo)
            comp_hi = sum(A_hi[:i], arb(0)) + sum(A_hi[j:6], arb(0)) + arb(g7hi)
            U = TWO_PI - comp_lo
            if U.upper() < Dhi.upper():
                Dhi = U
            L = TWO_PI - comp_hi
            if L.lower() > Dlo.lower():
                Dlo = L
            if not (Dhi.upper() < TWO_PI.lower() and Dlo.lower() > 0):
                raise RuntimeError("arc bound outside (0, 2pi)")
            bl = dn(Bball(Dhi)); bh = up(Bball(Dlo))
            Bl[i, j] = bl; Bh[i, j] = bh; Bl[j, i] = -bh; Bh[j, i] = -bl
            r1 = Rball(Dlo); r2 = Rball(Dhi)
            rh = max(up(r1), up(r2))
            if Dhi.upper() <= PI.lower():
                rl = dn(r2)
            elif Dlo.lower() >= PI.upper():
                rl = dn(r1)
            else:
                rl = 0.25
            Rl[i, j] = Rl[j, i] = rl; Rh[i, j] = Rh[j, i] = rh
    cl = np.zeros(N); ch = np.zeros(N); sl = np.zeros(N); sh = np.zeros(N)
    cum_lo = arb(0); cum_hi = arb(0)
    for j in range(N):
        if j > 0:
            cum_lo += A_lo[j - 1]; cum_hi += A_hi[j - 1]
        Th = cum_lo.union(cum_hi)
        c = Th.cos(); s = Th.sin()
        cl[j] = dn(c); ch[j] = up(c); sl[j] = dn(s); sh[j] = up(s)
    rows = []
    for i in range(N):
        rows.append(Bl[i]); rows.append(-Bh[i])
    for i in range(N):
        for k in range(N):
            if i != k:
                rows.append(Rl[i] - Rh[k])
    rows.append(cl); rows.append(-ch); rows.append(sl); rows.append(-sh)
    A = np.array(rows)
    b = np.full(len(rows), MARGIN)
    return A, b


def certify(A, b):
    """phase-1 LP for a multiplier vector; verify the certificate in ball arithmetic. returns bool"""
    s = 1.0 / np.maximum(np.abs(A).max(axis=1), 1e-300)
    As = A * s[:, None]; bs = b * s
    m_ = A.shape[0]
    Aub = np.hstack([As, -np.ones((m_, 1))])
    res = linprog(np.r_[np.zeros(N), 1.0], A_ub=Aub, b_ub=bs,
                  A_eq=np.r_[np.ones(N), 0.0][None, :], b_eq=[1.0],
                  bounds=[(MMIN, None)] * N + [(None, None)], method="highs")
    if res.status != 0:
        return False, False
    if res.x[-1] <= 1e-12:
        return False, True      # (relaxation feasible) -> survives
    y = np.maximum(-res.ineqlin.marginals, 0.0) * s
    # certificate check with exact doubles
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
    ok = (Ltot - rhs).lower() > 0
    return bool(ok), False


def process(lo, hi):
    r = build_rows(lo, hi)
    if r is None:
        return "domain"
    ok, feas = certify(*r)
    if ok:
        return "cert"
    return "feasible" if feas else "uncert"


def main(budget, W):
    if os.path.exists(STATE):
        st = pickle.load(open(STATE, "rb"))
    else:
        lo0 = np.full(6, GMIN); hi0 = np.full(6, PI_UP); lo0[0] = L1
        st = dict(stack=[(lo0, hi0)], final=[], cnt=dict(domain=0, cert=0, feasible=0, uncert=0), elapsed=0.0)
    t0 = time.time()
    while st["stack"] and time.time() - t0 < budget:
        lo, hi = st["stack"].pop()
        res = process(lo, hi)
        st["cnt"][res] = st["cnt"].get(res, 0) + 1
        if res in ("domain", "cert"):
            continue
        w = hi - lo
        k = int(np.argmax(w))
        if w[k] < W:
            st["final"].append((lo, hi)); continue
        mid = 0.5 * (lo[k] + hi[k])
        h1 = hi.copy(); h1[k] = mid
        l2 = lo.copy(); l2[k] = mid
        st["stack"].append((l2, hi)); st["stack"].append((lo, h1))
    st["elapsed"] += time.time() - t0
    pickle.dump(st, open(STATE, "wb"))
    print("elapsed %.0fs | stack %d | survivors %d | counts %s" % (
        st["elapsed"], len(st["stack"]), len(st["final"]), st["cnt"]), flush=True)


if __name__ == "__main__":
    main(float(sys.argv[1]), float(sys.argv[2]) if len(sys.argv) > 2 else 1.2e-4)
