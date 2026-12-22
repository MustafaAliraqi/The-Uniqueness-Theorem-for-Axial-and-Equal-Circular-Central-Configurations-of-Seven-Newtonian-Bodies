"""
Independent re-verification of the certified exclusion (does NOT import flint, scipy, or cert.py).
Libraries: mpmath (interval arithmetic, `iv`) and Python's exact Fractions.

  python3 verify.py tree            replay the bisection tree: leaves tile the root box exactly
  python3 verify.py domain          every 'D' leaf violates the domain constraints
  python3 verify.py cert <seconds>  every 'C' leaf: rebuild the relaxed system with mpmath intervals,
                                    check the stored multiplier y with EXACT rational arithmetic (resumable)
  python3 verify.py final           survivors lie in the Krawczyk box; Krawczyk + mass enclosure in mpmath
"""
import sys, time, pickle, os, hashlib
from fractions import Fraction as Fr
from mpmath import iv, mp

iv.prec = 100
mp.prec = 100
N = 7
GMIN = 2.6e-4
PI_UP = 3.1416
L1 = 0.8975
MARGIN = Fr(1e-7)
MU = Fr(1, 64)
PI = iv.pi
TWO_PI = 2 * iv.pi


def fr(x):
    """exact Fraction of an interval endpoint (z.a or z.b, a degenerate interval)"""
    a, b = x._mpi_
    if a != b:
        raise SystemExit("VERIFICATION FAILED: not an endpoint")
    s, m, e, bc = a
    if m == 0 and e != 0:
        raise SystemExit("VERIFICATION FAILED: non-finite endpoint")
    if m == 0:
        return Fr(0)
    v = Fr(m) * (Fr(2) ** e)
    return -v if s else v


def ivf(q):
    """interval enclosing the Fraction q"""
    q = Fr(q)
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def require(cond, msg="check failed"):
    if not cond:
        raise SystemExit("VERIFICATION FAILED: %s" % msg)


def tree_hash():
    return hashlib.sha256(open("cert2_state.pkl", "rb").read()).hexdigest()


def load():
    return pickle.load(open("cert2_state.pkl", "rb"))


def key(lo, hi):
    return tuple(float(x) for x in lo) + tuple(float(x) for x in hi)


# ---------------------------------------------------------------- tree
def check_tree(st):
    leaves = {key(l[1], l[2]): l for l in st["leaves"]}
    splits = {key(s[0], s[1]): (s[2], s[3]) for s in st["splits"]}
    require(len(leaves) == len(st["leaves"]) and len(splits) == len(st["splits"]), "duplicate keys")
    root_lo = [L1] + [GMIN] * 5
    root_hi = [PI_UP] * 6
    stack = [(tuple(root_lo), tuple(root_hi))]
    seen_leaf = set(); seen_split = set()
    while stack:
        lo, hi = stack.pop()
        k = lo + hi
        if k in leaves:
            require(k not in seen_leaf, "leaf visited twice")
            seen_leaf.add(k)
        elif k in splits:
            j, mid = splits[k]
            require(k not in seen_split, "split visited twice")
            seen_split.add(k)
            require(lo[j] < mid < hi[j], "bad split point")
            h1 = list(hi); h1[j] = mid
            l2 = list(lo); l2[j] = mid
            stack.append((lo, tuple(h1))); stack.append((tuple(l2), hi))
        else:
            require(False, "uncovered box %s" % (k,))
    require(len(seen_leaf) == len(leaves), "unused leaves present")
    require(len(seen_split) == len(splits), "unused splits present")
    print("TREE OK: %d leaves tile the root box exactly (%d splits)" % (len(leaves), len(splits)))


# ---------------------------------------------------------------- domain leaves
def domain_ok(lo, hi):
    lo = [Fr(x) for x in lo]; hi = [Fr(x) for x in hi]
    s_lo = sum(lo); s_hi = sum(hi)
    g7hi = TWO_PI - ivf(s_lo)            # interval; certain statements use endpoints
    g7lo = TWO_PI - ivf(s_hi)
    gmin = Fr(GMIN)
    if fr(g7hi.b) < gmin:                 # g_7 < g_min for sure
        return True
    g7lo_low = max(fr(g7lo.a), gmin)      # certain lower bound of g_7 (g_7 >= g_min is a lemma)
    if g7lo_low > hi[0]:                  # g_7 > g_1 for sure
        return True
    if any(lo[k] > hi[0] for k in range(1, 6)):
        return True
    if lo[0] >= Fr(PI_UP):
        return True
    if hi[1] < g7lo_low:                  # g_2 < g_7 for sure
        return True
    return False


# ---------------------------------------------------------------- relaxed system, mpmath intervals, exact rationals
def Bint(d):
    h = d / 2
    s = iv.sin(h)
    return iv.cos(h) / (4 * s * s)


def Rint(d):
    return 1 / (4 * iv.sin(d / 2))


def rows_for(lo, hi):
    lo = [Fr(x) for x in lo]; hi = [Fr(x) for x in hi]
    Bl = [[Fr(0)] * N for _ in range(N)]; Bh = [[Fr(0)] * N for _ in range(N)]
    Rl = [[Fr(0)] * N for _ in range(N)]; Rh = [[Fr(0)] * N for _ in range(N)]
    pre_lo = [Fr(0)]; pre_hi = [Fr(0)]
    for k in range(6):
        pre_lo.append(pre_lo[-1] + lo[k]); pre_hi.append(pre_hi[-1] + hi[k])
    for i in range(N):
        for j in range(i + 1, N):
            Dlo_q = pre_lo[j] - pre_lo[i]; Dhi_q = pre_hi[j] - pre_hi[i]
            # arc <= 2 pi - (lower bounds of the complementary gaps), arc >= 2 pi - (their upper bounds)
            comp = [k for k in range(7) if not (i <= k < j)]
            g_lo = lo + [max(fr((TWO_PI - ivf(sum(hi))).a), Fr(GMIN))]
            g_hi = hi + [fr((TWO_PI - ivf(sum(lo))).b)]
            Dhi_q = min(Dhi_q, fr((TWO_PI - ivf(sum(g_lo[k] for k in comp))).b))
            Dlo_q = max(Dlo_q, fr((TWO_PI - ivf(sum(g_hi[k] for k in comp))).a))
            Dlo = ivf(Dlo_q); Dhi = ivf(Dhi_q)
            if not (fr(Dhi.b) < fr(TWO_PI.a) and fr(Dlo.a) > 0):
                raise RuntimeError("arc bound outside (0, 2pi)")
            bl = fr(Bint(Dhi).a); bh = fr(Bint(Dlo).b)
            Bl[i][j] = bl; Bh[i][j] = bh; Bl[j][i] = -bh; Bh[j][i] = -bl
            r1 = Rint(Dlo); r2 = Rint(Dhi)
            rh = max(fr(r1.b), fr(r2.b))
            if fr(Dhi.b) <= fr(PI.a):
                rl = fr(r2.a)
            elif fr(Dlo.a) >= fr(PI.b):
                rl = fr(r1.a)
            else:
                rl = Fr(1, 4)
            Rl[i][j] = Rl[j][i] = rl; Rh[i][j] = Rh[j][i] = rh
    cl = []; ch = []; sl = []; sh = []
    for j in range(N):
        a = ivf(pre_lo[j]).a; b = ivf(pre_hi[j]).b
        Th = iv.mpf([a, b])
        c = iv.cos(Th); s = iv.sin(Th)
        cl.append(fr(c.a)); ch.append(fr(c.b)); sl.append(fr(s.a)); sh.append(fr(s.b))
    rows = []
    for i in range(N):
        rows.append(Bl[i]); rows.append([-x for x in Bh[i]])
    for i in range(N):
        for k in range(N):
            if i != k:
                rows.append([Rl[i][j] - Rh[k][j] for j in range(N)])
    rows.append(cl); rows.append([-x for x in ch]); rows.append(sl); rows.append([-x for x in sh])
    return rows


def cert_ok(lo, hi, y):
    rows = rows_for(lo, hi)
    require(len(rows) == len(y), "row count mismatch")
    yq = [Fr(max(float(v), 0.0)) for v in y]
    c = [Fr(0)] * N
    rhs = Fr(0)
    for i, row in enumerate(rows):
        if yq[i] != 0:
            for j in range(N):
                c[j] += yq[i] * row[j]
            rhs += yq[i] * MARGIN
    L = MU * sum(c) + (1 - 7 * MU) * min(c)
    return L > rhs, float(L - rhs)


def cmd_cert(budget):
    st = load()
    cl = [l for l in st["leaves"] if l[0] == "C"]
    H = tree_hash()
    prog = pickle.load(open("verify_state.pkl", "rb")) if os.path.exists("verify_state.pkl") else None
    if prog is None or prog.get("hash") != H:
        prog = dict(next=0, fail=[], minslack=1e300, hash=H)
    t0 = time.time()
    while prog["next"] < len(cl) and time.time() - t0 < budget:
        _, lo, hi, y = cl[prog["next"]]
        ok, slack = cert_ok(lo, hi, y)
        if not ok:
            prog["fail"].append(prog["next"])
        prog["minslack"] = min(prog["minslack"], slack)
        prog["next"] += 1
    pickle.dump(prog, open("verify_state.pkl", "wb"))
    print("certificate leaves verified: %d / %d | failures: %d | smallest exact slack %.3e | %.0fs" % (
        prog["next"], len(cl), len(prog["fail"]), prog["minslack"], time.time() - t0))


# ---------------------------------------------------------------- local uniqueness (independent implementation)
def phi_jac(th, m):
    """13 equations and Jacobian; unknowns theta_1..theta_6 (theta_0=0), m_0..m_6"""
    B = [[iv.mpf(0)] * 7 for _ in range(7)]; Bp = [[iv.mpf(0)] * 7 for _ in range(7)]
    R = [[iv.mpf(0)] * 7 for _ in range(7)]; Rp = [[iv.mpf(0)] * 7 for _ in range(7)]
    for i in range(7):
        for j in range(i + 1, 7):
            h = (th[j] - th[i]) / 2            # in (0, pi)
            s = iv.sin(h); c = iv.cos(h)
            b = c / (4 * s * s); bp = -(1 + c * c) / (8 * s * s * s)
            r = 1 / (4 * s); rp = -c / (8 * s * s)
            B[i][j] = b; B[j][i] = -b          # B odd
            Bp[i][j] = Bp[j][i] = bp           # B' even
            R[i][j] = R[j][i] = r              # R even
            Rp[i][j] = rp; Rp[j][i] = -rp      # R' odd
    T = [sum((m[j] * B[i][j] for j in range(7) if j != i), iv.mpf(0)) for i in range(7)]
    L = [sum((m[j] * R[i][j] for j in range(7) if j != i), iv.mpf(0)) for i in range(7)]
    F = T[:6] + [L[k] - L[0] for k in range(1, 7)] + [sum(m, iv.mpf(0)) - 1]
    def dX(P, Pd, i, k):      # d/dtheta_k of sum_j m_j P(theta_j - theta_i)
        if k != i:
            return m[k] * Pd[i][k]
        return -sum((m[j] * Pd[i][j] for j in range(7) if j != i), iv.mpf(0))
    J = [[iv.mpf(0)] * 13 for _ in range(13)]
    for i in range(6):
        for k in range(1, 7):
            J[i][k - 1] = dX(B, Bp, i, k)
        for j in range(7):
            J[i][6 + j] = B[i][j]
    for row, l in enumerate(range(1, 7)):
        for k in range(1, 7):
            J[6 + row][k - 1] = dX(R, Rp, l, k) - dX(R, Rp, 0, k)
        for j in range(7):
            J[6 + row][6 + j] = R[l][j] - R[0][j]
    for j in range(7):
        J[12][6 + j] = iv.mpf(1)
    return F, J


def mid(z):
    return (mp.mpf(fr(z.a).numerator) / fr(z.a).denominator + mp.mpf(fr(z.b).numerator) / fr(z.b).denominator) / 2


def matmul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), iv.mpf(0)) for j in range(len(B[0]))] for i in range(len(A))]


def point(v):
    return iv.mpf([v, v])


def around(v, r):
    return iv.mpf([v - r, v + r])


def upabs(z):
    return max(abs(fr(z.a)), abs(fr(z.b)))


def approx_inverse(M):
    n = len(M)
    inv = mp.inverse(mp.matrix([[mid(M[i][j]) for j in range(n)] for i in range(n)]))
    return [[point(inv[i, j]) for j in range(n)] for i in range(n)]


def local_uniqueness(Rt):
    cth = [mp.mpf(0)] + [2 * mp.pi * k / 7 for k in range(1, 7)]
    cm = [mp.mpf(1) / 7] * 7
    # --- mass enclosure on the angle box
    def Amat(th):
        _, J = phi_jac(th, [point(v) for v in cm])
        return [J[i][6:13] for i in range(6)] + [[iv.mpf(1)] * 7]
    Ac = Amat([point(v) for v in cth])
    AX = Amat([iv.mpf(0)] + [around(cth[k], mp.mpf(Rt)) for k in range(1, 7)])
    C = approx_inverse(Ac)
    CA = matmul(C, AX)
    M = [[(1 if i == j else 0) - CA[i][j] for j in range(7)] for i in range(7)]
    q = max(sum(upabs(M[i][j]) for j in range(7)) for i in range(7))
    require(q < 1, "mass enclosure does not contract")
    m0 = [C[i][6] for i in range(7)]
    Mm0 = matmul(M, [[v] for v in m0])
    dm = max(upabs(Mm0[i][0]) for i in range(7)) / (1 - q) + max(upabs(m0[i] - iv.mpf(1) / 7) for i in range(7))
    rm = mp.mpf(dm.numerator) / dm.denominator * (1 + mp.mpf("1e-12")) + mp.mpf("1e-20")
    # --- Krawczyk
    Fc, Jc = phi_jac([point(v) for v in cth], [point(v) for v in cm])
    Ci = approx_inverse(Jc)
    rad = [mp.mpf(Rt)] * 6 + [rm] * 7
    thX = [iv.mpf(0)] + [around(cth[k], rad[k - 1]) for k in range(1, 7)]
    mX = [around(cm[j], rad[6 + j]) for j in range(7)]
    _, JX = phi_jac(thX, mX)
    CJ = matmul(Ci, JX)
    Mk = [[(1 if i == j else 0) - CJ[i][j] for j in range(13)] for i in range(13)]
    CF = matmul(Ci, [[v] for v in Fc])
    MX = matmul(Mk, [[around(mp.mpf(0), rad[i])] for i in range(13)])
    worst = max(float(upabs(-CF[i][0] + MX[i][0]) / fr(point(rad[i]).a)) for i in range(13))
    # --- finite-difference sanity check of the analytic Jacobian
    h = mp.mpf("1e-10"); x0 = cth[1:] + cm; err = 0
    for k in range(13):
        xp = list(x0); xm = list(x0); xp[k] += h; xm[k] -= h
        Fp, _ = phi_jac([point(0)] + [point(v) for v in xp[:6]], [point(v) for v in xp[6:]])
        Fm, _ = phi_jac([point(0)] + [point(v) for v in xm[:6]], [point(v) for v in xm[6:]])
        for i in range(13):
            err = max(err, abs((mid(Fp[i]) - mid(Fm[i])) / (2 * h) - mid(Jc[i][k])))
    return float(rm), worst, float(err)


# ---------------------------------------------------------------- small-mass bound (independent exact computation)
def solve_exact(A, b):
    n = len(b); M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [a - f * d for a, d in zip(M[r], M[c])]
    return [M[i][n] / M[i][i] for i in range(n)]


def small_mass_bound():
    """max of (1/2) m^T H m over {m>=0, sum m=1, m_7<=1/64}, H >= H(theta*) entrywise; exact rationals"""
    ang = [iv.pi * d / 180 for d in (0, 60, 120, 180, 240, 300, 330)]
    H = [[Fr(0)] * 7 for _ in range(7)]
    for i in range(7):
        for j in range(i + 1, 7):
            x = ang[j] - ang[i]
            g = 1 / (2 * iv.sin(x / 2)) + (1 - iv.cos(x)) / 8
            H[i][j] = H[j][i] = fr(g.b)
    best = Fr(0); cases = 0
    for cap in (False, True):                      # is m_7 = 1/64 active?
        for mask in range(1 << 7):                 # variables fixed to zero
            zero = {i for i in range(7) if mask >> i & 1}
            if cap and 6 in zero:
                continue
            free = [i for i in range(7) if i not in zero and not (cap and i == 6)]
            fixed = [Fr(0)] * 7
            if cap:
                fixed[6] = Fr(1, 64)
            if not free:
                continue
            n = len(free)
            # stationarity: (H m)_i = nu for free i ; sum of free m = 1 - fixed
            A = [[H[i][j] for j in free] + [Fr(-1)] for i in free] + [[Fr(1)] * n + [Fr(0)]]
            rhs = [-sum(H[i][j] * fixed[j] for j in range(7)) for i in free] + [1 - sum(fixed)]
            sol = solve_exact(A, rhs)
            if sol is None:
                continue        # degenerate face: the value is also attained on a smaller face
            m = fixed[:]
            for t, i in enumerate(free):
                m[i] = sol[t]
            if min(m) < 0 or m[6] > Fr(1, 64):
                continue
            cases += 1
            val = sum(m[i] * H[i][j] * m[j] for i in range(7) for j in range(7)) / 2
            best = max(best, val)
    return best, cases


# ---------------------------------------------------------------- final step
def cmd_final(st):
    sur = [l for l in st["leaves"] if l[0] == "S"]
    cen = [iv.mpf(0)] + [2 * PI * k / 7 for k in range(1, 7)]
    dev = Fr(0)
    for _, lo, hi, _ in sur:
        a = Fr(0); b = Fr(0)
        for k in range(1, 7):
            a += Fr(lo[k - 1]); b += Fr(hi[k - 1])
            c = cen[k]
            d1 = abs(ivf(a) - c); d2 = abs(ivf(b) - c)
            dev = max(dev, fr(d1.b), fr(d2.b))
    print("survivors:", len(sur), " rigorous max |theta_k - 2 pi k/7| = %.6e" % float(dev))
    Rt = 9.0e-4
    require(dev <= Fr(Rt), "survivors not covered by the Krawczyk box")
    rm, worst, fderr = local_uniqueness(Rt)
    print("mass enclosure r_m = %.5f ; Krawczyk worst ratio = %.3f (%s) ; Jacobian vs finite differences: %.1e"
          % (rm, worst, "UNIQUE ZERO" if worst < 1 else "FAIL", fderr))
    best, cases = small_mass_bound()
    print("small-mass bound: max = %.12f  < 3/8 : %s  (%d feasible faces)" % (float(best), best < Fr(3, 8), cases))
    print("constants: (2pi/7)/15^3 > GMIN:", fr((2 * PI / 7 / 3375).a) > Fr(GMIN),
          "| L1 < 2pi/7:", Fr(L1) < fr((2 * PI / 7).a), "| PI_UP > pi:", Fr(PI_UP) > fr(PI.b))


def cmd_sample(nboxes=250, pts=15):
    """random soundness test: at real configurations inside a box every bound must hold (also when sum(hi) >= 2 pi)"""
    import random, math
    random.seed(7)
    checks = bad = wrapped = done = 0
    while done < nboxes:
        cuts = [random.gammavariate(2, 1) for _ in range(7)]
        g = [2 * math.pi * c / sum(cuts) for c in cuts]
        w = 10 ** random.uniform(-3, 0)
        lo = [max(g[k] - w * random.random(), 1e-3) for k in range(6)]
        hi = [g[k] + w * random.random() for k in range(6)]
        if domain_ok(lo, hi):
            continue
        rows = rows_for(lo, hi); done += 1
        wrapped += sum(hi) >= 2 * math.pi
        for _ in range(pts):
            gg = [random.uniform(lo[k], hi[k]) for k in range(6)]
            if 2 * math.pi - sum(gg) < GMIN:
                continue
            th = [sum(gg[:k]) for k in range(7)]
            S = lambda i, j: abs(math.sin((th[j] - th[i]) / 2))
            B = lambda i, j: 0.0 if i == j else math.sin(th[j] - th[i]) / (8 * S(i, j) ** 3)
            R = lambda i, j: 0.0 if i == j else 1 / (4 * S(i, j))
            tol = lambda x: 1e-9 * (1 + abs(x))
            for i in range(7):
                for j in range(7):
                    checks += 2
                    bad += float(rows[2 * i][j]) > B(i, j) + tol(B(i, j))
                    bad += -float(rows[2 * i + 1][j]) < B(i, j) - tol(B(i, j))
            r = 14
            for i in range(7):
                for k in range(7):
                    if i == k:
                        continue
                    for j in range(7):
                        checks += 1
                        bad += float(rows[r][j]) > R(i, j) - R(k, j) + tol(R(i, j)) + tol(R(k, j))
                    r += 1
            for off, f in ((0, math.cos), (2, math.sin)):
                for j in range(7):
                    checks += 2
                    bad += float(rows[r + off][j]) > f(th[j]) + 1e-9
                    bad += -float(rows[r + off + 1][j]) < f(th[j]) - 1e-9
    print("SAMPLE TEST: %d boxes (%d with sum(hi) >= 2 pi), %d checks, %d violations" % (done, wrapped, checks, bad))


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "tree":
        check_tree(load())
    elif cmd == "domain":
        st = load(); bad = 0; n = 0
        for kind, lo, hi, _ in st["leaves"]:
            if kind == "D":
                n += 1
                if not domain_ok(lo, hi):
                    bad += 1
        print("DOMAIN leaves checked: %d, failures: %d" % (n, bad))
    elif cmd == "cert":
        cmd_cert(float(sys.argv[2]))
    elif cmd == "sample":
        cmd_sample()
    elif cmd == "final":
        cmd_final(load())
