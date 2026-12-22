"""
Krawczyk uniqueness test for the 13x13 square system around the regular heptagon.
Unknowns x = (theta_2..theta_7, m_1..m_7), theta_1 = 0.
Equations: T_1..T_6 (tangential, T_7 dropped: sum_i m_i T_i == 0 identically),
           Lambda_k - Lambda_1 (k=2..7)  (radial),   sum m - 1.
All evaluations are in python-flint ball arithmetic (rigorous).
"""
from flint import arb, arb_mat, ctx
ctx.prec = 160
N = 7


def sc(D):
    h = D / 2
    return h.sin(), h.cos()


def FJ(theta, m, want_J=True):
    """theta: list of 7 arb (theta[0]=0), m: list of 7 arb. returns (F list of 13, J arb_mat 13x13)."""
    T = [arb(0)] * N
    Lam = [arb(0)] * N
    # derivative accumulators
    dT = [[arb(0)] * N for _ in range(N)]    # dT[i][k] = dT_i/dtheta_k
    dL = [[arb(0)] * N for _ in range(N)]
    dm_T = [[arb(0)] * N for _ in range(N)]  # dT_i/dm_j
    dm_L = [[arb(0)] * N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            if i == j:
                continue
            a, b = (i, j) if i < j else (j, i)
            D = theta[b] - theta[a]
            s, c = sc(D)
            sgn = 1 if j > i else -1          # sign of d_ij = theta_j - theta_i
            Bv = sgn * c / (4 * s * s)
            Rv = 1 / (4 * s)
            Bp = -(1 + c * c) / (8 * s * s * s)       # dB/dd (even)
            Rp = sgn * (-c / (8 * s * s))             # dR/dd
            T[i] += m[j] * Bv
            Lam[i] += m[j] * Rv
            dm_T[i][j] = Bv
            dm_L[i][j] = Rv
            # d/dtheta_j  (d_ij = theta_j - theta_i)
            dT[i][j] += m[j] * Bp
            dT[i][i] -= m[j] * Bp
            dL[i][j] += m[j] * Rp
            dL[i][i] -= m[j] * Rp
    F = []
    for i in range(6):
        F.append(T[i])
    for k in range(1, N):
        F.append(Lam[k] - Lam[0])
    F.append(sum(m, arb(0)) - 1)
    if not want_J:
        return F, None
    J = arb_mat(13, 13)
    for i in range(6):
        for k in range(1, N):
            J[i, k - 1] = dT[i][k]
        for j in range(N):
            J[i, 6 + j] = dm_T[i][j]
    for r, k in enumerate(range(1, N)):
        row = 6 + r
        for kk in range(1, N):
            J[row, kk - 1] = dL[k][kk] - dL[0][kk]
        for j in range(N):
            J[row, 6 + j] = dm_L[k][j] - dm_L[0][j]
    for j in range(N):
        J[12, 6 + j] = arb(1)
    return F, J


def center():
    pi = arb.pi()
    th = [arb((2 * pi * k / 7).mid()) for k in range(N)]
    th[0] = arb(0)
    m = [arb((arb(1) / 7).mid()) for _ in range(N)]
    return th, m


def krawczyk(r_theta, r_m, verbose=False):
    th, m = center()
    Fc, Jc = FJ(th, m)
    # approximate inverse of midpoint Jacobian
    Jm = arb_mat(13, 13)
    for i in range(13):
        for j in range(13):
            Jm[i, j] = arb(Jc[i, j].mid())
    C = Jm.inv()
    C = arb_mat(13, 13, [arb(C[i, j].mid()) for i in range(13) for j in range(13)])
    thX = [arb(0)] + [arb(th[k].mid(), r_theta) for k in range(1, N)]
    mX = [arb(m[j].mid(), r_m) for j in range(N)]
    _, JX = FJ(thX, mX)
    I = arb_mat(13, 13)
    for i in range(13):
        I[i, i] = arb(1)
    M = I - C * JX
    Fv = arb_mat(13, 1, Fc)
    CF = C * Fv
    rad = [r_theta] * 6 + [r_m] * 7
    Xc = arb_mat(13, 1, [arb(0, rad[i]) for i in range(13)])
    MX = M * Xc
    ok = True
    worst = 0
    for i in range(13):
        Ki = -CF[i, 0] + MX[i, 0]
        ratio = float(Ki.abs_upper() / rad[i])
        worst = max(worst, ratio)
        if not (ratio < 1):
            ok = False
    if verbose:
        print("r_theta=%g r_m=%g  worst |K-c|/r = %.4f  -> %s" % (r_theta, r_m, worst, "UNIQUE ZERO" if ok else "fail"))
    return ok, worst


if __name__ == "__main__":
    import sys
    for rt, rm in [(1e-3, 1e-2), (3e-3, 3e-2), (5e-3, 5e-2), (8e-3, 8e-2), (1.2e-2, 1e-1), (2e-2, 1e-1), (2e-2, 2e-1)]:
        krawczyk(rt, rm, True)
