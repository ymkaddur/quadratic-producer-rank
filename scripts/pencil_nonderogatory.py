"""Exact check of the hyperplane-restriction construction for non-derogatory pencils.

Construction: nodes mu_0..mu_n (distinct rationals, not roots of chi), a_j = s * V_j / chi(mu_j)
with V_j = prod_{k != j} (mu_j - mu_k), b_j = mu_j a_j. Restrict diag(a), diag(b) to the
hyperplane sum(y) = 0. Then det(lambda A_H - B_H) is proportional to chi, every eigenvalue has
geometric multiplicity 1, and the predicted sign characteristic of the real block at a root
lambda0 of multiplicity m is
        eps_pred = - sign(s) * sign(chi^{(m)}(lambda0)) * sign(N0(lambda0)),  N0 = prod (lambda - mu_j).
We compute the true sign exactly from a Jordan chain: (B - l0 A) v1 = 0, (B - l0 A) v_{i+1} = A v_i,
eps_true = sign(v1^T A v_m) (Gohberg-Lancaster-Rodman convention for L(lambda) = lambda A - B).
All arithmetic is in fractions.Fraction.
"""
from fractions import Fraction as F
import itertools


def poly_mul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def poly_eval(p, x):  # p[i] = coefficient of x^i
    return sum(c * x ** i for i, c in enumerate(p))


def poly_deriv(p, m):
    q = p[:]
    for _ in range(m):
        q = [i * q[i] for i in range(1, len(q))] or [F(0)]
    return q


def rank_solve(M, rhs=None):
    """Gaussian elimination over Q. Returns (rank, particular solution or None, null basis)."""
    n = len(M); c = len(M[0])
    A = [row[:] + ([rhs[i]] if rhs is not None else []) for i, row in enumerate(M)]
    piv = []; r = 0
    for col in range(c):
        p = next((i for i in range(r, n) if A[i][col] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        inv = 1 / A[r][col]; A[r] = [x * inv for x in A[r]]
        for i in range(n):
            if i != r and A[i][col] != 0:
                f = A[i][col]; A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        piv.append(col); r += 1
    sol = None
    if rhs is not None:
        if any(all(A[i][j] == 0 for j in range(c)) and A[i][c] != 0 for i in range(n)):
            sol = None
        else:
            sol = [F(0)] * c
            for i, col in enumerate(piv):
                sol[col] = A[i][c]
    free = [j for j in range(c) if j not in piv]
    null = []
    for fcol in free:
        v = [F(0)] * c; v[fcol] = F(1)
        for i, col in enumerate(piv):
            v[col] = -A[i][fcol]
        null.append(v)
    return r, sol, null


def matvec(M, v):
    return [sum(a * b for a, b in zip(row, v)) for row in M]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def restricted_pencil(chi, nodes, s):
    n = len(nodes) - 1
    V = [F(1)] * (n + 1)
    for j in range(n + 1):
        for k in range(n + 1):
            if k != j:
                V[j] *= nodes[j] - nodes[k]
    a = [s * V[j] / poly_eval(chi, nodes[j]) for j in range(n + 1)]
    b = [nodes[j] * a[j] for j in range(n + 1)]
    # basis of the hyperplane: e_i - e_n
    E = [[F(int(r == i)) - F(int(r == n)) for i in range(n)] for r in range(n + 1)]
    AH = [[sum(E[r][i] * a[r] * E[r][j] for r in range(n + 1)) for j in range(n)] for i in range(n)]
    BH = [[sum(E[r][i] * b[r] * E[r][j] for r in range(n + 1)) for j in range(n)] for i in range(n)]
    return AH, BH, a, b


def sign(x):
    return (x > 0) - (x < 0)


def check(name, roots_real, extra_factor, nodes, s):
    # chi = prod (x - r)^m over real roots, times extra_factor (no real roots), monic
    chi = [F(1)]
    for r, m in roots_real:
        for _ in range(m):
            chi = poly_mul(chi, [-F(r), F(1)])
    chi = poly_mul(chi, extra_factor)
    AH, BH, a, b = restricted_pencil(chi, [F(x) for x in nodes], F(s))
    n = len(AH)
    out = []
    for r, m in roots_real:
        l0 = F(r)
        P = [[BH[i][j] - l0 * AH[i][j] for j in range(n)] for i in range(n)]
        rk, _, null = rank_solve(P)
        geo = n - rk
        chain = [null[0]]
        ok = True
        for _ in range(m - 1):
            _, sol, _ = rank_solve(P, matvec(AH, chain[-1]))
            if sol is None:
                ok = False; break
            chain.append(sol)
        eps_true = sign(dot(chain[0], matvec(AH, chain[-1]))) if ok else None
        N0 = F(1)
        for mu in nodes:
            N0 *= (l0 - F(mu))
        eps_pred = -sign(F(s)) * sign(poly_eval(poly_deriv(chi, m), l0)) * sign(N0)
        out.append((r, m, geo, ok, eps_true, eps_pred))
    print(f"{name}: n={n} s={s} nodes={nodes}")
    for r, m, geo, ok, et, ep in out:
        print(f"   root {r} mult {m}: geometric multiplicity {geo}, chain ok {ok}, eps_true {et:+d}, eps_pred {ep:+d}",
              "MATCH" if et == ep else "MISMATCH")
    return all(et == ep and geo == 1 for _, _, geo, _, et, ep in out)


if __name__ == "__main__":
    allok = True
    one = [F(1)]
    xx1 = [F(1), F(0), F(1)]          # x^2 + 1
    tests = [
        ("J3(0)", [(0, 3)], one, [-3, -2, -1, 5], 1),
        ("J3(0) s<0", [(0, 3)], one, [-3, -2, -1, 5], -1),
        ("J3(0) shifted nodes", [(0, 3)], one, [-3, 1, 2, 5], 1),
        ("J2(0)+J2(1)", [(0, 2), (1, 2)], one, [-2, -1, F(1, 2), 3, 4], 1),
        ("J2(0)+J2(1) flip", [(0, 2), (1, 2)], one, [-2, F(1, 2), 2, 3, 4], 1),
        ("J2(0)+pair", [(0, 2)], xx1, [-2, -1, 1, 2, 3], 1),
        ("J4(2)", [(2, 4)], one, [-1, 0, 1, 3, 4], -1),
        ("J2(0)+[1]+[3]", [(0, 2), (1, 1), (3, 1)], one, [-2, -1, F(1, 2), 2, 4], 1),
    ]
    for t in tests:
        allok &= check(*t)
    print("ALL MATCH" if allok else "SOME MISMATCH")
