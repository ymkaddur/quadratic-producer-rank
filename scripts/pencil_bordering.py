"""Numerical checks for PENCIL-RANK.md (evidence, not proofs).

Default mode: random symmetric pencils (A, B), n = 2..6, A invertible. For each, build the
(n+1)-square shared realization by bordering (PENCIL-RANK.md, Steps 1-4) and report the
reconstruction residual and the condition number of the eigenvector matrix of the bordered
pencil. Large condition numbers explain the larger residuals: the construction is exact over
the reals but not well conditioned.

--equal-speeds: least-squares search for a 5-square shared realization of two rotation blocks.
Distinct speeds should reach residual ~0; equal speeds should not (expected rank 6).
"""
import sys
import numpy as np


def node_placement(lam_r, req, lead, n, spread, lam_c=()):
    """Nodes with sign(lead * prod(lam - mu)) = req[k] at each real eigenvalue lam_r[k].

    Required nodes go in the gaps where the sign must change (and right of the largest real
    eigenvalue if needed). The remaining nodes are placed in pairs next to the real parts of
    the complex eigenvalues (a pair inside one gap keeps every parity), and a leftover single
    node goes left of everything. Keeping nodes near the spectrum keeps the certificate better
    conditioned than pushing them far away.
    """
    nodes = []
    s = len(lam_r)
    right = 0
    for idx in range(s - 1, -1, -1):
        lk = lam_r[idx]
        hi = lam_r[idx + 1] if idx + 1 < s else None
        sign_now = np.sign(lead) * (-1) ** right
        if sign_now != req[idx]:
            nodes.append(lk + 0.5 * spread / (n + 1) if hi is None else 0.5 * (lk + hi))
            right += 1
    remaining = n + 1 - len(nodes)
    taken = set(np.round(nodes, 12))
    centers = sorted(set(np.round([z.real for z in lam_c], 12))) or [min(lam_r) - spread / (n + 1)]
    width = 0.25 * spread / (n + 1)
    i = 0
    while remaining >= 2:
        c = centers[i % len(centers)]
        off = width * (1 + i // len(centers))
        for cand in (c - off, c + off):
            nodes.append(cand)
        # keep both nodes inside the same gap between real eigenvalues
        remaining -= 2
        i += 1
    if remaining == 1:
        nodes.append(min(list(lam_r) + [z.real for z in lam_c] + nodes) - spread / (n + 1))
    nodes = np.array(nodes)
    # a pair must not straddle a real eigenvalue: check and fall back to the far-left scheme
    lead_sign = [np.sign(lead) * (-1) ** int(np.sum(nodes > l)) for l in lam_r]
    if any(a != b for a, b in zip(lead_sign, req)) or len(set(np.round(nodes, 12))) < n + 1:
        nodes = list(nodes[: n + 1 - (n + 1 - len([x for x in nodes]))])
        base = []
        right = 0
        for idx in range(s - 1, -1, -1):
            lk = lam_r[idx]
            hi = lam_r[idx + 1] if idx + 1 < s else None
            sign_now = np.sign(lead) * (-1) ** right
            if sign_now != req[idx]:
                base.append(lk + spread if hi is None else 0.5 * (lk + hi))
                right += 1
        lo = (lam_r[0] if s else 0.0) - spread
        k = 0
        while len(base) < n + 1:
            base.append(lo - k * spread / 2.0)
            k += 1
        nodes = np.array(base)
    return nodes


def bordered_realization(A, B, a0=1.0):
    n = A.shape[0]
    M = np.linalg.solve(A, B)
    lam, V = np.linalg.eig(M)
    detA = np.linalg.det(A)
    lead = detA * (-1) ** n                      # det(B - x A) = lead * x^n + ...

    def q(x):                                     # det(B - x A) = det(A) prod (lam_k - x)
        return detA * np.prod(lam - x)

    def qprime(k):                                # derivative at the simple root lam_k
        return -detA * np.prod(np.delete(lam, k) - lam[k])

    real_idx = sorted((k for k in range(n) if abs(lam[k].imag) < 1e-10), key=lambda k: lam[k].real)
    lam_r = [lam[k].real for k in real_idx]
    req = []
    for k in real_idx:
        v = V[:, k].real
        req.append(-np.sign(a0 * (v @ A @ v) / qprime(k).real))
    spread = 1.0 + np.ptp(lam.real) + np.ptp(lam.imag)
    lam_c = [lam[k] for k in range(n) if lam[k].imag > 1e-10]
    nodes = node_placement(lam_r, req, lead, n, spread, lam_c)

    def N(x):
        return lead * np.prod(x - nodes)

    rhs = np.array([-a0 * N(lam[k]) * (V[:, k] @ A @ V[:, k]) / qprime(k) for k in range(n)])
    svals = np.zeros(n, dtype=complex)
    done = set()
    for k in range(n):
        if k in done:
            continue
        if abs(lam[k].imag) < 1e-10:
            if rhs[k].real <= 0:
                raise ArithmeticError("sign condition violated")
            svals[k] = np.sqrt(rhs[k].real)
            done.add(k)
        else:
            j = min((j for j in range(n) if j not in done and j != k),
                    key=lambda j: abs(lam[j] - np.conj(lam[k])))
            V[:, j] = np.conj(V[:, k])
            rhs[j] = np.conj(rhs[k])
            svals[k] = np.sqrt(complex(rhs[k]))
            svals[j] = np.conj(svals[k])
            done.update({k, j})
    b = np.linalg.solve(V.T, svals)
    if np.max(np.abs(b.imag)) > 1e-7 * max(1.0, np.max(np.abs(b))):
        raise ArithmeticError("border not real")
    b = b.real

    # b0 from the value of the determinant at one extra point x*
    def b0_at(xs):
        P = B - xs * A
        return a0 * xs + b @ np.linalg.solve(P, b) - a0 * N(xs) / q(xs)

    b0 = b0_at(min(nodes) - 2.0 * spread).real
    b0_check = b0_at(max(lam.real) + 3.0 * spread).real
    At = np.zeros((n + 1, n + 1)); At[:n, :n] = A; At[n, n] = a0
    Bt = np.zeros((n + 1, n + 1)); Bt[:n, :n] = B; Bt[:n, n] = b; Bt[n, :n] = b; Bt[n, n] = b0
    # the eigenvalues of the bordered pencil are the nodes: take null vectors by SVD
    mu = nodes.copy()
    W = np.zeros((n + 1, n + 1))
    for j, m in enumerate(mu):
        _, sv, vh = np.linalg.svd(Bt - m * At)
        W[:, j] = vh[-1]
    alpha = np.array([W[:, j] @ At @ W[:, j] for j in range(n + 1)])
    beta = np.array([W[:, j] @ Bt @ W[:, j] for j in range(n + 1)])
    L = np.linalg.inv(W)
    Lr = L[:, :n]
    resA = np.max(np.abs(Lr.T @ np.diag(alpha) @ Lr - A))
    resB = np.max(np.abs(Lr.T @ np.diag(beta) @ Lr - B))
    node_err = max(np.linalg.svd(Bt - m * At, compute_uv=False)[-1] for m in nodes)
    return dict(resA=resA, resB=resB, lam=lam, b0_gap=abs(b0 - b0_check),
                node_err=node_err, cond=np.linalg.cond(W))


def main_random():
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 0)
    for n in range(2, 7):
        res, conds, nulls, ncomplex, tot = [], [], [], 0, 0
        for _ in range(40):
            X = rng.standard_normal((n, n)); A = X + X.T
            Y = rng.standard_normal((n, n)); B = Y + Y.T
            if abs(np.linalg.det(A)) < 1e-2:
                continue
            try:
                r = bordered_realization(A, B)
            except ArithmeticError:
                continue
            tot += 1
            scale = max(1.0, np.max(np.abs(A)), np.max(np.abs(B)))
            res.append(max(r["resA"], r["resB"]) / scale)
            conds.append(r["cond"]); nulls.append(r["node_err"])
            ncomplex += int(np.max(np.abs(r["lam"].imag)) > 1e-9)
        print(f"n={n}: pencils={tot} with_complex_pair={ncomplex} "
              f"median_rel_residual={np.median(res):.1e} max_rel_residual={np.max(res):.1e} "
              f"median_cond={np.median(conds):.1e} max_node_singular_value={np.max(nulls):.1e}",
              flush=True)


from scipy.optimize import least_squares


def target(speeds):
    k = len(speeds); n = 2 * k
    A = np.zeros((n, n)); B = np.zeros((n, n))
    for j, s in enumerate(speeds):
        A[2 * j, 2 * j] = 1; A[2 * j + 1, 2 * j + 1] = -1
        B[2 * j, 2 * j + 1] = s; B[2 * j + 1, 2 * j] = s
    return A, B


def best_residual(speeds, r, restarts, seed):
    A, B = target(speeds); n = A.shape[0]
    iu = np.triu_indices(n)
    rng = np.random.default_rng(seed)

    def f(z):
        L = z[: r * n].reshape(r, n); a = z[r * n: r * n + r]; b = z[r * n + r:]
        RA = L.T @ (a[:, None] * L) - A
        RB = L.T @ (b[:, None] * L) - B
        return np.concatenate([RA[iu], RB[iu]])

    best = np.inf
    for _ in range(restarts):
        z0 = rng.standard_normal(r * n + 2 * r)
        sol = least_squares(f, z0, method="trf", max_nfev=3000, xtol=1e-15, ftol=1e-15, gtol=1e-15)
        best = min(best, np.sqrt(np.sum(sol.fun ** 2)))
    return best




def main_equal_speeds():
    from scipy.optimize import least_squares  # noqa: F401  (used in best_residual)
    for speeds in ([1, 2], [1, 1], [1, 3], [2, 2]):
        res = best_residual(speeds, 5, restarts=60, seed=1)
        print(f"speeds={speeds} r=5 best residual over 60 restarts: {res:.3e}", flush=True)


if __name__ == "__main__":
    if "--equal-speeds" in sys.argv:
        main_equal_speeds()
    else:
        main_random()
