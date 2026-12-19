"""Independent enumeration and spectral checks from Note 03.

Run "uv run --locked python verificar_autoespacios_BES.py" in code/.
Classify under independent relabelings and permutations of the three parts.
Diagonalize one representative per admissible orbit and its symmetrization.
"""

import argparse
from itertools import combinations, permutations, product

import numpy as np


def check(ok, msg):
    if not ok:
        raise AssertionError(msg)


def near(x, y, msg):
    check(np.allclose(x, y, atol=3e-7, rtol=2e-8), msg)


def systems(n):
    rows = [0] * n
    cols = [0] * n
    active = []

    def step(k):
        if k == n**2:
            yield frozenset(active)
            return
        i, j = divmod(k, n)
        yield from step(k + 1)
        for z in range(n):
            bit = 1 << z
            if (rows[i] | cols[j]) & bit:
                continue
            rows[i] ^= bit
            cols[j] ^= bit
            active.append((i, j, z))
            yield from step(k + 1)
            active.pop()
            rows[i] ^= bit
            cols[j] ^= bit

    yield from step(0)


def admissible(edges):
    return all(
        sum(len(set(col)) for col in zip(*es)) >= 8 for es in combinations(edges, 4)
    )


def orbit(edges, n):
    ps = list(permutations(range(n)))
    for f in product(ps, repeat=3):
        data = [(f[0][i], f[1][j], f[2][k]) for i, j, k in edges]
        for a, b, c in permutations(range(3)):
            yield frozenset((v[a], v[b], v[c]) for v in data)


def tensor(edges, n):
    h = np.zeros((n, n, n), dtype=np.int64)
    for e in edges:
        h[e] = 1
    return h


def symmetrize(edges, n):
    return tensor(
        {p for x, y, z in edges for p in permutations((x, n + y, 2 * n + z))}, 3 * n
    )


def R(h):
    n = len(h)
    r = np.einsum("iyc,ibz->yzbc", h, h).reshape(n * n, n * n)
    np.fill_diagonal(r, 0)
    return r


def loose_tensor(h):
    return np.einsum("ibc,ajc,abk->ijk", h, h, h) - h


def check_mode(h, w):
    n = len(h)
    r = R(h)
    m, t = int(h.sum()), int(w.sum())
    s = h.sum(axis=0).ravel()
    check(np.array_equal(h.reshape(n, -1) @ r, w.reshape(n, -1)), "Action on h")
    check(s @ r @ s == 0, "Adjacent occupied cells")
    d, q = np.linalg.eigh(r)
    near(np.max(np.maximum(0, abs(d) - np.sqrt(m))), 0, "Norm bound")
    b = h.reshape(n, -1) @ q
    near((b * d) @ b.T, 0, "Sign balance")
    near((b * d) @ q.T, w.reshape(n, -1), "Spectral equation")
    sq = (q.T @ s) ** 2
    if m:
        neg = d < -1e-8
        # Test visibility of the entire eigenspace, including repeated eigenvalues.
        _, inverse = np.unique(d.round(7), return_inverse=True)
        visible = neg & (np.bincount(inverse, weights=sq)[inverse] > 1e-13)
        ell = np.max(-d[visible], initial=0.0)
        check(t * t <= ell * m**1.5 * n * n + 1e-5, "Visible bound")
        tau = t / (n**3)
        mask = d <= -tau * tau * n / 4 + 1e-9
        check(sq[mask].sum() + 1e-6 >= tau * tau * n * n / 4, "Visible spectral mass")
    return r, d, q, b


def gamma(h, d, q, b):
    # Group by eigenvalue to remove the choice of eigenbasis.
    keys = np.unique(d.round(7))
    parts = np.array(
        [((b * (d.round(7) == lam)) @ q.T).reshape(h.shape) for lam in keys]
    )
    g = np.einsum("iabc,jbac->ij", parts, parts)
    v = np.einsum("iabc,iabc->i", parts, parts)
    near(g.sum(axis=1), v, "Gamma row sum")
    near(g @ keys, keys * v, "Gamma balance")
    check(np.linalg.eigvalsh(g + np.diag(v / 2)).min() > -1e-6, "Gamma lower bound")
    check(np.linalg.eigvalsh(np.diag(v) - g).min() > -1e-6, "Gamma upper bound")
    active = v > 1e-7
    return keys[active], g[np.ix_(active, active)]


def coupling(x, y, n):
    # U_i on Y x Z, V_j on Z x X. The rows of b.T are the a_i.
    _, dx, qx, bx = x
    _, dy, qy, by = y
    u = qx.T.reshape(-1, n, n)
    v = qy.T.reshape(-1, n, n)

    def transfer(ay):
        return np.einsum("iyz,jzx,yj->xi", u, v, ay, optimize=True)

    near(transfer(by), bx, "Change of part for h")
    near(transfer(by * dy), bx * dx, "Coupling between eigenvectors")


def restrictions(h, r, d, q):
    """Check rows, signs and the symmetric tensor sum of squares."""
    n = len(h)
    s = h.sum(axis=0)
    degree = s.sum(axis=1)
    # Each row restriction M -> row_y(RM) has norm at most sqrt(d_y).
    for y in range(n):
        block = r[y * n : (y + 1) * n]
        check(
            np.linalg.eigvalsh(block @ block.T).max() <= degree[y] + 1e-7, "Row bound"
        )
    # Every nonzero symmetric projection of an eigenmatrix is an eigenmatrix.
    for lam, raw in zip(d, q.T):
        if lam >= -1e-8:
            break
        mat = raw.reshape(n, n)
        mat = (mat + mat.T) / 2
        norm = np.linalg.norm(mat)
        if norm <= 1e-7:
            continue
        mat = mat / norm
        u, v = np.linalg.eigh(mat)
        t = np.einsum("abc,ai,bj,ck->ijk", h, v, v, v, optimize=True)
        total_weight = u[:, None, None] + u[None, :, None] + u[None, None, :]
        weighted_norm = (degree[:, None] * mat**2).sum()
        near(
            lam + np.sum((s * mat) ** 2) + weighted_norm / 2,
            np.sum((t * total_weight) ** 2) / 6,
            "Common tensor sum of squares",
        )
        pp = np.linalg.norm(np.maximum(u, 0))
        pm = np.linalg.norm(np.minimum(u, 0))
        check(2 * n * pp * pm + 1 + lam >= -1e-6, "Eigenmatrix signs")


def contractions(h, w, r, d, q):
    n = len(h)
    e = np.ones(n) / np.sqrt(n)
    s = h.sum(axis=0).ravel()
    neg = q[:, d < -1e-7]
    u = (neg @ (neg.T @ s)).reshape(n, n)
    if np.linalg.norm(u) < 1e-7:
        return
    u /= np.linalg.norm(u)
    near(u, u.T, "Symmetry of the negative projection")
    vx = np.einsum("i,jk->ijk", e, u)
    vy = vx.transpose(2, 0, 1)
    vz = vx.transpose(1, 2, 0)
    near((vx * vy).sum(), np.linalg.norm(u @ e) ** 2, "Tensor angle")
    near(
        np.linalg.norm(vx + vy + vz) ** 2,
        3 + 6 * np.linalg.norm(u @ e) ** 2,
        "Norm of the three directions",
    )
    near((vx * h).sum(), u.ravel() @ s / np.sqrt(n), "Contraction of h")
    near((vx * w).sum(), u.ravel() @ r @ s / np.sqrt(n), "Contraction of W")


def case(edges, n, show=False):
    h = tensor(edges, n)
    w = loose_tensor(h)
    sym = symmetrize(edges, n)
    sw = loose_tensor(sym)
    check(int(sw.sum()) == 6 * int(w.sum()), "Loose triangle factor")
    check(
        np.array_equal(sym, sym.transpose(1, 2, 0))
        and np.array_equal(sym, sym.swapaxes(1, 2)),
        "Symmetry",
    )
    r, eig, q, b = check_mode(sym, sw)
    dim = 3 * n
    coupling((r, eig, q, b), (r, eig, q, b), dim)
    restrictions(sym, r, eig, q)
    contractions(sym, sw, r, eig, q)
    diag = np.arange(dim) * (dim + 1)
    check(np.array_equal(r[np.ix_(diag, diag)], sym.sum(axis=0)), "Diagonal block")
    check(r[diag].sum() == r[np.ix_(diag, diag)].sum(), "Diagonal invariance")
    modes = []
    for a in range(3):
        modes.append(check_mode(h, w))
        rr = modes[-1][0]
        ids = [
            (n * ((a + 1) % 3) + i) * dim + n * ((a + 2) % 3) + j
            for i, j in product(range(n), repeat=2)
        ]
        check(np.array_equal(r[np.ix_(ids, ids)], rr), "Copy of an original block")
        check(r[ids].sum() == rr.sum(), "Block invariance")
        h = h.transpose(1, 2, 0)
        w = w.transpose(1, 2, 0)
    for a in range(3):
        coupling(modes[a], modes[(a + 1) % 3], n)
    key, g = gamma(sym, eig, q, b)
    if show:
        near(key, [-1.0, 0.0, 1.0], "Example eigenvalues")
        near(g, [[1.5, 3, -1.5], [3, 6, 3], [-1.5, 3, 1.5]], "Signed example")
        print("Loose triangle Gamma, order -1, 0, 1")
        print(g.round(5))
    return key, g


def lift_example():
    # Three independent blocks. Each pair of blocks shares just one part.
    n = 7
    B = [0, 1, 3]  # No nonconstant three-term arithmetic progressions in Z/7Z.
    base = {(x, (x + a) % n, (x + 2 * a) % n) for x in range(n) for a in B}
    check(admissible(base), "Inadmissible base")
    rng = np.random.default_rng(42)
    trials = []
    for _ in range(25):
        t = np.zeros((2 * n,) * 3, dtype=np.int64)
        for i in range(3):
            p = rng.permutation(n), rng.permutation(n), rng.permutation(n)
            for e in base:
                t[tuple(int(p[j][e[j]]) + n * (i == j) for j in range(3))] = 1
        w = loose_tensor(t)
        for _axis in range(3):
            check(
                int((w * t.sum(axis=0)).sum()) == 0, "Forbidden configuration in lift"
            )
            t, w = t.transpose(1, 2, 0), w.transpose(1, 2, 0)
        trials.append(int(w.sum()))
    return trials


def census(n):
    """Count all systems and run spectral checks once per admissible orbit."""
    total = valid = classes = 0
    seen = set()
    for edges in systems(n):
        total += 1
        if not admissible(edges):
            continue
        valid += 1
        if edges not in seen:
            case(edges, n)
            seen.update(orbit(edges, n))
            classes += 1
    check(valid == len(seen), "Incomplete orbit partition")
    return total, valid, classes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", "--orden", type=int, choices=[2, 3], default=3)
    n = parser.parse_args().order
    case({(0, 0, 1), (0, 1, 0), (1, 0, 0)}, 2, show=True)
    total, valid, classes = census(n)
    print(
        f"Order {n}: {total} systems, {valid} admissible, {classes} isomorphism classes."
    )
    trials = lift_example()
    print(
        "Three-block construction, 25 trials, T minimum / mean / maximum",
        min(trials),
        float(np.mean(trials)),
        max(trials),
    )
    print("All checks passed.")


if __name__ == "__main__":
    main()
