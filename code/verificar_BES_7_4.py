"""Exhaustive labeled checks from Note 02. Include the empty system.

Run "uv run --locked python verificar_BES_7_4.py --order 2" in code/.
Counting uses integers. See docs/VALIDATION.md for spectral tolerances.
"""

import argparse
from collections import Counter
from itertools import combinations

import numpy as np


def check(ok, message, h):
    if not ok:
        raise AssertionError(f"{message}\nTriples: {np.argwhere(h).tolist()}")


def enumerate_systems(q):
    """Fill one cell at a time without reusing a symbol in a row or column."""
    h = np.zeros((q, q, q), dtype=np.int64)
    rows, cols = [0] * q, [0] * q

    def step(k):
        if k == q * q:
            yield h.copy()
            return
        i, j = divmod(k, q)
        yield from step(k + 1)
        for z in range(q):
            bit = 1 << z
            if (rows[i] | cols[j]) & bit:
                continue
            rows[i] |= bit
            cols[j] |= bit
            h[i, j, z] = 1
            yield from step(k + 1)
            h[i, j, z] = 0
            rows[i] ^= bit
            cols[j] ^= bit

    yield from step(0)


def direct_counts(h):
    """Independent oracle using only the number of vertices covered by each subset."""
    edges = [tuple(e) for e in np.argwhere(h)]
    t = sum(
        all(len(set(axis)) == 2 for axis in zip(*group))
        for group in combinations(edges, 3)
    )
    pasch = 0
    f = [0, 0, 0]
    for group in combinations(edges, 4):
        shape = [len(set(axis)) for axis in zip(*group)]
        if sum(shape) <= 7:
            if sum(shape) == 6:
                pasch += 1
            else:
                f[shape.index(3)] += 1
    return t, pasch, f


def sum_squares(matrices):
    """Sum (M_i M_j^t)^2 over ordered pairs i != j."""
    products = matrices[:, None] @ matrices[None].swapaxes(-2, -1)
    i = np.arange(len(matrices))
    products[i, i] = 0
    return (products @ products).sum(axis=(0, 1))


def operator_matrix(h):
    """Matrix of R_X in the cell basis (y,z)."""
    size = h.shape[1] * h.shape[2]
    r = np.einsum("iyc,ibz->yzbc", h, h).reshape(size, size)
    np.fill_diagonal(r, 0)
    return r


def verify(h):
    """Verify a binary incidence tensor of a tripartite linear system."""
    q = max(h.shape)
    m = int(h.sum())
    check(np.all((h == 0) | (h == 1)), "Nonbinary tensor", h)
    for axis in range(3):
        check(np.all(h.sum(axis=axis) <= 1), "Linearity failure", h)
    t, pasch, f = direct_counts(h)
    admissible = pasch + sum(f) == 0
    w = np.einsum("ibc,ajc,abk->ijk", h, h, h) - h
    check(w.min() >= 0 and w.sum() == t, "Cubic trace", h)
    check((h * w).sum() == 4 * pasch, "Pasch count", h)
    ds = []
    moments = []
    for axis in range(3):
        a = h
        b = a.transpose(1, 2, 0)
        c = a.transpose(2, 0, 1)
        o = w.reshape(len(a), -1) @ a.reshape(len(a), -1).T
        check(
            np.array_equal(o, sum_squares(b.swapaxes(-2, -1))), "Contraction from B", h
        )
        check(np.array_equal(o, sum_squares(c)), "Contraction from C", h)
        d = int(o.sum())
        check(d == 2 * f[axis] + 4 * pasch, "Defects by part", h)
        s = h.sum(axis=0)
        check(d == (w * s).sum(), "Support of W", h)
        ds.append(d)

        r = operator_matrix(h)
        v = s.ravel()
        u = 1 - v
        check(np.array_equal(r, r.T), "Symmetry of R", h)
        check(np.array_equal(r @ v, w.sum(axis=0).ravel()), "Action on S", h)
        check(v @ r @ v == d, "Defect quadratic form", h)
        moments.append(int(np.trace(r @ r @ r)))
        check(
            np.array_equal(a.reshape(len(a), -1) @ r, w.reshape(len(a), -1)),
            "Action on slices",
            h,
        )
        eigenvalues = np.linalg.eigvalsh(r)
        tol = 1e-8
        check(np.max(np.abs(eigenvalues)) <= np.sqrt(m) + tol, "Norm of R", h)
        if admissible:
            degrees = h.sum(axis=(1, 2))
            missing = int((degrees * (degrees - 1)).sum() // 2) - t
            check(v @ r @ u == t and u @ r @ u == 2 * missing, "Compression of R", h)
            lam = max(0.0, -float(eigenvalues[0]))
            rhs = lam * m * (2 * missing + lam * (v.size - m))
            check(t * t <= rhs + tol * q**6, "Spectral inequality", h)
        h = b
        w = w.transpose(1, 2, 0)
    check(len(set(moments)) == 1, "Third moments", h)
    check((sum(ds) == 0) == admissible, "Characterization", h)
    check(
        2 * sum(ds) - 5 * int((h * w).sum()) == 4 * (sum(f) + pasch),
        "Exact count of forbidden quadruples",
        h,
    )
    return admissible, t, ds


def examples():
    h = np.zeros((3, 2, 2), dtype=np.int64)
    h[0, 0, 0] = h[0, 1, 1] = h[1, 0, 1] = h[2, 1, 0] = 1
    check(verify(h) == (False, 2, [2, 0, 0]), "Four-edge example", h)
    for k in (1, 2, 3, 5):
        h = np.zeros((k + 1,) * 3, dtype=np.int64)
        for i in range(1, k + 1):
            h[0, i, i] = h[i, 0, i] = h[i, i, 0] = 1
        check(verify(h) == (True, k, [0, 0, 0]), "Multiplicity", h)


def census(q):
    """Run all checks and report the full Note 02 table for one order."""
    counts = Counter()
    for h in enumerate_systems(q):
        valid, t, ds = verify(h)
        counts["total"] += 1
        counts["admissible"] += int(valid)
        counts["admissible with loose triangles"] += int(valid and t > 0)
        counts["pass both X tests but fail the remaining test"] += int(
            ds[1] == ds[2] == 0 and ds[0] > 0
        )
        if valid:
            counts["maximum admissible edges"] = max(
                counts["maximum admissible edges"], int(h.sum())
            )
    return dict(counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--order", "--orden", type=int, choices=[2, 3], default=3)
    q = parser.parse_args().order
    examples()
    counts = census(q)
    print(f"Order {q}. All checks passed.")
    for key, value in counts.items():
        print(f"{key}: {value}")


if __name__ == "__main__":
    main()
