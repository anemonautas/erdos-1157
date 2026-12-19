"""Regression targets transcribed independently from Notes 02 and 03."""

from itertools import combinations

import numpy as np
import pytest

import verificar_autoespacios_BES as spec
import verificar_BES_7_4 as mat


@pytest.mark.parametrize(
    "order,total,good,classes,triangles,failures,maximum",
    [
        (2, 35, 33, 5, 8, 0, 3),
        (3, 11776, 6256, 21, 3456, 432, 6),
    ],
)
def test_full_census(order, total, good, classes, triangles, failures, maximum):
    # Both paths enumerate the systems. Only one enumerator builds the orbit partition.
    assert mat.census(order) == {
        "total": total,
        "admissible": good,
        "admissible with loose triangles": triangles,
        "pass both X tests but fail the remaining test": failures,
        "maximum admissible edges": maximum,
    }
    assert spec.census(order) == (total, good, classes)


@pytest.mark.parametrize("n", [2, 3])
def test_crossing_criterion_and_budget(n):
    # Work in the ordinary (uncolored) shadow, keeping part labels distinct.
    for edges in spec.systems(n):
        triples = [frozenset(i * n + v for i, v in enumerate(e)) for e in edges]
        adj = [set() for _ in range(3 * n)]
        for t in triples:
            for v in t:
                adj[v].update(t - {v})
        num_pairs = missing = 0
        ok = True
        for a, b in combinations(triples, 2):
            if a.isdisjoint(b):
                continue
            num_pairs += 1
            cross = sum(len(adj[v] & (b - a)) for v in a - b)
            ok &= cross <= 1
            missing += cross == 0
        assert ok == spec.admissible(edges)
        if ok:
            zeros = sum(
                t.isdisjoint(adj[v])
                for t in triples
                for v in range(3 * n)
                if v not in t
            )
            assert 3 * num_pairs + missing + zeros == (3 * n - 3) * len(edges)


def test_examples_and_non_linearity():
    mat.examples()
    with pytest.raises(AssertionError, match="Linearity"):
        mat.verify(spec.tensor({(0, 0, 0), (0, 0, 1)}, 2))


def test_pasch():
    h = spec.tensor({(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)}, 2)
    assert mat.direct_counts(h) == (4, 1, [0, 0, 0])
    assert mat.verify(h) == (False, 4, [4, 4, 4])


def test_signed_gamma():
    keys, g = spec.case({(0, 0, 1), (0, 1, 0), (1, 0, 0)}, 2)
    np.testing.assert_allclose(keys, [-1.0, 0.0, 1.0], atol=3e-7, rtol=2e-8)
    np.testing.assert_allclose(
        g, [[1.5, 3, -1.5], [3, 6, 3], [-1.5, 3, 1.5]], atol=3e-7, rtol=2e-8
    )


def test_three_blocks():
    values = spec.lift_example()
    assert (len(values), min(values), sum(values), max(values)) == (25, 20, 670, 32)


@pytest.mark.parametrize("n", [4, 6, 8])
def test_linear_but_forbidden_parity_example(n):
    x, y, z = np.indices((n, n, n))
    h = ((x % 2 == 1) & (z == (y + x) % n)).astype(np.int64)
    v = (-1) ** y[0] + (-1) ** z[0]
    assert all((h.sum(axis=i) <= 1).all() for i in range(3))
    assert np.array_equal(mat.operator_matrix(h) @ v.ravel(), -(n // 2) * v.ravel())
    assert np.any(mat.sum_squares(h))
