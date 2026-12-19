# Validation guide

## Reproduction

Run these commands from the repository root with [uv](https://docs.astral.sh/uv/) installed.

```sh
cd code
uv run --locked pytest -q
uv run --locked python verificar_BES_7_4.py --order 2
uv run --locked python verificar_BES_7_4.py --order 3
uv run --locked python verificar_autoespacios_BES.py --order 2
uv run --locked python verificar_autoespacios_BES.py --order 3
cd ..
```

Python 3.10 and 3.12 were tested with NumPy 2.2.6 and pytest 8.4.2. Both scripts accept the legacy `--orden` alias. The environment is resolved through `code/uv.lock`. All mathematical inputs are generated locally.

## What is enumerated

The sample space consists of partial Latin squares with fixed row, column and symbol sets of size $N$. The entries are empty or contain one symbol, with no symbol repeated in any row or column. The empty system occurs once. The count differs from the count of arbitrary hypergraphs on $3N$ vertices.

| Quantity | Order 2 | Order 3 | Source |
|---|---:|---:|---|
| Labeled linear systems | 35 | 11,776 | Note 02 p. 6 |
| Admissible systems | 33 | 6,256 | Note 02 p. 6 |
| Admissible with at least one loose triangle | 8 | 3,456 | Note 02 p. 6 |
| Both tests in $X$ pass while the remaining defect is positive | 0 | 432 | Note 02 p. 6 |
| Maximum admissible number of triples | 3 | 6 | Note 02 p. 6 |
| Admissible isomorphism classes | 5 | 21 | Note 03 p. 10 |

[The matrix script](../code/verificar_BES_7_4.py) represents systems as integer tensors. Its oracle counts covered vertices in all three-edge and four-edge subsets. It tests both square-sum identities for every part, the defect formula, the third moments and the spectral inequalities.

[The eigenspace script](../code/verificar_autoespacios_BES.py) independently enumerates edge sets. It uses direct four-edge support sizes for admissibility. It takes the orbit under $S_N^3\rtimes S_3$, allowing independent permutations of the labels and permutations of the three parts. It checks the number of systems covered by the orbits. The detailed spectral checks use one representative per admissible orbit and its symmetrization, whose part size is $3N$.

[The tests](../code/tests/test_notes.py) compare both outputs with fixed values, independently build ordinary shadows for the crossing test and budget, check the Pasch and four-edge examples, and verify the signed matrix and parity example. The additional lift smoke test uses $N=7$, $B=\{0,1,3\}$ modulo 7, NumPy’s default random generator with seed 42, and 25 independent relabelings. The resulting triangle counts have minimum 20, sum 670, mean 26.8 and maximum 32. This is a fixed finite example separate from exhaustive orders 2 and 3.

## Floating point policy

Combinatorial counts and cell actions use exact integer comparisons at the enumerated sizes. Symmetric eigensolvers use double precision. The following tolerances are for reproducing small cases. They give no certified interval for large matrices.

| Check | Tolerance or convention |
|---|---|
| Note 02 norm and determinant | Add $10^{-8}$ to the norm bound and $10^{-8}q^6$ to the determinant bound, with $q$ the largest part size. |
| Note 03 generic equalities | NumPy `allclose` with absolute tolerance $3\cdot10^{-7}$ and relative tolerance $2\cdot10^{-8}$ against the second argument. |
| Degeneracy and visibility | Group by eigenvalue rounded to seven decimals. Sum squared shadow coefficients within each group. Visibility requires weight above $10^{-13}$ and eigenvalue below $-10^{-8}$ for the negative test. |
| Visible bound and projection mass | Slack $10^{-5}$ for $T^2\le\ell^{\mathrm{vis}}m^{3/2}N^2$. The cutoff includes an extra $10^{-9}$ and the mass slack is $10^{-6}$. |
| Signed weights | Retain blocks with $v_\lambda>10^{-7}$. Each positive semidefinite test allows a smallest eigenvalue greater than $-10^{-6}$. |
| Rows and signs | Row norm squared slack $10^{-7}$. Test eigenvalues below $-10^{-8}$, skip symmetric projections of norm at most $10^{-7}$, and allow $10^{-6}$ slack for the sign inequality. |
| Tensor contractions | Form the test matrix from the shadow projection for eigenvalues below $-10^{-7}$. Skip projected norms below $10^{-7}$. |

The projection is tested through invariant subspaces so a different orthonormal basis for a repeated eigenvalue does not change the intended test. Rounding can group close eigenvalues. These checks complement the written proofs.

## Lean scope and audit

```sh
cd lean
lake build
lake env lean Audit.lean
cd ..
```

[Lean 4.19.0](../lean/lean-toolchain) and its standard library suffice. The kernel checks the declarations in [BES.lean](../lean/BES.lean). The four positions represent four distinct triples. A column records their labels in one part. The three injectivity hypotheses say that projecting the positions onto any two parts is injective, exactly the local linearity condition.

| Declaration | Scope |
|---|---|
| `BES.obstruction` | The sum of the three distinct-label counts is at most seven iff some pair of columns splits into two pairs each and the remaining column repeats a label. Injectivity forces different pairings, hence a filled rectangle. |
| `BES.diagonal` | With the repeated label at positions one and two, the remaining positions are the opposite crossings in one of the two orders. |
| `BES.crossing_budget` | Eliminates $T$ given the two double-count identities of Note 01 p. 3, with $B=(n-3)m$. |
| `BES.defect_count` | Checks the cleared-denominator equality in Note 02 (5) given the four multiplicity identities. |

The two arithmetic proofs assume the underlying counts. The Lean files do not establish triangle removal, regularity, the asymptotic coefficient, the spectral claims or the conjecture. [Audit.lean](../lean/Audit.lean) prints the dependency set of each theorem. The checked declarations use only standard Lean axioms from `propext`, `Classical.choice` and `Quot.sound`. There are no placeholders or project axioms.

## PDF consistency

`python3 notes/build.py` runs pdfLaTeX twice per source in a temporary directory, using the common layout. It checks the expected 4, 6, 6 and 10 pages, missing glyphs, unresolved references and overfull boxes. This protects the page map in [STATUS.md](STATUS.md). TeX Live versions can affect typography. The compiled PDFs are included for direct review.
