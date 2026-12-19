The (7,4) conjecture remains open. This repository does not solve it; it collects reformulations, an n²/18 bound, and barriers to a spectral approach.

# Brown–Erdős–Sós (7,4)

Let $f_3(n,7,4)$ be the largest number of triples on $n$ vertices such that any four distinct triples cover at least eight vertices. The conjecture asks whether $f_3(n,7,4)=o(n^2)$.

The bound in the opening line is **asymptotic**, $f_3(n,7,4)\le n^2/18+o(n^2)$. Note 01 reconstructs an argument for the coefficient attributed to Wu–Peng. The reconstruction has not been compared with the original preprint. This repository makes no priority claim.

Start with the [four-page summary](notes/00_resumen/summary.pdf). The [claim register](docs/STATUS.md) distinguishes proved implications, reconstructed results, finite checks and open assertions. The [references](docs/REFERENCES.md) say which sources were checked.

## Notes

| Note | Contents | PDF | LaTeX |
|---|---|---|---|
| 00 | Results, explicit barriers and open questions | [Summary](notes/00_resumen/summary.pdf) | [Source](notes/00_resumen/summary.tex) |
| 01 | Link compatibility, double counting, matching rectangles and the asymptotic bound | [Link graphs](notes/01_enlaces/links.pdf) | [Source](notes/01_enlaces/links.tex) |
| 02 | Partial permutations, the triangle tensor, defect counts and cell operators | [Matrices](notes/02_matrices/matrices.pdf) | [Source](notes/02_matrices/matrices.tex) |
| 03 | Symmetrization, signed spectral weights, stable rank and the three-copy construction | [Eigenspaces](notes/03_autoespacios/eigenspaces.pdf) | [Source](notes/03_autoespacios/eigenspaces.tex) |

Here $n$ is the total vertex count and $N$ is the size of one part after the tripartite reduction. Note 02 uses $\ell_i=\max(0,-\lambda_{\min}(R_i))$. Note 03 also considers $\ell_i^{\mathrm{vis}}$, restricted to eigenspaces with nonzero projection of the shadow. The universal claim $\min_i\ell_i=o(N)$ and Note 03 (11) are each **equivalent to the conjecture**. Replacing the conjecture by either estimate gives no progress on the asymptotic bound.

## Reproduce the checks

**Quick check** — With Make, uv and elan installed, run `make check` from the repository root for pytest and Lean. Use `make all` to rebuild the PDFs as well. The individual commands below work without Make.

Install [uv](https://docs.astral.sh/uv/). From the repository root run

```sh
cd code
uv sync --locked
uv run --locked pytest -q
uv run --locked python verificar_BES_7_4.py --order 2
uv run --locked python verificar_BES_7_4.py --order 3
uv run --locked python verificar_autoespacios_BES.py --order 2
uv run --locked python verificar_autoespacios_BES.py --order 3
cd ..
```

The scripts default to order 3. Python ≥3.10, NumPy 2.2.6 and pytest 8.4.2 are specified in [pyproject.toml](code/pyproject.toml). The [lockfile](code/uv.lock) fixes the resolved environment. Python 3.12 is the recommended interpreter. For a newer interpreter without a compatible NumPy wheel, use `uv sync --locked --python 3.12`.

| Order | Labeled linear systems | Admissible | Admissible isomorphism classes |
|---|---:|---:|---:|
| 2 | 35 | 33 | 5 |
| 3 | 11,776 | 6,256 | 21 |

Both enumerations include the empty system. Isomorphisms allow permutations within each part and permutations of the three parts. Counts are exact. [Validation details](docs/VALIDATION.md) list numerical tolerances, additional table entries and the scope of each check.

## Check the Lean proofs

With [elan](https://github.com/leanprover/elan) installed, the first build obtains the pinned Lean 4.19.0 toolchain. Only the Lean standard library is needed.

```sh
cd lean
lake build
lake env lean Audit.lean
cd ..
```

[BES.lean](lean/BES.lean) proves the four-position rectangle characterization for arbitrary part labels, the diagonal crossing implication and two arithmetic consequences of double counts. [Audit.lean](lean/Audit.lean) prints the axioms used. The scope excludes the asymptotic bound and spectral arguments.

## Rebuild the PDFs

Install TeX Live with pdfLaTeX, Latin Modern, AMS fonts, `mathtools`, `microtype`, `booktabs`, `fancyhdr`, TikZ, `hyperref` and `bookmark`. From the repository root run

```sh
python3 notes/build.py
```

The script compiles each note twice, checks the page map and rejects missing characters and overfull boxes. Use `python3 notes/build.py --note 03` for a single note. All articles import [common.tex](notes/common.tex).

## Provenance

These research notes were generated with AI assistance during a working session and are pending review by specialists. This English edition translates and typesets the three session notes, adds the summary, and packages both verification scripts with regression tests and a partial Lean formalization. The original directory and script names remain for continuity. A finite check cannot establish a limiting assertion.

## Citation and licensing

Use [CITATION.cff](CITATION.cff) for this edition. The [license notice](LICENSE) assigns CC BY 4.0 to the notes and documentation and MIT to the software. The bibliography records external contributions separately.
