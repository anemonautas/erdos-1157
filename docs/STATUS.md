# Claim register

**The Brown–Erdős–Sós (7,4) conjecture remains open.** No result here establishes $f_3(n,7,4)=o(n^2)$. The estimate in (11) and the minimum-eigenvalue target are equivalent to that conjecture. They give no asymptotic progress toward solving it.

Page numbers refer to the distributed English PDFs. [Note 00](../notes/00_resumen/summary.pdf) summarizes results on p. 1, barriers on pp. 2–3 and open questions on p. 4. Rows below point to the detailed proofs when available. Notation is local to each note. In particular $n$ counts all vertices, $N$ counts one part and $T$ counts loose triangles.

| Status | Meaning |
|---|---|
| `proved` | A written argument is included, under the stated assumptions. Conditional deductions do not assert the existence of a counterexample. Specialist review is pending. |
| `numerically checked (N≤3)` | A finite census or comparison for the original system of order two or three. Counts use integers. Eigenvalue tests use the documented floating point tolerances. |
| `conjectural` | An unresolved assertion or research target. |
| `reconstructed from the literature` | A literature result or input is restated or reconstructed. The [reference register](REFERENCES.md) records which passages were inspected. |

The [Lean scope](VALIDATION.md#lean-scope-and-audit) is limited to the four-position obstruction, its diagonal consequence and two arithmetic implications. A `proved` entry is not automatically a formal proof.

## [Note 01 · Link graphs](../notes/01_enlaces/links.pdf)

| ID | Result | Location | Status |
|---|---|---|---|
| L01 | Pair-sharing components have at most three triples. Linearization costs at most $2n/5$ deletions for $n\ge7$. | 01 p. 1 | `proved` |
| L02 | The three cyclic link membership tests characterize consistency with one triple system. | 01 p. 1 | `proved` |
| L03 | The restricted union of two links has path length at most two at adjacent roots and three otherwise, with no cycle, iff the linear system is admissible. | 01 pp. 1–2 | `proved` |
| L04 | At most one shadow crossing per pair of link edges is necessary and sufficient. | 01 p. 2 (1) | `proved` |
| L05 | If $acy$ completes the sole crossing of $xab,xcd$, the pair $xy$ is absent. | 01 p. 2 | `proved` |
| L06 | $P=\sum_x\binom{d_x}{2}$, $\sum_xd_x=3m$, $P-U=3T$. | 01 p. 3 | `proved` |
| L07 | Outside adjacencies satisfy $j\le2$. The count of $j=2$ is $3T$, giving $4P=(n-3)m-Z+3T$. | 01 p. 3 | `proved` |
| L08 | Crossing budget $3P+U+Z=(n-3)m$. Lean checks elimination of $T$ from L06–L07. | 01 p. 3 (2) | `proved` |
| L09 | Exact degree-variance formula and $m\le n(2n+3)/27$ in the linear case. The GS26 comparison is unchecked. | 01 p. 3 | `proved` |
| L10 | The shadow has exactly $m+T$ triangles, including $m$ edge-disjoint triangles. | 01 p. 3 | `proved` |
| L11 | Triangle removal lemma used as an external input [CF12]. | 01 p. 3, 02 p. 5 | `reconstructed from the literature` |
| L12 | $T=o(n^3)$ iff $m=o(n^2)$ for admissible linear sequences, by L10–L11 and degree bounds. | 01 p. 3 | `proved` |
| L13 | Two nested block approximations with coarse and fine cut errors and bounded mean difference. | 01 p. 4 (3) | `proved` |
| L14 | Matching rectangle inequality $A(S_z,T_z)\le(m_z^2+m_z)/2$. | 01 p. 4 (4) | `proved` |
| L15 | Excess bound $\sum_X (\lvert X\rvert/n)\beta_X^2\le K/n+5\eta$ and cut approximation by matrices at most $1/2$. | 01 p. 5 | `proved` |
| L16 | Cut continuity for edge, two-edge and triangle densities. The resulting sandwich implies $p\le1/3+o(1)$. | 01 p. 5 | `proved` |
| L17 | **$f_3(n,7,4)\le n^2/18+o(n^2)$, reconstructed and attributed to Wu–Peng [WP26]. The original paper has not been checked.** | 01 pp. 4–5, 00 p. 1 | `reconstructed from the literature` |
| L18 | A random tripartition retains $2/9$ of the triples in expectation. Padding preserves the asymptotic reduction. | 01 p. 6, 02 p. 5 | `proved` |
| L19 | $P_3(X)=T$, $P_2(X)=U_Y+U_Z$, $W_X=U_X+T$. | 01 p. 6 (5) | `proved` |
| L20 | Any tournament occurs in one link using one private root per arrow. | 01 p. 6, 00 p. 2 | `proved` |

L13–L16 refer to the arguments written out for the reconstruction. They are not claims of novelty or certification of the source’s proof.

## [Note 02 · Partial permutation matrices](../notes/02_matrices/matrices.pdf)

| ID | Result | Location | Status |
|---|---|---|---|
| M01 | Three consistent families of partial permutations with disjoint supports within each family. | 02 p. 1 (1) | `proved` |
| M02 | Alternating products square to zero in admissible systems. Image lies in kernel and rank is at most half the dimension. | 02 p. 1 | `proved` |
| M03 | A four-triple rectangle passes both tests in one part while violating admissibility. | 02 p. 1 | `proved` |
| M04 | The cubic trace minus the incidence tensor counts loose triangles by tips. Its sum is $T$. | 02 p. 2 (2) | `proved` |
| M05 | Four distinct linear triples on at most seven vertices are exactly a filled rectangle with a repeated diagonal label in some projection. Lean checks the local shape and diagonal. | 02 p. 2, 03 p. 2 | `proved` |
| M06 | All three tip pairs must be absent whenever $W_{xyz}>0$. This characterizes admissibility. | 02 p. 2 (3) | `proved` |
| M07 | The three-triples-per-index family realizes arbitrarily large $W_{000}=k$. | 02 p. 2 | `proved` |
| M08 | Each defect equals a tensor contraction and two sums of alternating squares. Three square families suffice. | 02 p. 3 (4) | `proved` |
| M09 | Defect multiplicities $d_X=2F_X+4P$, $\langle W,h\rangle=4P$ with $P$ counting Pasches. | 02 p. 3 | `proved` |
| M10 | Exact number of forbidden four-edge sets from the defects. Lean checks the identity assuming M09. | 02 p. 3 (5) | `proved` |
| M11 | Cell operator is self-adjoint and loop-free. Its slice action recovers $W$. Admissibility is equivalent to independence in all three cell graphs. | 02 p. 4 (6) | `proved` |
| M12 | The two-matrix compression has entries $0,T,2U_X$. A loose triangle forces a negative eigenvalue. | 02 p. 4 (7) | `proved` |
| M13 | The three cell operators have identical third spectral moments. | 02 p. 4 | `proved` |
| M14 | Positive semidefinite compression gives the determinant inequality for $T^2$. | 02 p. 5 (8) | `proved` |
| M15 | Row sums of $R_i^2$ are at most $m$. Therefore $\lVert R_i\rVert_{F\to F}\le\sqrt m$ and $(T/N^3)^2\le\min_i\ell_i/N\le\sqrt m/N$. | 02 p. 5 (9) | `proved` |
| M16 | The universal estimate $\min_i\ell_i=o(N)$ is equivalent to the conjecture. **Equivalence only, no progress on the asymptotic bound.** | 02 p. 5, 00 p. 4 | `proved` |
| M17 | The modular parity example is linear with eigenvalue $-N/2$ and violates the square-zero tests. | 02 p. 6 | `proved` |
| M18 | Labeled table for orders 2 and 3, including totals 35 and 11,776 and admissible counts 33 and 6,256. | 02 p. 6 | `numerically checked (N≤3)` |

## [Note 03 · Negative eigenspaces](../notes/03_autoespacios/eigenspaces.pdf)

| ID | Result | Location | Status |
|---|---|---|---|
| E01 | **Symmetrization barrier.** Six permutations preserve admissibility, multiply density by $2/3$ and allow the three matrix operators to coincide. | 03 p. 1, 00 p. 2 | `proved` |
| E02 | The diagonal block acts by the original shadow adjacency matrix. It gives a direction of quotient $-m/N$ orthogonal to the new shadow. | 03 p. 2 (3) | `proved` |
| E03 | The six ordered blocks between distinct original parts are invariant and carry the original operators. | 03 p. 2 | `proved` |
| E04 | The three lifted operators satisfy $L_Xh=L_Yh=L_Zh=W$. | 03 pp. 2–3 (2), (4) | `proved` |
| E05 | Sign compensation $\sum_i\lambda_i a_i a_i^\top=0$ and the eigenbasis transfer equations between parts. | 03 p. 3 | `proved` |
| E06 | $\Gamma$ has the stated row sums and weighted row sums, with $-D/2\preceq\Gamma\preceq D$. | 03 p. 3 (5) | `proved` |
| E07 | **Signed-weight barrier.** One symmetrized loose triangle has $\Gamma_{-1,1}=-3/2$, defeating nonnegative averaging. | 03 p. 4, 00 p. 2 | `proved` |
| E08 | Spectral weights sum to $m$ with first moment zero. The visible magnitude satisfies $T^2/N^2\le\lVert RS\rVert_F^2\le\ell^{\mathrm{vis}}m^{3/2}$. | 03 p. 4 (6) | `proved` |
| E09 | With $t=T/N^3$, spectral mass at or below $-t^2N/4$ is at least $t^2N^2/4$. | 03 p. 4 (7) | `proved` |
| E10 | Subsequence decomposition $S=D+F$ with bounded-complexity row approximations to $D$ and $\lVert F\rVert_{\mathrm{op}}=o(N)$. | 03 p. 5 | `proved` |
| E11 | Under positive density the structured term satisfies $\langle D,RD\rangle\ge aN^3$ for some $a>0$. | 03 p. 6 (9) | `proved` |
| E12 | Matrix norm control and polynomial filtering give a high-stable-rank unit direction in the negative spectral subspace with shadow overlap $\ge bN$, conditionally on positive density. It need not be a single eigenvector. | 03 pp. 5–6 (8) | `proved` |
| E13 | Row and column mass bounds in spectral subspaces with eigenvalue magnitude at least $cN$. | 03 p. 7 | `proved` |
| E14 | Tensor sum of squares and the lower eigenvalue bound $-1-\max_y d_y/2$ on symmetric matrices. | 03 p. 7 | `proved` |
| E15 | Under E12 and symmetry both matrix signs of a suitable direction have divergent stable rank. | 03 p. 7 | `proved` |
| E16 | A direction from E12 can also satisfy $\langle U,RS\rangle\le-bcN^2$. | 03 p. 8 | `proved` |
| E17 | The three constant-vector tensor placements are asymptotically orthogonal with the stated correlations against $h,W$ under E12. | 03 p. 8 | `proved` |
| E18 | Under E12 and symmetry the squared error of fixed CP rank approximations to $W$ is at least $(3b^2c^2-o(1))N^3$. | 03 p. 8, 00 p. 4 | `proved` |
| E19 | Independent three-block lift preserves admissibility with $N_*=2N$, $m_*=3m$, and some labeling has $T_*\ge\delta^3N^3$. | 03 p. 9 | `proved` |
| E20 | The lift forces $\ell_{*,i}^{\mathrm{vis}}/N_*\ge\delta^{9/2}/(8\cdot3^{3/2})$ simultaneously. | 03 p. 9 (10) | `proved` |
| E21 | Behrend’s progression-free lower bound as reported by Elkin [Elkin08]. | 03 p. 9, 00 p. 3 | `reconstructed from the literature` |
| E22 | Modular progression-free base is linear and admissible with $T=0$. | 03 p. 9 | `proved` |
| E23 | **Behrend barrier for $T$.** The lifted base gives $T\ge N^3\exp(-O(\sqrt{\log N}))$. No universal fixed power saving. | 03 p. 9, 00 p. 3 | `proved` |
| E24 | **Behrend barrier for $\ell$.** The same lift gives $\min_i\ell_i^{\mathrm{vis}}\ge N\exp(-O(\sqrt{\log N}))$, hence also for the full magnitudes. | 03 p. 9, 00 p. 3 | `proved` |
| E25 | Symmetrization multiplies the loose triangle count by six. | 03 p. 10 | `proved` |
| E26 | **Criterion (11) is equivalent to the conjecture.** This is a reformulation and gives no progress on the required asymptotic upper bound. | 03 p. 10 (11), 00 p. 4 | `proved` |
| E27 | Hidden diagonal eigenmatrix of the symmetrized regular Behrend base, eigenvalue $-\lvert B\rvert$ and stable rank $2N$ in the base dimensions. | 03 p. 10 | `proved` |
| E28 | Admissible orbits 5 and 21. Representative checks include the sign matrix, changes of basis and tensor contractions. | 03 pp. 3–4, 7–8, 10 | `numerically checked (N≤3)` |

## Open estimates

| ID | Assertion | Location | Status |
|---|---|---|---|
| O01 | Brown–Erdős–Sós $(7,4)$, $f_3(n,7,4)=o(n^2)$. | 00 pp. 1, 4 | `conjectural` |
| O02 | $T=o(N^3)$ or equivalently $P_3(X)=o(N^3)$ for all admissible linear tripartite sequences. Equivalent to O01. | 01 pp. 3, 6 | `conjectural` |
| O03 | $\min_i\ell_i=o(N)$ universally. Equivalent to O01 by M16, with no asymptotic progress. | 02 p. 5, 00 p. 4 | `conjectural` |
| O04 | $\lVert P_{\le-cN}S\rVert_F=o(N)$ for every fixed $c>0$ on symmetrized sequences. This is the estimate in (11), equivalent to O01 by E26, with no asymptotic progress. | 03 p. 10 (11), 00 p. 4 | `conjectural` |
| O05 | Can positivity of $\Phi$ and square-zero alternating products rule out the high-rank overlap in E12? | 00 p. 4 | `conjectural` |
| O06 | Does $W$ admit a CP rank bound depending only on the allowed squared error fraction at scale $N^3$? An affirmative result for every tolerance would contradict E18 under positive density. | 00 p. 4 | `conjectural` |

The Behrend examples exclude power savings and allow a vanishing density. None is a counterexample to O01.
