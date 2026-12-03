# Two true source-column squares in the double-first, double-second layout

For order eight on at most ten stages over a characteristic-zero field, take a lower triangular matrix with common nonzero diagonal \(g\). Suppose no active eight-edge chain exists, and the actual height cover has a unique source \(z\), two distinct clocks at each of heights one and two, and singleton heights three through seven. This packet gives two original nonlinear equations, **not by itself a layout exclusion**.

Put \(N=A-gI,\ h=c-g\mathbf 1,\ V=N^3\mathbf 1,\ e=e_z\). The preceding source-coordinate theorem gives \(2Ac-c^2=g^2e,\ e\in F_2,\ b_z=0\). Define
\[
\Lambda_g(t)=(4g-t)(t^2-2gt-g^2)+4g^2t,\qquad Y_i=6V_i+\Lambda_g(h_i).
\]
The shifted quadratic defect and the physical cubic commutator, both consequences of ordinary order, give \(4g^2(Ne)_i=Y_i+4g^3e_i\) on **every** original row, including the source. Since \(Ne\in F_3\), its ordinary entrywise square belongs to \(F_6\). Order eight pays every grade-one test against that square; the source correction is killed by the original \(b_z=0\). In particular \(\sum b_iY_i^2=\sum b_ic_iY_i^2=0\), and the shifted-clock version follows as well. No signed row is squared; no individual weight, source tap, or pairwise difference is divided out.

`SDIRK8OneTwoSourceSquares.first_two_square_moments` is written in namespace `RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo`. `FrontRead.source_edge_read` and `FrontRead.source_square_moments` work under the more general explicitly stated ordinary source-column data. The fresh consumer audits four theorems, separately from the Python literal row and weight controls.

Run `python3 -B direct.py` and compare with `direct-exact.txt`; no third-party packages. From this directory `python3 -B replay.py plan --repo REPO` must produce `closure.txt`; run the same script with `run --repo REPO --build EMPTY --lean LEAN --mathlib-path MATHLIB` for a clean 4.36.0 source build and compare stdout with `native-exact.txt`. Supply only the pinned Mathlib and package libraries, not project objects. `first-check.tsv` is the initial local warning-clean receipt for the new sources; cold replay allows only the exact catalogued warning in the unchanged public `GradedProducts` ancestor.
