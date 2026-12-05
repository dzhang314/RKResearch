# Six unique principal-error optimizers for real ERK4(4)

For an explicit four-stage tableau of classical order four, consider all nine rooted trees of order five. With elementary weight \(w_t=\mathbf b^\top\boldsymbol\Phi_t(A)\), the conventional coefficient is \(\varepsilon_t=(w_t-1/t!)/\sigma(t)\), while the unscaled residual is \(r_t=t!w_t-1\). These differ by a tree-dependent factor \(t!\sigma(t)\).

The ordinary maximum is flat under either normalization: the five-vertex chain forces 1/120 and 1, respectively. The identity \(\mathbf b^\top A=\mathbf b^\top(I-C)\), proved by the same weight-vector independence argument used in the stage-bound research, implies \(c_4=1\). The rooted sum of the four-vertex chain and the two-vertex chain then forces a second absolute error of 1/120 and 1/4, respectively. Both classical RK4 and 3/8 attain these minima. With the two fixed trees removed, a third global minimax step selects a **unique** tableau for each normalization; this equals the optimizer of the lexicographically decreasing list of all nine absolute errors. For sums and Euclidean norms, deleting the fixed trees does not change the minimizer.

| Normalization | Objective | c₂ | c₃ | Minimum |
|---|---|---:|---:|---:|
| Conventional | L1 | .371615106010775 | .600000000000000 | .0210894992104975 |
| Conventional | L2 | .357739385903754 | .591489553794363 | .0119774505372902 |
| Conventional | successive L∞ | .350095966678659 | .583866822862892 | .00103966736086128 (third value) |
| Unscaled | L1 | .399522914752635 | .600000000000000 | 1.55302333768328 |
| Unscaled | L2 | .376926555783936 | .591147566461696 | 1.04394125969900 |
| Unscaled | successive L∞ | .358686781802283 | .634559856425515 | .103283045494292 (third value) |

All six minimizers are globally unique over all real ERK4(4) tableaux, not just nondegenerate clocks: sublevel constraints exclude every exceptional family. The two minimax problems reduce to strict monotonicity of a residual in two coordinates; the finite norms use one-variable cusp/convexity and exact rational Bernstein certificates for positivity and global localization. The two L1 coefficient fields have degree 4 and Galois group S4; minimax fields have degree 5 and Galois group S5. Both L2 fields have degree 28; irreducible eliminants and squarefree modular factors with a 23-cycle prove nonsolvability. A linear subresultant determines c3 rationally from c2, proving that all entries lie in the indicated field. All fields have primitive Galois action and no proper intermediate fields. In particular, only the L1 optima admit radical expressions over Q.

## Reproduction

- `why-these-functionals-extended.tex`: phone-width TeX note extending the earlier weight-vector/functional explanation with the new results.
- `verify_minimax.py`: independent exact tree and tableau reconstruction checks, positivity bounds, and root isolation for the two minimax optima.
- `unscaled/README.md`: full proofs and independent exact rational replays. Run `python exact_lex.py` and `python exact_norms.py` in that folder.
- `conventional/README.md`: full proofs and exact replay; `python exact_certificate.py` regenerates `results.json`.
- `algebraic_degrees.py`: exact rational factorization, modular irreducibility checks and linear subresultants. Run `python algebraic_degrees.py` and compare the output with `algebraic_degrees.txt` (SymPy may emit a deprecation warning for modular comparison implementation).

These are mathematical proofs with exact computer-algebra certificates, not yet Lean formalizations. No empirical prediction or universal numerical superiority follows merely from minimizing these norms.
