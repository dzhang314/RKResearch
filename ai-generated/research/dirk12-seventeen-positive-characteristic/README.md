# Seventeen stages for DIRK order twelve in positive characteristic

**Every nonzero commutative ring of positive characteristic in which 12! is invertible admits an exact order-twelve DIRK tableau with seventeen stages.** There is no field or reducedness assumption. The construction chooses a tableau according to the characteristic. It also gives a 17-stage tableau over every admissible ring of $p$-adic integers. This still does not give a single tableau over $\mathbb Z[1/12!]$; the uniform bound in arbitrary rings remains eighteen.

The [rational 17-stage tableau](../dirk12-seventeen-rational-boole/README.md) already works wherever its denominator $D$ is invertible. The [prime-field portfolio](../dirk12-seventeen-all-fields/README.md) supplies the five exceptional primes $13,17,19,23,151$. The new step is a simultaneous two-equation lift of each of those witnesses to every $\mathbb Z/p^e\mathbb Z$, not just reduction to $\mathbb F_p$.

## Two scalar equations control the lifts

Use the same nine-row Boole bank, three genuine copies and eleven reverse suffix rows as the prime-field portfolio. Work near one of the five listed prime-field clock sequences, retaining 0, 1 and the literal rational copy clocks $1/3,1/2,2/3$. The twelve scalar clocks stay distinct modulo $p$. Thus their unique degree-eleven scalar quadrature weights are rational functions of the clocks with unit denominators. The positive moment conditions on the cubic defect $\mathbf G$ have a two-dimensional cofactor space. The first two proper reverse rows are trapezoids in these witnesses. Prescribing their two true defect values $G_i=w_i(1-x_i)^3/6$ determines both cofactor parameters, again with unit denominators. This uses the scores as factors, not divisors.

Index the reverse row at $x=1$ by 0. Its weight is a unit, and its diagonal is set to zero. At rows 1 and 2 put the trapezoidal diagonal $y_i/2$ and terminal tap $w_i y_i/(2w_{m ter})$, where $w_{m ter}$ denotes the score of the reverse terminal at $x=1$. Rows 3 through 10 use the literal five low read equations specified in [the sufficiency argument](LOW-TOP-PROOF.md). On row 3 the first four equations have a unit square pivot. Solve them and take the remaining $\mathbf G$ read as the first scalar residual $R_1$. On row 4 the full five-by-five coefficient matrix has a unit determinant. The subsequent rows contain those columns and admit full unit pivots. This determines a particular solution and a kernel basis by unit operations on each row.

For the top reads, use the copy-band basis whose three degree-two multipliers are the Lagrange polynomials at rows 5, 6, 7. They vanish on the other two selected rows and have unit value, after including the common band factor, on their own row. Rows 8–10 are the copies and do not contribute to these tests. The response on row 5 has only one free parameter, with nonzero residue response in at least one of the two components. The second scalar residual $R_2$ is the determinant of that response direction with the required two-component adjustment. If it vanishes, a unit component determines the row-5 parameter and satisfies both reads. The response directions on rows 6 and 7 span both components with unit minors. Thus their two adjustments can always be paid independently. Rows 0–4 are already fixed; no additional top equation is left.

All the expressions above use fixed unit pivots on a neighbourhood of the residue witness. In particular $(R_1,R_2)$ are rational functions regular at the residue point. The replay checks every used rank and computes the two-variable Jacobians by exact differences modulo $p^2$. Here rows are indexed from 0 in reverse, so the listed variables are clock coordinates, not Runge–Kutta matrix entries.

| Prime | Two adjustable reverse clocks | Jacobian columns mod $p$ | Determinant mod $p$ |
|---:|---:|---|---:|
| 13 | 1, 4 | $(0,11),(6,8)$ | 12 |
| 17 | 1, 6 | $(7,4),(8,3)$ | 6 |
| 19 | 1, 4 | $(0,4),(5,6)$ | 18 |
| 23 | 1, 3 | $(16,19),(1,0)$ | 4 |
| 151 | 1, 3 | $(135,65),(93,33)$ | 71 |

Suppose the two residuals vanish modulo $p^e$. Change the two selected clocks by $p^e$ times a two-vector of residues. The residual vector divided by $p^e$, modulo $p$ at the next precision, changes by exactly the displayed Jacobian applied to that vector. Terms quadratic in the change are multiples of $p^{2e}$, hence zero modulo $p^{e+1}$. All pivots remain units, and the determinant is nonzero. Thus the unique correction cancels both residuals modulo $p^{e+1}$. This proves lifting at every exponent directly. Taking compatible reductions also gives the method over $\mathbb Z_p$; all selected row solutions use fixed unit-pivot formulas.

## Order and the coefficient-ring conclusion

The [low/top sufficiency proof](LOW-TOP-PROOF.md) applies at **every** precision, not just the tested examples. It accounts for all rooted trees by the unique large-child path and uses only units already supplied by 12!. The old copy identities are literal and their denominators are units at all five primes, so the three redirects still leave seventeen stages.

The folded next-order bush value depends only on the clocks and scores. It retains its verified nonzero defect modulo $p$ through every lift. Thus the order remains exactly twelve, including when $p=13$ where the normalized next-order bush identity is impossible. The replay also independently verifies all 7,813 rooted conditions at precisions $p^2$ and $p^4$ for each listed prime.

If a nonzero ring $R$ has positive characteristic $N$ and 12! is a unit, then $N$ is relatively prime to 12!. Factor $N$ into prime powers. On a factor whose prime does not divide $D$, use the rational witness by inverting $D$ there. On a factor at one of the five exceptional primes, use the above lift. Assemble all coefficients entry by entry using the Chinese remainder isomorphism for $\mathbb Z/N\mathbb Z$. Every order-twelve equality holds in the product, and at least one next-order equality fails there. The canonical unital map $\mathbb Z/N\mathbb Z\to R$ is injective, by the definition of characteristic. The resulting tableau over $R$ has exact order twelve. In particular the argument does not infer a lift just from knowing a residue-field tableau.

The [same two-residual charts over Henselian rings](HENSELIAN-COEFFICIENTS.md) also give 17 stages in noncomplete mixed characteristic and after a single faithfully flat étale coefficient extension.

## Reproduce

Run the companion shell script from the repository root:

~~~sh
bash ai-generated/research/dirk12-seventeen-positive-characteristic/replay.sh
~~~

The portable Lean module verifies the five numerical Jacobian determinants and the two-equation adjugate algebra. The all-exponent lifting, copy argument and rooted order sufficiency above are mathematical proofs; this is not a claim of an end-to-end Lean proof of the lift.
