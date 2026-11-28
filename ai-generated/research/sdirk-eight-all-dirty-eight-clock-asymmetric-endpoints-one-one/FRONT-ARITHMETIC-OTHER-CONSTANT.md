# Asymmetric endpoints, different visible doubles: constant profile and actual arithmetic opener

**Result (2026-11-28).** Over any characteristic-zero field, there is no all-dirty strict ten-stage SDIRK tableau of rooted-tree order eight with exactly eight clock labels, a doubled front endpoint and singleton rear endpoint, exactly one doubled label visible in each literal end triple with the two visible labels different, a true front arithmetic triple, and constant nonzero \(F\) in the eight-clock rank chart. Every actual rear phase is included. Its genuinely affine counterpart is not covered here. No positive characteristic or unrestricted stage-count exclusion is asserted.

## Paid equations from the literal physical phases

Use \(a=-h\) for the doubled front endpoint, \(d\) for the other doubled clock, \(b=h\) for the singleton final endpoint, and \(m=1+h\). Let \(L_3,L_4,D,N,M,A_2,B,f=F/B\) and \(J=B\lambda\) have the meanings of the [front-star rank ingress](FRONT-STAR-OTHER-RANK.md). Crucially \(J\) is **unknown**: neither doubled label is read by both triples. The reflected residual is \(g^\star=g/\lambda\) with nonzero \(\lambda\). For the genuine reflected roles of \(d\) and the other singleton \(y\), use the three actual rear formulas in that companion, denoting the nonzero reflected residuals by \(r_d,r_y\). Both reflected star orders give the stated common pair without permuting stages.

At the front let the two later singleton labels be \(x=a+u,\ z=a+2u\), with \(g_x=\kappa(u)/2,\ g_z=q_{\rm tap}(u)/2\). This uses the actual arithmetic order. The guards include \(u\ne0,\ 3u-2\ne0,\ D_0(u)\ne0\) and both dirty residuals. All measured singleton labels \(x,z,b,y\) are distinct, different from \(a,d\), and have nonzero graph evaluations \(N\). Let \(T,\Phi\) be the quadratic front interpolants of the actual \(g\), respectively \(L_4/g\), at \(a,x,z\); \(g_a=1/2\). Define
\[
 \bar M=\lambda M=\operatorname{interp}_{b,y}\bigl(2N(b),N(y)/r_y\bigr),\quad
 \ell_N=g_x\bar M(x),\quad \ell_D=N(x).
\]
Since \(\lambda=\ell_N/\ell_D\ne0\), both scalars are nonzero. The true front graph relation at \(z\) gives
\[
 G=g_z\bar M(z)\ell_D-\ell_NN(z)=0.
\]
At the three rear sites \(s=b,y,d\) with \(r_s=1/2,r_y,r_d\), the paid quartic rows are
\[
 \lambda\Phi(s)-J T(s)+\mu r_s=L_4(s)/r_s,\qquad \mu=J\lambda .
\]
The trace row is the normalized trace of \(\bar A_2=\lambda\Phi-JT,\ \bar D_3=f\bar A_2+D\bar M\) from the companion. Clear \(\ell_D\). When \(\mu=J\lambda\) there are six pairwise affine-in-\(J\) minors of these actual rows numbered 0,1,2,3. Additionally they give the four alternating triples of coefficient/RHS rows treating \(J,\mu\) as separate variables. The exact base projection uses \(012\) and \(123\) from this latter set, which vanish regardless of their rank.

For a further necessary **pure quartic** row, let \(\Delta\) be the determinant of the three-row coefficient matrix of \((\lambda,J,\mu)\) above. Write \(\Delta_\lambda,\Delta_J,\Delta_\mu\) for its column substitutions by the displayed RHS. The identities \(\Delta \lambda=\Delta_\lambda,\ \Delta J=\Delta_J,\ \Delta\mu=\Delta_\mu\) hold even at singular rank. Therefore
\[
 P=\Delta\Delta_\mu-\Delta_\lambda\Delta_J=0 .
\]
The replay also includes the two independent front graph constraints obtained by replacing \(\lambda\) in each with \(\Delta_\lambda\) and clearing \(\Delta\); neither constraint divides by the determinant.

## Constant support and exact characteristic-zero replay

Set \(f=f_a=L_3(a)/L_4(a)\ne0\). Since \(d\) is the other doubled label, \(f_a=f_d=L_3(d)/L_4(d)\). The numerator after removal of genuine guard factors is a polynomial \(C(h,d)\) of degree three in \(d\), independent of \(u\). To build polynomial rows under this condition, divide \(L_3-f_aL_4\) by \(D=(t-a)(t-d)\) and take the quotient \(N\). The replay verifies the remainder's values \(0\) at \(a\) and \(L_4(d)(f_d-f_a)\) at \(d\); thus the remainder vanishes at every actual solution since \(a\ne d\). This use of a cubic does not assume the unused quadratic factor splits or that the quartic has simple roots.

For each row \(R(h,d,u)\) above, take the exact nominal resultant in \(d\) against \(C\). A common actual root in \(d\) forces that resultant zero even when a leading term drops at specialization. The replay removes only true guard factors independent of \(d\). It then computes two exact \(u\)-resultants using the \(d\)-projections of \((G,012)\) and \((G,123)\), removes only univariate true \(h\)-guards, and takes their gcd. The retained degrees and factor degrees are:

| True reflected phase | First \(h\) projection | Second \(h\) projection | Exact common degree | Irreducible degrees with multiplicity |
|---|---:|---:|---:|---|
| A2 | 2462 | 2687 | 232 | \(18,36,58,120\) |
| A3 | 1976 | 2201 | 124 | \(18,18,22,66\) |
| star | 1428 | 1653 | 178 | \(6^9,9^2,10^4,66\) |

At each irreducible factor the replay checks an explicitly recorded simple \(h\)-residue in some \(\mathbb F_p\). At least one primitive \(u\)-polynomial keeps its full nominal degree, and a joint gcd of the specialized projected rows is a unit. The extra pure quartic row and independent true affine/trace minors are included. A hypothetical solution would be algebraic in \(h\), and then in \(u\): a full-degree reduced row gives a nonzero row over the \(h\)-field. Embed via the chosen simple place into a \(p\)-adic algebraic closure, extend the embedding to the \(u\)-field, and normalize a retained row to monic over the valuation ring. Then \(u\) is integral and its reduction lies in the algebraic closure of the residue field. The unit gcd excludes all such roots, not just prime-field ones. The proof never inverts any true solution guard at these residue places.

## Reproduce the certificate

Use Python 3, SymPy 1.14 and python-flint 0.8:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python check_other_arithmetic_const.py

The code accepts A2, A3, or S as an individual phase argument. An optional `RK_MP_LIB` points to the exact one-dimensional multipoint backend in the [guarded CRT packet](../sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final/README.md). The C backend is faster but does not alter strict coefficient-bound uniqueness, residue gcd checking, or independent specialization comparisons. This is a source proof plus an exact arithmetic replay. The separately verified Lean scalar sources for affine minors and the singleton pivot do not formalize these large resultants or the physical chart ingress.
