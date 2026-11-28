# An actual rear singleton pivot in the asymmetric eight-clock chart

**Result (2026-11-28).** Assume the [eight-clock rank chart](../sdirk-eight-all-dirty-eight-clock-rank/README.md) for an all-dirty ten-stage strict SDIRK tableau of rooted-tree order eight. One physical endpoint is a doubled label and the opposite endpoint is singleton, and each literal end triple sees exactly one doubled clock. For either choice of the visible rear doubled label and every actual phase, at least one of the two paid rear singleton quartic rows has **nonzero affine coefficient of \(J=B\lambda\)**. This conclusion does not use the trace, a fourth physical row, ordering, positive weights, a nonzero slope of \(F\), or a common observed doubled label. Its algebra applies in every field in which the paid coefficients and \(m\) are units and the rank-chart ingress is available, in particular characteristic zero.

## Scalar proof from the paid chart

Let the three literal front labels be the doubled endpoint \(a\) and two singletons \(x,z\), and let the two literal rear singleton labels be \(b,y\). The five labels \(a,x,z,b,y\) are distinct; repeated literal labels occur only at doubled clocks. In the standard centered variables, the actual quartic and singleton read equations are
\[
  L_4(t)=g(t)\bigl(A_2(t)+B g(t)\bigr),\qquad
  N(t)=M(t)g(t)\quad\text{on singleton labels}.
\]
Here \(g(t)\) means the residual of the relevant physical row, not a function declared on both copies of a doubled label. The degrees are \(4\) for \(L_4\), at most \(3\) for \(N\), \(2\) for \(A_2\), and \(1\) for \(M\). Write \(\Phi,T\) for the quadratic interpolants at the three distinct front labels of \(L_4/g\) and \(g\), respectively. All those residuals are nonzero. At the three front labels the quartic row then gives \(A_2=\Phi-B T\) by degree.

At a reflected rear reading with nonzero reflected residual \(r\), the actual residual is \(g=\lambda r\), with \(\lambda\ne0\). The affine row in \(J=B\lambda\) is
\[
   \lambda\Phi(t)-L_4(t)/r+J\bigl(\lambda r-T(t)\bigr)=0 .
\]
Suppose both singleton rows at \(b,y\) had zero \(J\) coefficient. Then \(g=T\) at each of these two physical rows. Consequently \(L_4-\Phi T\) vanishes at the five distinct labels \(a,x,z,b,y\). Its degree is at most four, so it vanishes identically. Likewise \(N-MT\) vanishes at the four distinct singleton labels \(x,z,b,y\). Its degree is at most three, so it also vanishes identically.

The rank identity \(D N=L_3-f L_4\), with \(D\) the doubled-clock quadratic and \(f=F/B\), makes \(N\) coprime to \(L_4\): any common divisor divides \(L_3\). The two consecutive centered paid forms are coprime because the exact integral identity
\[
 (105t^3-55m^2t)(5t^3-3m^2 t)
 +(4m^2-15t^2)(35t^4-30m^2t^2+3m^4)=12m^6
\]
is a Bézout relation for \(5L_3\) and \(35L_4\), with right side a unit. Therefore the common factor \(T\) must be a unit polynomial. But \(L_4=\Phi T\) would then have degree at most two, a contradiction.

## Further rank structure for different visible doubled labels

In the different-visible-label case all six end labels are distinct. Put \(Q=L_4-\Phi T\). Its three front zeros give an exact factorization
\[
 Q(t)=(t-a)(t-x)(t-z)\,\ell(t),\qquad \deg\ell\le1,
\]
unless it is identically zero. Thus if \(Q\ne0\), at most one of the three rear quartic rows can have zero \(J\) coefficient. If a single rear slope fails, the corresponding clock must be the additional root of that affine \(\ell\), rather than an arbitrary weighted support node.

If \(Q=0\), the exact singleton nodal polynomial factors:
\[
 L_4M^2-A_2MN-BN^2=(TM-N)(\Phi M+BN).
\]
Both factors have degree at most three. The left polynomial is the nonzero degree-six polynomial of the six distinct singleton labels from the rank chart. Thus both cubic factors have exactly three distinct singleton roots and have no root in common. The two front singleton labels are two of the three roots of \(TM-N\). This is a genuine split chart, not an assumption that \(L_4\) has rational roots.

The small native companion `../../lean/RKCert/Research/SDIRKEightAsymmetricSingletonPivot.lean` proves the integral Bézout identity, coprimality inheritance, and the no-five/four polynomial read-agreement theorem over every integral domain. The physical mapping to the polynomial hypotheses and the optional split-chart deduction above are stated here as source arguments. No unrestricted stage lower bound changes.

The [Init-only companion](../../lean/RKCert/Research/SDIRKEightAsymmetricSingletonPivotCore.lean) independently checks the cleared Bézout and singleton factorization identities on Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The polynomial degree and coprimality lemmas are checked with pinned Mathlib 4.36.0.
