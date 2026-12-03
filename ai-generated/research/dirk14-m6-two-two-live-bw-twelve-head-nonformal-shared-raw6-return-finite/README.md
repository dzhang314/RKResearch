# Original real DIRK14 M6 (2,2): finite forward six-row theta returns

**Exact scope.** Original real ordinary width-19 order-14 lower triangular RK, full \(E_{11}\), actual M6 double gain, \(k=z=2\), live numerical \(q,bw\), twelve heads with the unique proper formal clean \(a\) unheaded, and true escaping fourth. Work only in the remaining **proper nonformal unheaded** shared \(\theta\) chart of the [actual first-three-head proof](../dirk14-m6-two-two-live-bw-twelve-head-nonformal-shared-first-three-heads/README.md), under the additional physical placement that literal raw6 is the first return to \(\theta\). For each of the six fixed proper choices of \(a\), at most **38** pairs \((x,\tau)\) can satisfy the actual two front pole relations, with at most one \(\tau\) for each \(x\). This is a finite necessary front locus, not an existence result for those candidates or an exclusion of the raw6 branch. There is no sixth inverse premise.

## 1. The genuinely guarded two polynomials

The first three literal heads have original clocks \(\tau,\tau x,\tau y\), with \(\tau\ne0\) and
\[
 q=X^2-4X+1,\quad
 y=-\frac{x(x+1)}{q(x)},\quad
 s=\theta/\tau=-\frac{x(x+1)(3x^2-7x+3)}
                  {2(x-1)^2q(x)} .
\]
These are actual front equations through the true raw6 return, not a parametrization of a synthetic ordered bank. The first-three-head proof physically excludes \(x=0,1,-1,2,1/2\), \(q(x)=0\), and the golden \(x^2-3x+1=0\) in this return. Also \(s\ne1\) because \(\theta\ne\tau\). Set
\[
 H(X)=5X^3-6X^2+4X-1,\quad C(X)=X^3-4X^2+6X-5,\quad
 G(X)=X^2-3X+1,\quad d_*(X)=5X^2-14X+5.
\]
The exact \(s-1=-(x-2)H(x)/(2(x-1)^2q(x))\) shows \(H(x)\ne0\). All these are physical exclusions; no ordering by numerical size of clocks is imposed.

Write \(f(t)=D(t)/(t-a)=\sum_{i=0}^5 f_i t^i\) with the actual fixed simple \(D=L_7'/56\). The two true forward head ratios and \(g=g'(X-\theta)\) from the grade-nine exit translate, after substitution, to
\[
 \frac{f(\tau x)}{f(\tau)}
      =-\frac{x^4 C(x)}{H(x)},\qquad
 \frac{f(\tau y)}{f(\tau)}
      =\frac{x^4(x+1)^3 G(x)d_*(x)}{q(x)^4 H(x)}.
\]
Here the actual head has \(f(\tau)\ne0\). Thus the following are actual polynomial equations in the original \((x,\tau)\):
\[
\begin{aligned}
 F_1(X,t)&=\sum_{i=0}^5 f_i\,t^i
      \frac{H X^i+X^4 C}{X-1}=0,\\
 F_2(X,t)&=\sum_{i=0}^5 f_i\,t^i
      \frac{H[-X(X+1)]^i q^{5-i}
                       -q X^4(X+1)^3G d_*}{(X-1)(2X-1)}=0 .
\end{aligned}
\]
The coefficientwise divisions here are exact integer polynomial divisions, independently replayed, and the divided factors are already physically forbidden. Their degree bounds in \(X\) are 7 and 11, and both are of declared degree five in \(t\). The declared \(5,5\) Sylvester resultant has degree at most 90 in \(X\). We do not assume these \(t\) degrees stay full at an actual \(x\): a common finite \(t\) is already sufficient to kill the determinant of that declared map.

## 2. Exact factorization in the original degree-six field

The fixed polynomial \(D=429a^6-1287a^5+1485a^4-825a^3+225a^2-27a+1\) is irreducible over \(\mathbb Q\) by the degree-six Frobenius check at 31 (the leading coefficient remains a unit). For each real fixed root \(a\), use its original degree-six field; the \(f_i=\sum_{k=i+1}^6 D_k a^{k-1-i}\) are exact synthetic division coefficients in that field. In \(\mathbb Q[a]/D(a)[X]\) the original resultant, with row ordering \(\operatorname{Res}_t(F_1,F_2)\), factors exactly as
\[
    X^{21}(X+1)^3(X-2)^5(X-1)^7 H(X)^5\,S_a(X).
 \tag{1}
\]
The complete degree is 89, the displayed fixed factor has degree 51, and the residual \(S_a\) has degree 38. Both exact replays reconstruct the coefficient vector of \(S_a\) in the basis \(1,a,\ldots,a^5\) and agree on its immutable SHA. This proves exact divisibility and the full residual degree, not just an observed common factor in finite fields.

Every displayed factor removed in (1) is excluded by the actual physical guards of §1: \(X=0,-1,2,1\) are forbidden early clock placements and \(H=0\) would make \(s=1\). No genuine finite root at a degree drop is removed solely because a specialization loses a leading coefficient. Therefore every actual regular raw6 return has \(S_a(x)=0\).

## 3. Square-free residual and the actual number of front candidates

Both complete split places 1237 and 1361 are verified: the original \(D\) has six distinct reduced roots, with every residual coefficient denominator a unit, and at every one of the six fixed embeddings the residual reduction has **full degree 38 and gcd one with its derivative**. Thus for each characteristic-zero \(a\), \(S_a\) is nonzero of degree 38 and square-free. Indeed in a splitting field of the fixed \(D\), a place over either prime reduces its six integral proper roots to the six distinct checked roots. In each embedding the nonzero mod-prime discriminant (or resultant with the derivative) of the retained degree-38 polynomial implies nonvanishing in characteristic zero. No *unknown* real \(x\) or \(\tau\) needs to be integral at a place, and no finite-field solution is treated as a feasible real stage pair.

At a physically guarded root \(x\), the full determinant in (1) therefore has a **simple** zero. If two distinct finite \(\tau\) were common roots of the two original \(t\)-polynomials at this same \(x\), the declared Sylvester map
\[
       (U,V)\longmapsto U F_1+V F_2,\qquad
                    \deg U,\deg V\le4,
\]
would have rank at most eight: its output in the ten-dimensional degree-nine coefficient space is killed by the two independent evaluation functionals at the two \(\tau\)'s. This statement does not require the specialized input degrees to stay five. A polynomial matrix whose specialization at one point has rank at most eight has determinant vanishing to order at least two there: apply constant invertible row operations to make two entire rows zero at the point, then factor their two linear zero factors. Contradiction. Hence there can be at most one finite \(\tau\) for each guarded \(x\), and at most 38 pairs per \(a\) (228 over all six fixed proper roots). Some residual roots may still violate other physical guards; the statement is an upper count, not a list of verified feasible triples.

## 4. Independent exact replays

The standard route computes the integer multivariate resultant by FLINT and then reduces its \(a\) coefficients over the exact \(D(a)\). The independent direct route uses standard-library Fractions, computes that same declared resultant at the 91 rational \(X\)-values \(0,\ldots,90\) by Euclidean \(t\)-recurrence over the original degree-six field (preserving declared-degree signs when a specialized degree drops), and exactly interpolates the degree-at-most-90 result. Both divide (1) in characteristic zero and check identical residual coefficients. They separately verify the finite-place irreducibility and square-freeness transport data. Neither replay tests feasibility of a whole tableau.

~~~sh
bash replay.sh              # python-flint available for this mode
bash replay.sh direct       # stdlib Fractions, independent reconstruction
sha256sum -c SHA256SUMS
~~~
