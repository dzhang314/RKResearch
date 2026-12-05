# A degree-18 obstruction in the normalized inlet shape, with no scale variable

**Theorem.** In the remaining [real nineteen-stage aligned two/three ERK12 chart](../erk12-late-surplus-two-three-zero-tap-exclusion/README.md), write \(t=c_3,\ z=c_6/t,\ r=c_8/t,\ x=c_{10}/t\). There is an explicit homogeneous polynomial \(\Phi\) of degree 18 in five variables, irreducible over \(\mathbb Q\), with 213 terms. Applied to five polynomial expressions in \(z,r,x\) alone, it must vanish. **No original or substitute scale is an input.** Together with the original tenth quadratic and irreducible inlet component this gives a nonzero, constructively specified univariate integer polynomial of degree at most **95,760** vanishing at \(z\). In particular this is an explicit degree bound and finite normalized search problem, not a list of its roots, a fully tested set of tableaux, or the exclusion of this remaining chart.

## 1. Which scalar shape is constrained?

The [stage-11 nonzero tap](../erk12-late-surplus-two-three-zero-tap-exclusion/README.md) and [original commutator argument](../erk12-late-surplus-two-three-inlet-grid-dispatch/README.md) establish that the true grade-six primitive \((A/t)\mathbf g_x\) of the charge adjusted at the tenth stage vanishes through physical stage 12. In the [regular normalized notation](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md) its physical scalar model is \(S(X/t)\), where, with \(J\) integration from zero,
\[
  S(Y)\coloneqq J\big(P_*+5\tau B_r-\lambda E\big)(Y)
                =\sum_{i=2}^6 s_iY^i,\qquad
  \lambda\coloneqq \frac{D(x)P_*(x)+\tau B_*(x)}{D(x)E(x)}.         \tag{1}
\]
Here \(K(Y)=Y(Y-2)(Y-z),\ E_r=(Y-1)K,\ E=(Y-r)E_r,\ B_r=JE_r,\ P_*=-KK'-5C_*E_r\); use \(M_r=-B_*(r)/D(r)\) in \(C_*,\tau\). All depend only on \(z,r,x\). The evaluation formula for \(\lambda=\delta_x-5\tau\) is proved in the [genuine charge-rank argument](../erk12-late-surplus-two-three-eleventh-grade-five-rank/README.md). Its denominators are nonzero at the physical tenth stage; no second root is assumed. Since \(S'(2)=-4\tau/3\ne0\), \(S\) is not zero. Its double zero at the origin prevents it from belonging to the line of the simple-origin alias \(F\), so its true second reflected moment is nonzero by the [primary moment theorem](../erk12-late-surplus-two-three-primary-clock-recovery/README.md).

## 2. An incidence calculation that also covers exceptional coefficient shapes

Let \(a=(a_2,\ldots,a_6)\) be independent coefficient variables; put \(w_2=1,w_3=3,w_4=8,w_5=20\). Define four quartics in \(T\) by
\[
 h_j(T)\coloneqq \sum_{i=2}^6
        \frac{i!\,j!}{(i+j+1)!\,w_j}\,a_i T^{\,i-2}
                      \quad (j=2,3,4,5).                            \tag{2}
\]
For the true coefficients and \(T=1/t\), these are the four scaled physical moments divided by \(T^2\). Thus \(h_{2+j}(T)=\mu d^j\ (0\le j\le3)\) with \(\mu\ne0\) and \(d=1-c_{17}\). In particular let \(g_0=h_2h_4-h_3^2,\ g_1=h_2h_5-h_3h_4\): both must vanish.

The exact resultant in the independent coefficient ring factors, up to a nonzero rational scalar, as
\[
 \operatorname{Res}_T(g_0,g_1)
 = \operatorname{Res}_T(h_2,h_3)\,a_2^3a_6^3
                               \,\Phi(a_2,a_3,a_4,a_5,a_6).          \tag{3}
\]
The replay constructs both sides from (2) and verifies division, endpoints and irreducibility. The primitive \(\Phi\) has multidegree \((9,12,12,12,9)\), total homogeneous degree 18 and 213 nonzero integer coefficients of at most 97 bits. Formula (3) defines it up to sign without a long coefficient table.

Simply cancelling the other factors **at a proposed shape would be invalid**: either endpoint coefficient could vanish, or \(h_2,h_3\) could share an entirely different, extraneous scale. To prove \(\Phi=0\) anyway, work over the algebraic closure in characteristic zero. The matrix of the four rows in (2) at \(T=1\) has first four-column determinant \(1/70976541081600000\ne0\). At any \(T\ne0\) diagonal rescaling preserves rank. The incidence defined by the four equations \(h_{2+j}(T)=\mu d^j\), \(T\mu\ne0\), is irreducible: given \(T,\mu,d,a_6\), solve uniquely for the first four coefficients by the same invertible minor. The quotient \(a_2a_6\operatorname{Res}(h_2,h_3)\) is nonzero somewhere on this incidence: take \(T=\mu=d=a_6=1\) and the solved first coefficients \(9757441/33,-25225204/11,55440015/11,-3298682\). There \(h_2,h_3\) are coprime. Hence \(\Phi\) vanishes on a dense open subset of the incidence by (3) and thus throughout it. This proves the necessary condition without losing lower-degree or endpoint cases. It does not make every zero of \(\Phi\) a surviving scale.

## 3. The cut is nontrivial on the actual normalized inlet curve

Write \(\lambda=G(x)/H(x)\) in the reduced normalization of (1). The coefficient list
\[
                        a_i\coloneqq60 H(x)s_i \quad(2\le i\le6)      \tag{4}
\]
consists of five integer polynomials of degrees at most \((9,5,2)\) in \(z,r,x\); the replay constructs them symbolically. Their common scaling is nonzero on the original guards. Homogeneity gives \(\Phi(a)=0\). Define
\[
 B(z,r)\coloneqq\operatorname{Res}_x(A_2(z,r,x),\Phi(a(z,r,x))),\qquad
 \mathcal P(z)\coloneqq\operatorname{Res}_r(M_{135}(z,r),B(z,r)).    \tag{5}
\]
Use the [original irreducible \(M_{135}\) component](../erk12-late-surplus-two-three-formal-root-exclusion/README.md) with bidegree \((135,85)\); \(A_2\) has degrees \((8,4,2)\). Padded common-root implications prove \(\mathcal P(z)=0\) for every actual inlet even if a specialized degree drops. The bidegrees of \(B\) are at most \((2\cdot162+36\cdot8,\ 2\cdot90+36\cdot4)=(612,324)\), hence \(\deg\mathcal P\le135\cdot324+85\cdot612=95{,}760\).

To see that this bound is not for the zero polynomial, use the simple point \(p=1009,(z,r)=(6,187)\) of \(M_{135}\). The quadratic \(A_2\) retains degree two and both its roots, **230 and 664**, are checked, not just the one admitted by the original raw-scale equations. All coefficient denominators are units. Their normalized physical-shape coefficients \(s_2,\ldots,s_6\) reduce respectively to
\[
              (671,299,712,33,465),\qquad (789,758,411,76,361).
\]
At each tuple \(g_0,g_1\) have full degree eight and gcd one over \(\mathbb F_{1009}\). Thus the original integer numerator \(\Phi(a)\) is nonzero at both roots. Because \(A_2\) kept its leading coefficient, the padded \(x\)-resultant is nonzero here even if its second input were to drop degree. Consequently \(M_{135}\) cannot divide \(B\) in \(\mathbb Q(z)[r]\): by primitivity such division would force \(B=0\) at this modular zero of \(M_{135}\). Irreducibility proves \(\mathcal P\ne0\).

The significance of the point is an exact **curve-component test**, not that the chosen three residues exhaust possible true clocks. For a surviving algebraic root of (5), one must still enforce the original unspecialized equations and nonzero guards; in particular the [unique tenth-clock theorem](../erk12-late-surplus-two-three-unique-normalized-grid/README.md) remains necessary.

Run `python3 check.py` with SymPy and python-flint. It constructs (3)–(4), checks the exceptional-locus witness, the term/degree bounds and the two independent roots at the inlet place. It does not claim to have expanded, factored or tested every root of the large polynomial in (5). This is a written proof with exact arithmetic, not a native Lean theorem.
