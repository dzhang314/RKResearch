# Two exact forward norms at an explicit proper clean

**Scope and result.** Use the exact real width-twenty DIRK14 hidden-cubic, \(f_5=3,\ \dim U=0\), zero-\(\xi\)-pool active double with a weighted literal origin and two proper exterior cleans of the [three-clean theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-gated-chronologies/README.md). The actual rank tuple is \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\). Suppose the proper cleans occur physically as \(a,t\), and \(a\) precedes the earlier pole raw \(i\). We consider the remaining \(\Lambda\ne0\) case, in particular the last-proper straddle \(a<i<t<j\). We construct two explicit unexpanded, degree-120 rational polynomials whose common zero is necessary at the numerical value \(a\). Their leading coefficients and denominators justify a bounded ground-field coprimality test. No coprimality or exclusion is claimed; this packet is source-only, with no arithmetic run. It does not cover first-proper straddle, all-proper exterior allocations, triples, or unrestricted width twenty.

## 1. Two true forward reads

The [early-proper prefix theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-early-proper-prefix-floor/README.md) proves \(A_{aa}=0\), using a grade-seven commutator in the **original** tableau. Here and below a row subscript \(a\) denotes the actual first proper clean. In the current \(\Lambda\ne0\) chart, the scalar profile \(P\) is proportional to a monic quartic and satisfies
\[
              (x-a)(x-\rho)(x-t)P(x)\ \propto\ H(x)-\Lambda L_7(x),
              \qquad H=(L_6+L_7)/x .
\]
All three nominal proper labels \(a,\rho,t\) are distinct and nonzero; \(L_7(a)\ne0\) by the non-Gauss gate, and \(H(a)=\Lambda L_7(a)\ne0\). Rescale the genuine \(v\) and profile \(P\) by the same nonzero constant and make \(P\) monic. Let \(e_s\) be the true, nonfirst exterior pure axis in \(F_3\). For \(j=1,2\), use the actual input
\[
             f_j=C^j(P(c)-v)-[C^j(P(c)-v)]_s e_s .
\]
It has grade at most \(4+j\) and scalar model \(x^j P\). On the strict physical prefix of \(a\) it is zero: factor \(C^j\) kills the literal origin, \(P=v\) on every off-pole \(R\) raw including any actual extra origin or numerical collision at \(a\), and the true pure subtraction clears \(s\). The pole and the other clean are later. At \(a\) the *input* need not vanish, but the diagonal does. Thus \((Af_j)_a=0\) for both masks. Their primitive errors lie respectively in \(F_6,F_7\) and vanish at the actual clean. Consequently the original tableau pays **both**
\[
                            J[xP](a)=J[x^2P](a)=0 .
\]
These are two exact moment reads, not the old single difference \(J[x(x-a)P](a)=0\).

## 2. The symmetric products

Write \(Z\) for a formal receiver parameter and \(X\) for the polynomial variable. The integer shifted Legendre polynomials are
\[
             L_n(X)=\sum_{k=0}^n(-1)^{n-k}\binom nk\binom{n+k}{k}X^k .
\]
Put \(\ell=3432\), the common leading coefficient of \(L_7\) and \(H\). The latter is
\[
          H=3432X^6-11088X^5+13860X^4-8400X^3+2520X^2-336X+14 .
\]
Define
\[
        Q(Z,X)=\frac{L_7(Z)H(X)-H(Z)L_7(X)}{X-Z},\qquad
        q(Z,X)=\frac{Q(Z,X)}{-\ell H(Z)} .
\]
The numerator of \(Q\) is zero at \(X=Z\), so \(Q\in\mathbb Z[Z,X]\) by monic polynomial division. Its \(X\) leader is \(-\ell H(Z)\), and \(q\) is monic in \(X\) of degree six over \(\mathbb Q(Z)\). At the actual \(Z=a\), \(Q(a,X)\) is a nonzero multiple of \((H-\Lambda L_7)/(X-a)\), so \(\rho,t\) are two distinct roots and their omitted-pair complementary monic quartic is precisely \(P\). The paid root simplicity of \(H-\Lambda L_7\) guarantees distinctness at the role specialization. The construction of the products below is polynomial in all six *indexed* roots and so does not require squarefree specialization in an evaluation field.

For each unordered pair of root indices \(u,v\) of \(q\), form the complementary monic quartic \(\pi_{u,v}(X)=\sum_{k=0}^4 g_k X^k\), using the polynomial quotient of \(q\) by \(X^2-(u+v)X+uv\). With \(S=u+v,\ T=uv\), one can obtain its coefficients without division:
\[
      g_4=1,\quad g_5=0,\qquad
      g_k=q_{k+2}+Sg_{k+1}-Tg_{k+2}\quad(k=3,2,1,0),
      \qquad q_m=[X^m]q .
\]
This is exactly synthetic division by a monic quadratic on all pairs of root indices. For \(j=1,2\) set
\[
             I_j(Z;u,v)=\sum_{k=0}^4\frac{g_k Z^k}{j+k+1},
             \qquad N_j(Z)=H(Z)^{10}\prod_{u<v} I_j(Z;u,v).
\]
Here \(u<v\) denotes unordered **index** pairs, not a numerical ordering on any field. There are \(\binom62=15\) factors. The genuine moment on \([0,a]\) is \(a^{j+1} I_j(a;\rho,t)\), so both \(N_1(a)\) and \(N_2(a)\) vanish. This uses \(a\ne0\) only at the actual clean, and holds even if \(P(0)=0\).

## 3. Exact structural cancellation and leaders

Let \(\mathcal R=\mathbb Z[1/(7!\ell)]\). The product of the \(I_j\)'s is symmetric in the six root variables. The fundamental theorem of symmetric polynomials, over \(\mathcal R[Z,H^{-1}]\), puts that product in \(\mathcal R[Z,H^{-1}]\). Thus only the roots of \(H\) can be finite poles. The following argument bounds the denominator before any reduction.

The polynomial \(H\) is orthogonal to \(\mathcal P_5\) for \(x\,dx\) on \([0,1]\), hence all its six roots are simple in \((0,1)\) by the sign-change argument of the prefix theorem. At every root \(\alpha\) of \(H\), \(L_7(\alpha)\ne0\): a common zero would also be common to \(L_6,L_7\), and the shifted Legendre three-term recurrence would propagate to \(L_0=1\). At \(Z=\alpha\),
\[
                       Q(\alpha,X)=L_7(\alpha)H(X)/(X-\alpha)
\]
has degree five and five simple finite roots. Formally over an algebraic closure of the coefficients, with local variable \(Z-\alpha\), each lifts to a finite root by its nonzero derivative. The reciprocal polynomial \(Y^6Q(Z,1/Y)\) has a simple root \(0\) when \(Z=\alpha\): the constant is \(-\ell H(Z)\) of exact order one, and the linear coefficient specializes to the nonzero degree-five leader. Its unique lifted root has exact order one. Therefore the sixth complementary \(q\) root has a simple pole. The **five** pairs containing this root have a finite complementary quartic. For the **ten** pairs omitting two finite roots, the complementary quartic is the product of one simple-pole factor and three finite factors, hence each \(I_j\) has pole order at most one. Total pole order is at most ten. This accounts for all pairs and does not divide by any moving root.

It follows that \(N_j\in\mathbb Q[Z]\). In fact \(N_j\in\mathcal R[Z]\): start with \(H^m\prod I_j\in\mathcal R[Z]\) for some \(m\ge10\), then divide by the monic polynomial \((H/\ell)^{m-10}\) and a unit scalar. The characteristic-zero pole argument says the polynomial-division remainder is zero; monic division is already in \(\mathcal R[Z]\). This avoids any primitive-part or content guess.

At \(Z=\infty\), the \(Z\)-degree of \(Q\) is at most six and its top coefficient in \(Z\) is \(-\ell H(X)\), by comparing the degree-seven coefficient in \((X-Z)Q\). Thus the monic \(q(Z,X)\) tends coefficientwise to \(H(X)/\ell\). Every \(q\)-root is integral in the formal variable \(1/Z\): a pole would be impossible in a monic equation with integral coefficients. In each complement \(g_4=1\) and all lower coefficients are bounded there, so \(I_j=Z^4/(j+5)+O(Z^3)\). Therefore
\[
          \deg N_1=\deg N_2=10\cdot6+15\cdot4=120,\qquad
          [Z^{120}]N_j=\frac{\ell^{10}}{(j+5)^{15}} .
\]
In particular any prime not dividing \(7!\ell\) preserves both degrees exactly. At \(Z=0\), the unnormalized \(Q(0,0)=-H'(0)-14L_7'(0)=-448\): all complementary roots and products \(I_j(0)\) are nonzero over \(\mathbb Q\) and at the proposed prime \(131\). No extra formal power of \(Z\) is used or removed.

## 4. One bounded, ground-field-only first check

Use just \(\mathbb F_{131}\) in this proposed phase. Its unit denominators include \(\ell\) and every \(j+k+1\). For each of the first 125 residues with \(H(Z)\ne0\), use the \(6\times6\) multiplication-by-\(X\) matrix \(M\) of \(\mathbb F_{131}[X]/q(Z,X)\). On its 15-dimensional exterior square form \(S\) by \(f\wedge g\mapsto (Mf)\wedge g+f\wedge(Mg)\), and \(T\) by \(f\wedge g\mapsto (Mf)\wedge(Mg)\). They commute. Simultaneously upper triangularize them by first upper triangularizing \(M\) over an algebraic closure: the induced diagonal entries are \(u+v,uv\) on all pairs of six eigenvalue indices, even when some eigenvalues repeat. Thus evaluating the recurrence of §2 as commuting matrices and multiplying \(\det I_j\) by \(H(Z)^{10}\) gives precisely \(N_j(Z)\) there. Neither role erasure nor field extensions are needed, even for inseparable or multiple roots. Fields over a residue where \(H=0\) are **not** populated by this expression; their polynomial values are reconstructed, not assumed zero or removed.

There are at least \(131-6=125\) admissible residues. Use 121 for unique exact interpolation and the last four for independent direct evaluation checks. The work is at most 125 paired determinant evaluations of size 15, two degree-120 interpolations, and one degree-120 gcd, over the ground field. Cross-check the exact leaders against §3. A replay should record the entire monic gcd and its degree rather than discard any factor; no second prime or larger scan is part of the proposed first check.

If the full-degree reductions have gcd one, the characteristic-zero resultant is a unit at this prime, so there is no real or complex common zero. Equivalently normalize both leaders to one in \(\mathcal R\), and use preservation of degree for monic common factors. Clearing rational denominators or taking a primitive part cannot introduce a lost factor here if the clearing is a unit at 131: both leading coefficients are already \(131\)-units. If a nontrivial gcd survives, it is a residual **necessary** condition, not an exclusion. In particular do not delete its factors merely because they divide the reductions of the paid guards \(Z,H,L_7\): an actual algebraic/real admissible parameter can reduce to a guard zero. A future guard-only conclusion requires exact characteristic-zero division by known guard factors (with unit leaders for modular comparison) and a coprimality check on the remaining full-degree factors, or an independent genuine valuation exclusion. Algebraicity and integrality of an actual \(a\) at a good prime follow from the exact unit-led \(N_j\); integrality alone does not give a unit value of a guard or an individual role root.

This phase proposes exact ground arithmetic only. No matrix evaluation, interpolation, gcd, stage exclusion, or automatic interpretation of bad fibers is recorded in this packet.
