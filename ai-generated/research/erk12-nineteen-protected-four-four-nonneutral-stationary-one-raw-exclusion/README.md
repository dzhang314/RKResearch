# Both later-root raw stages must precede the earlier fixed failure

**Theorem.** In the [pair normal form](../erk12-nineteen-protected-four-four-nonneutral-stationary-pair-normal-form/README.md) for the real stationary nonneutral protected four/four ERK12 chart at width nineteen, **both** unscored nondirty stages at the later fixed root \(a\) occur before the earlier honest fixed failure \(j_0\) at \(e\). The separate spare raw and dirty stage 2 are also before \(j_0\). Thus every physical index strictly between \(j_0\) and 18 is canonical except for the later fixed failure itself. This is an existence-preserving reduction for the entire stationary chart, not an unrestricted width-nineteen exclusion.

The [four-raw bank](../erk12-nineteen-protected-four-four-nonneutral-stationary-four-raw-bank/README.md) already forces at least one \(a\)-raw before \(j_0\). We exclude the remaining exactly-one alternative, in all twenty fixed root orders. Let \(r\) be that raw and \(k=4\) the spare raw. The [first-seven reconstruction](../erk12-nineteen-protected-four-four-nonneutral-stationary-one-raw-seven-prefixes/README.md) gives 372 candidate prefixes with distinct sixth/seventh clocks, \(t=c_3\ne0\), \(\sigma=c_k=2t\), and initial canonical positions as used below. We exclude them using two separate grade-six stage columns. There is no enumeration of arbitrary floating-point tableaus.

## 1. Two advance identities on at least five canonical clocks by physical 9

Normalize the scalar cubic to monic \(p\); write \(P=\operatorname{lc}(P)p\). Rescaling the genuine amplitude \(\mathbf w\) by this same nonzero constant in the following column formulas is immaterial to its pure spaces. Denote the resulting amplitude by \(\widetilde{\mathbf w}\); it equals \(p(c_i)\) on canonical sites. Put
\[
 I_m=\int_0^e x^m p(x)\,dx,\qquad s=I_2/I_1,\qquad
 M(X)=p(X)X(X-s),\qquad D(X)=X^2(X-2t)^2 .
\]
The fixed-field replay in the four-raw bank proves \(I_1\ne0\). The true grade-five column
\[
       \mathbf v=(p(C)\mathbf1-\widetilde{\mathbf w})\odot\mathbf c
                        \odot(\mathbf c-s\mathbf1)-\beta\mathbf u_*-\alpha\mathbf d
\]
can be chosen to vanish on **every** physical site strictly before \(j_0\), while retaining scalar model \(M\). Indeed the first term already vanishes on every canonical and the origin, where \(\mathbf u_*\) also vanishes. The genuine honest row at \(j_0\) integrates that term to \(I_2-sI_1=0\), with zero tap at the dirty site and only \(r,k\) left as possible donors. Its two actual taps there are nonzero. The row also kills \(A\mathbf u_*\) at \(j_0\), so the same two nonzero coefficients annihilate the pair of \(\mathbf u_*\)-values, both nonzero. Consequently the two two-vectors are proportional, and the one \(\beta\) clears both. Finally \(\alpha\) clears stage 2, since the only retained dirty read is 2; a possible equal copy at 18 is later and irrelevant. Thus \(A\mathbf v=0\) through \(j_0\). This argument uses all the rows of the real original prefix, including the unscored, nonzero-amplitude \(a\)-raw.

Separately, the [genuine grade-four harmonic column](../erk12-nineteen-protected-four-head-harmonic-honest-cut/README.md) \(\mathbf Z\) of scalar model \(D\) vanishes on physical 1–7, since 6 and 7 have distinct normalized clocks in these candidate branches. Strictness gives \(A\mathbf Z=0\) through 8, \(A^2\mathbf Z=0\) through 9. The three scalar polynomial integrals of interest are
\[
   F_0(X)=JD(X),\qquad F_1(X)=JM(X),\qquad F_2(X)=J^2D(X),
                  \qquad Jf(X)=\int_0^X f(v)\,dv .
\]
On canonical sites, \(U=0\) and \(\widetilde w=p(c)\). The true decomposition of \(F_6\) therefore supplies cubic-or-lower polynomials \(q_1,q_2\) such that **every canonical site through 9** is a zero of both \(F_1+p q_1\) and \(F_2+p q_2\): these are the two actual columns \(A\mathbf v,A^2\mathbf Z\). The earlier positive fixed failure is at least 10 by the [actual earlier-failure cutoff](../erk12-nineteen-protected-four-four-nonneutral-stationary-virtual-earlier-prefix/README.md#lower-timing-including-a-non-individual-detector). Up to 9 the possible noncanonical sites are only \(1,2,k,r\), hence there are at least **five distinct** canonical abscissae. With three canonical sites in the first seven, 8 and 9 must both be canonical; with four known in the first seven, select any one more by 9. In the former case the grade-five column \(A\mathbf Z\) gives the additional condition that \(F_0+p q_0\), with \(\deg q_0\le2\), vanishes on those first three and on the canonical eighth site.

As a simpler consequence internal to the one-raw assumptions, \(j_0\le11\): \(F_1+p q_1\) of degree at most six vanishes at all earlier canonical sites and is not identically zero. If \(p\mid JM\), its three positive roots would all be double roots of \(JM\) because \(M\) already vanishes there; the origin is a separate double root, impossible in degree six. Seven earlier canonical sites (as at \(j_0=12\)) are therefore impossible. The remainder below also rules out 10 and 11.

## 2. Interpolate at the three fixed roots, not at unknown stages

Let \(\mu_1,\mu_2,\mu_3\) be the three distinct roots of \(p\), none canonical, and \(D_5\) the monic polynomial with the five selected canonical roots. Both \(F_l+p q_l,\ l=1,2\), are multiples of \(D_5\) by polynomials of degree at most one, since their degrees are at most six. Evaluation at \(\mu_i\) implies that each triple \(F_l(\mu_i)/D_5(\mu_i)\) is affine in \(\mu_i\). The coefficient of \(X^2\) in its three-point quadratic interpolant is zero. Equivalently
\[
       \sum_i \frac{F_l(\mu_i)}{p'(\mu_i)D_5(\mu_i)}=0
                        \quad(l=1,2).
\]
Let \(\gamma_i=F_1(\mu_j)F_2(\mu_k)-F_1(\mu_k)F_2(\mu_j)\) for cyclic \((i,j,k)\). If these two rows are independent, their common null line is spanned by \((\gamma_i)\); a physical configuration forces *all* \(\gamma_i\ne0\), and \(p'(\mu_i)\gamma_i D_5(\mu_i)\) is independent of \(i\). The gates below are polynomial without division by the \(\gamma_i\), and vanish identically if the rows are dependent; thus no dependent or zero-minor exception is incorrectly eliminated.

Let \(D_m\) be the monic polynomial of the \(m=3\) or 4 known early canonical clocks, and set \(V_i=p'(\mu_i)\gamma_i D_m(\mu_i)\). The \(D_m(\mu_i)\) can be evaluated **up to a common nonzero factor**, since the gates are homogeneous.

* **Four known.** Write \(D_5=D_4(X)(X-z)\). The three \(V_i(\mu_i-z)\) must agree. Therefore
\[
   (V_1-V_2)(V_2\mu_2-V_3\mu_3)
    -(V_2-V_3)(V_1\mu_1-V_2\mu_2)=0 .                     \tag{1}
\]
No denominator associated to a difference of \(V_i\)'s occurs.
* **Three known.** Write \(D_5=D_3 H\), where the two roots of the monic quadratic \(H\) are the physical eighth and ninth canonical clocks. For \(L_i\) the Lagrange cardinal quadratic at \(\mu_i\), the common-value identities show \(H\) is proportional to
\[
 H_*(X)=\sum_{i=1}^3 V_j V_k L_i(X).
\]
The additional \(F_0\) condition at 8 is independent: the degree-at-most-two quotient \((F_0+p q_0)/D_3\) is proportional, up to the nonzero product of the three \(D_3(\mu_i)\), to
\[
 H_0(X)=\sum_{i=1}^3 F_0(\mu_i)D_3(\mu_j)D_3(\mu_k)L_i(X).
\]
These two quadratics share the physical eighth clock, hence their fixed-size quadratic Sylvester determinant vanishes. This remains a necessary equality when the leading coefficient of \(H_0\) vanishes. If the two initial rows were dependent then \(H_*=0\) and the resultant is again zero. None of these possible degeneracies is removed by a denominator guard.

## 3. All three prefix forms fail the field tests

Use the authentic polynomials and reconstruction of the [372-prefix theorem](../erk12-nineteen-protected-four-four-nonneutral-stationary-one-raw-seven-prefixes/README.md). The same three fixed \(\mu_i\)'s are used throughout, not a free choice after a gate fails.

| Prefix form | Exact \(D_m(X)\) up to a common factor | Test |
| --- | --- | --- |
| Four early canonical clocks, \(t\) a root of the derivative cubic | \((X-t)(X-2t)(h_0t^2+h_1tX+h_2X^2)\), since 6 and 7 give both roots of \(h_0+h_1S+h_2S^2\). | Reduce (1) modulo the cubic and take the gcd. |
| Three early canonical clocks with one of 6,7 at \(a\), \(t\) on the squarefree octic | \((X-t)(X-2t)(d X-tn)\), since the other normalized clock is \(n/d\), with \(d\) already proved nonzero. | Reduce the quadratic resultant modulo the octic and take the gcd. |
| Physical 3 at \(a\), \(t=a\) | \((X-2a)a^2 L(X/a)\), where \(L\) is the actual remaining quadratic of the preceding third-root reconstruction. | Evaluate the resultant in the degree-eight fixed field (equivalently reduce modulo \(t-a\)). |

All **60 gcds have degree zero** in characteristic zero, for twenty ordered choices times the three rows. The operations are exact in the degree-eight common Lobatto splitting field and its univariate polynomial quotients; there is no reduction modulo an integer prime or inference from floating-point signs. The paired ordering of 6,7 does not matter in these gates because \(D_m\) uses their canonical clocks as a set and the actual causal zero through 7 has already been proved in either order. This removes all 372 necessary prefixes. It follows that only the **two-\(a\)-raw-before-\(j_0\)** chronology can remain in this representative. Its four unscored sites all precede \(j_0\); they are not assumed to have the same order within that prefix, and this theorem does not rule it out.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
