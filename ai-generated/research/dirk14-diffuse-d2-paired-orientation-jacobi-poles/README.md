# A short old-orientation formula and exclusion of both Jacobi poles

This is a scoped projected-frame lemma for the real width-twenty construction search. In an actual paired \(P_6\), \(\mathsf H P_4\) pre-anchor frame, **neither** old anchor can be a root of the degree-six shifted Jacobi polynomial \(J_6\). This includes two simultaneous poles without assuming the usual paired rank or performing a cross-product solve. The ordinary DIRK14 stage bound is unchanged.

## Actual projection hypotheses

Use physical reflected variable \(X\), real distinct old labels \(1,a,b\), and
\[
 B_3=(X-1)(X-a)(X-b),\qquad F=B_3^2,\qquad
 \mu(q)=\int_0^1 X(1-X)q(X)\,dX .
\]
The last reverse anchor is \(a\). The ordinary signed scalar rule is exact through degree thirteen. Assume the actual pre-anchor marked subspace is \(\mathsf H P_4\) and what it means for a scalar \(p\in P_6\) to be paired there is exactly
\[
 p(0)=0,\qquad \int_0^1 p B_3 q=0\quad(q\in P_4).
\]
For example, this is earned on ten distinct numerical marked carriers when the first physical origin coordinate is zero and the weight there is live. The base vector times \(B_3\) is a common nonzero multiple of the ten-site leading-cardinal vector. The five tests \(B_3P_4\) are independent on that hyperplane, and \(P_4P_4\) has degree at most eight. The first-origin guard supplies \(p(0)=0\) even when a later origin coordinate is marked and the two rows differ. This covers the [distinct rank formulation](../dirk14-diffuse-d2-direct-signed-four-control-ledger/README.md) and the [live repeated-origin rank formulation](../dirk14-diffuse-d2-direct-signed-repeated-origin-oriented-eight/README.md) whenever their stated cardinal guards hold.

Assume the actual literal reverse lower-triangular action \(M\) satisfies the relevant projected reads: the scalar differences \(M(wp)-wJp\) for \(p\in P_6\) and the marked actions \(M(\mathsf H P_4)\) both annihilate \(F\). Here \(Jp(X)=\int_0^X p\) in the physical variable. For a paired input, the two actual inputs agree on the full pre-anchor prefix. Their actions therefore agree there, and the final anchor is killed by \(F(a)=0\). The projected reads imply
\[
 \int_0^1(Jp)F=0
 \quad\text{for every such pair}.
\]
The root degree budget is exact: \(\deg (Jp)F\le7+6=13\), and the omitted old scalar labels \(1,b\) are also roots of \(F\). This argument does not assume a generic one-dimensional paired line. The additional \(F',XF'\) projected reads, if present, are not needed for the polar veto.

## The unnormalized primitive test at a pole

Let \(J_6\) be monic orthogonal for \(\mu\), and \(u\in\{a,b\}\) with \(J_6(u)=0\). Its real roots are in \((0,1)\): otherwise the product of its distinct interior sign-changing root factors, of degree below six, would have strictly nonzero signed pairing with \(J_6\), contradicting orthogonality. Define
\[
 P(X)=J_6(X)/(X-u),\qquad p=XP,\qquad
 Q_F(X)=\frac{\int_1^X F(T)\,dT}{X-1}.
\]
Both quotients are polynomials. This \(p\) is an actual paired input by the stated characterization: \(p(0)=0\), and after factoring \(X(X-1)\) its tests against \(B_3P_4\) reduce to \(J_6\) against a polynomial of degree at most five. Integration by parts with the opposite-boundary primitive \(\int_1^X F\) gives
\[
 \int_0^1(Jp)F=\mu(PQ_F)=Q_F(u)\mu(P).
\]
The second equality subtracts \(Q_F(u)\); the remainder divided by \(X-u\) has degree at most five and is killed by \(J_6\). Also \(\mu(P^2)=P(u)\mu(P)>0\) because the analogous remainder now has degree at most four. Thus \(\mu(P)\ne0\). Finally \(Q_F(u)>0\) is the average of the nonzero real square \(F\) on \([u,1]\), a positive-length interval. This contradicts the necessary primitive condition. It applies equally if both anchors are polar and does not divide by a stage weight or a vanishing Jacobi evaluation.

## A short formula for the genuine nonpolar orientation

Let \(J_i\) be monic Jacobi for \(\mu\), \(C=(C_5,C_6,C_7)\) the cross product of the two evaluation rows \((J_5,J_6,J_7)\) at \(a,b\), and set \(Q=\sum C_iJ_i\). Take the **unnormalized** \(P=Q/((X-a)(X-b))\), \(p_\star=XP\). There is a polynomial identity, valid also on the degree-six stratum:
\[
 \int_0^1(Jp_\star)F
 =\mu(J_5^2)\bigl(Q_F(a)J_6(b)-Q_F(b)J_6(a)\bigr).
\]
For the derivation write \(Q=A J_5+(B+C_7X)J_6\), by the three-term recurrence \(J_7=(X-1/2)J_6-\beta_6J_5\). The exact cross product gives \(A=(b-a)J_6(a)J_6(b)\). Let
\[
 T_j(u)=\mu\left(\frac{J_j(X)-J_j(u)}{X-u}\right).
\]
The recurrence yields \(J_6T_5-J_5T_6=-\mu(J_5^2)\). At nonzero \(J_6(u)\) for \(u=a,b\), the constraint \(Q(u)=0\) gives \(\mu(Q/(X-u))=-A\mu(J_5^2)/J_6(u)\); the extra \(C_7J_6\) term has zero integral. Divide \(Q_F\) by the two-anchor quadratic. Its quotient has degree at most four and is killed by \(Q\), leaving the usual linear interpolant of \(Q_F(a),Q_F(b)\). Substituting the last two integrals proves the displayed formula; equality of rational polynomials also extends it across the polar stratum. The elementary proof above, not the possibly zero unnormalized cross product, decides that stratum.

In particular, when both nonpolar anchors lie below \(1\), the strict positivity of their two average-square values forces their \(J_6\) values to have the same sign. The small replay verifies the full polynomial identity and both polar quotient reductions exactly over rational coefficients. No numerical interpolation of the oriented equation or new stage-count claim is involved.

Use Python and SymPy:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python -B replay.py | diff -u expected.txt -
