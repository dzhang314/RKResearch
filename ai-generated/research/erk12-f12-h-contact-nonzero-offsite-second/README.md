# One honest raw contact, with nonzero offsite second deviation

Use the [literal six-evaluation F12 attachment](../erk12-f12-six-eval-seventh-release):
two true size-six modes, an independent size-seven mode, the
stated actual forward and safe ranks, four pairwise independent
lower old responses, and seven strict raw rows. Exactly one raw
row has clock \(h\), equal to the truthful old \(h\)-row's clock.
The other six clocks are pairwise distinct and avoid all six
old evaluation sites. All seven raw weights are nonzero;
the masses \(b_h,\lambda_h\) are always separate except in
scalar quadrature. No condition is placed on their sum.
Assume the canonical first row \(\lambda B=\lambda T\),
\(T=1-C\), and \(J_5(h)=0\) for the positive-weight
\(w=X(1-X)\) monic orthogonal polynomial. This includes
the literal \(h=1/2\) fixture and, for that fixture, the
canonical first row follows from the
[separate first proof](../erk12-f12-h-contact-first-adjoint).

**If ordinary order twelve holds, its actual second deviation
\(d=\lambda TB-\lambda T^2/2\) cannot have any nonzero offsite
entry.** The remaining possibility that \(d\) is supported
only at the raw \(h\)-slot is deliberately not considered
here. No global stage-count claim is made.

## 1. Original second paired marks and the actual contact correction

Use \(L=\prod_s(X-s)\) on the four bad old sites,
\(K_0=XL,\ K=(X-h)K_0,\ N_0\) the six offsite raw nodal
polynomial and \(N_*=(X-h)N_0\). The actual scalar rule is
the degree-eleven cardinal rule on the twelve distinct sites.
Canonical first and the live terminal force its clock to be
1. Because \(J_5\) has simple roots in \((0,1)\), this is
not \(h\). Thus the six offsite raw slots include 1.

The true safe size-ten test \(K\mathcal P_3\) gives an
offsite numerator \(p\in\mathcal P_1\) for \(d\), with
\(p(1)=0\) and a separate contact coordinate.
If \(p\ne0\), scale this covector and write \(p=X-1\):
\[
 d_i=\frac{p(c_i)+\Delta\,1_{c_i=h}}{K_0(c_i)N_*'(c_i)}.
\]
Here scaling is for the polynomial calculation only; the
actual second row in the tail uses its original normalization.

For each of the two lower modes put
\(G_i=\lambda_iK_0(c_i)N_*'(c_i)\ne0\) using
the **individual** raw weights. The six pure tests give
\(P_\alpha\in\mathcal P_4\) with
\[
 P_\alpha(c_i)=\lambda_i L(c_i) N_*'(c_i)U_i^\alpha,\qquad
 P_\alpha(s)=-b_s\mu_s^\alpha L'(s)N_*(s).
\]
Interpolate \(Q_\alpha\in\mathcal P_6\) by
\(Q_\alpha(c_i)G_i=(p(c_i)+\Delta\,1_{c_i=h})P_\alpha(c_i)\).
The true four cubic pair tests on the original eligible
sources give \(Q_\alpha(s)=-p(s)\mu_s^\alpha/s\).
Indeed the old-site cardinal is
\(\ell_s=K/((X-s)K'(s))\), zero at physical raw \(h\);
its offsite pairing uses \(p(s)/(K_0'(s)N_*(s))\).
The actual scalar rule also gives \(\int\ell_s Q_\alpha=0\):
multiplication by \(X-h\) removes the \(\Delta\) term, and
the polynomial \((X-h)pP_\alpha\) has degree at most six,
so the raw cardinal sum is the actual value at \(s\).
The old \(b_s Q_\alpha(s)\) cancels via the true pure equation.

Thus \(Q_\alpha=(X-1)R_\alpha\) (the original live terminal
value), with \((X-h)R_\alpha\perp w\mathcal P_3\) in
degree at most six. As \(J_5(h)=0\), the two-column
space is
\[
 R_\alpha\in V_h\mathcal P_1,\qquad V_h=J_5/(X-h).
\]
This is the recurrence characterization
\(\{J_4,J_5,J_6\}\cap\ker\mathrm{ev}_h=J_5\mathcal P_1\)
at a simple root of \(J_5\).
The two actual \(R_\alpha\)'s span that space, because
\(R_\alpha(s)=-\mu_s^\alpha/s\) at all four bad
sites (they differ from 1), and a genuine pair minor is nonzero.
The evaluations at \(1,h\) on that two-dimensional space
are independent: \(V_h(1)V_h(h)(1-h)\ne0\).
In particular \(p(h)+\Delta\ne0\), since zero would
make both \(Q_\alpha(h)\) vanish although \(p(h)\ne0\).

Use divided integrals \(A_{N_*},A_{Q_\alpha}\) with weight
\(K_0\) and no supplement. At each offsite raw slot
\(A_{N_*}(c_i)=G_i\), but at \(h\) the scalar value is
\(G_h+b_hK_0(h)N_*'(h)\), not \(G_h\).
Consequently the exact degree-at-most-six identity is
\[
 Q_\alpha A_{N_*}-N_* A_{Q_\alpha}
     = pP_\alpha+\epsilon_\alpha\,N_0/N_0(h),              \tag{1}
\]
where \(\epsilon_\alpha=\Delta P_\alpha(h)
                 +b_hK_0(h)N_*'(h)Q_\alpha(h)\).
This follows by agreement at all seven **actual** raw slots.
The leading sixth coefficient gives
\(\epsilon_\alpha/N_0(h)=\int K_0 Q_\alpha\).
Differentiating (1) at 1 (where both \(Q_\alpha,N_*\)
vanish) shows the exact terminal discrepancy
\[
 \begin{split}
 P_\alpha(1)-G_1 R_\alpha(1)
  &=-N_0'(1)\left((1-h)\int K_0 R_\alpha+
                            \int K_0 (X-1)R_\alpha\right)\\
  &=-N_0'(1)\int K_0 (X-h)R_\alpha
   =-\frac{N_0'(1)L(1)I_*}{V_h(1)}R_\alpha(1),            \tag{2}\\
 I_*&=\int_0^1 X J_5(X)\,dX .
 \end{split}
\]
For the last equality substitute \(R_\alpha=V_h(a_\alpha+
b_\alpha X)\) and use
\(\int XJ_5 f=f(1)\int XJ_5\) for \(\deg f\le5\).
Here \(I_*\ne0\) by \(J_5(1)I_*=\int XJ_5^2>0\),
and both distinct-site factors in (2) are nonzero.
This term would be incorrect if the actual correction in
(1) were dropped or if the two weights at \(h\) were
pooled into the raw normalized ratios.

## 2. The two true zero marks leave exactly the old polynomial budget

For a true eligible annihilator through size \(n=7,8,9,10\),
the safe span gives the numerator
\(r(c_i)+\eta\,1_{c_i=h}\) with \(r\in\mathcal P_{11-n}\)
in the same \(K_0 N_*'\) denominator. This is six
offsite coordinates and one separate raw contact coordinate.
The paired mark for mode \(\alpha\) is the actual sum
\[
 \sum_i\frac{c_i^m(r(c_i)+\eta\,1_{c_i=h})P_\alpha(c_i)}
                 {L(c_i)G_i N_*'(c_i)}
 -\sum_s\frac{s^m r(s)\mu_s^\alpha}{K_0'(s)N_*(s)} .
\]
At all nodes other than 1 and \(h\) it equals the
eleven-site leading cardinal sum of \(X^m rR_\alpha\)
(seven actual raw labels plus four bad old labels).
This has degree at most nine and vanishes.
At 1 the difference is a fixed nonzero factor times
\(r(1)R_\alpha(1)\) by (2). The actual raw interpolation
at \(h\) gives \(P_\alpha(h)/G_h
=p(h)R_\alpha(h)/(p(h)+\Delta)\).
The remaining contact difference is
\[
 \frac{h^m\bigl(p(h)\eta-\Delta r(h)\bigr) R_\alpha(h)}
        {(p(h)+\Delta)L(h)N_*'(h)} .
\]
The two independent evaluations \(R_\alpha(1),R_\alpha(h)\)
already force
\(r(1)=0,\ p(h)\eta=\Delta r(h)\) at the true zero mark.
Conversely these remove both differences for every available
mark. Hence \(r=p f\), \(\eta=\Delta f(h)\), and the actual
eligible annihilator is exactly \(d\mathcal P_{10-n}\),
on seven distinct **physical** raw coordinates (including
the contact). This is not inferred from counting the
scalar quotient. The true degree count and the separated
two-mode residues earn it.

## 3. The chronological contradiction

The actual marked-unary and \(dT^jB\) implications of the
[offsite proof](../erk12-f12-six-eval-distinct-live-cap), section 1,
do not require disjoint scalar labels. The polynomial bracket
vanishes at the literal contact in its old evaluations and
uses the same three actual pure responses; the third response
is paid there from the original safe-seventh null input,
not omitted. Thus the annihilators just proved pay the five
original last-feature rows on this physical seven-row suffix.
The [last-five computation](../erk12-f11-four-bad-order12-tail-collision)
then gives the distinct-clock contradiction in the regular
ratio case, using only its guarded scalar equations.
In each exceptional ratio case its backward equations give
\(d\propto\lambda T^j\), \(j=1,2\). The actual cubic paired
and pure tests imply \(\int(1-X)^j\ell_s=0\) for every bad
site, by four-site Vandermonde inversion and the nonzero
actual lower responses. The pooled \(h\)-mass contributes
zero because \(\ell_s(h)=0\); no forbidden division occurs.
Since the \(\ell_s\)'s span \(X(X-h)\mathcal P_3\), this
would force the positive
\(\int X(1-X)^j(X-h)^2=0\). Both exceptional ratio
cases therefore also contradict ordinary order twelve.

## Replay

Python 3 and SymPy with RK_RESEARCH_DIR for out-of-tree replay.
The exact checker separately verifies the generic cardinal
contact correction, its leading coefficient and terminal
derivative, plus both independent signed residues. It does
not replace the actual source/chronology argument by a small
numerical residual.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
