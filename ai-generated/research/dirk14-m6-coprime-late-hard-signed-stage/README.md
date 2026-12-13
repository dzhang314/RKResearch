# A signed stage must intervene before the clean stage in the hard six-abscissa case

In the real 20-stage DIRK14 case of the [six-signed-abscissa reduction][six], assume the hard three-weight alternative with first exceptional stage \(\tau_1\) at abscissa \(\tau\). At least one signed stage lies physically between \(\tau_1\) and the proper clean stage \(r\). In particular \(\tau_1\) is not physical row 10. If exactly one signed stage \(x\) intervenes, the two couplings through it are nonzero and its diagonal is \(x-\tau\). This does not exclude the one-intervening case or change the unrestricted real bound of 20–21 stages.

Keep the visible anchored full-fourth \(M_6\) chart, the actual grade-eight model origin, the coprime \(z=2\) assumptions, \(B(0)B(r)\ne0\), six earlier distinct signed off-core abscissae, and no signed repetitions of \(0\) or \(r\). The preceding [hard chronology][hard] and [six-abscissa reduction][six] put the proper clean stage at physical row 11, with \(\tau_1<r<\tau_2<\tau_3\) in physical order and both pure coordinate axes before the second distinct nonzero-\(\mathbf f\) stage. No additional \(C(2)\) assumption is used.

## Use the commutator to force the first exceptional diagonal to zero

Suppose at least five of the six signed rows precede \(\tau_1\); otherwise the first assertion is immediate. At each of the signed rows, the identities \(b_i f_i=d_i T(c_i)\) and \(T\propto B\) from the [coprime prefix reduction][early], together with \(d_i B(c_i)\ne0\) from the [late reduction][late], give \(f_i=P(c_i)\ne0\) and \(h_i\ne0\). Thus both pure axes precede \(\tau_1\).

Use \(Jq(x)=\int_0^x q(t)\,dt\). With the previous polynomial \(P\), define
\[
 S(X)\coloneqq XP(X),\qquad
 \mathbf v\coloneqq C\left(P(C)\mathbf1-\mathbf f
   -\sum_{i\ {\rm a\ pure\ axis}}P(c_i)\mathbf e_i\right),
 \qquad K\coloneqq CA-AC-A^2 .
 \tag{1}
\]
The subtracted vectors belong to the true fourth defect space. Hence \(\mathbf v\) is a genuine grade-five vector with scalar model \(S\). It can be nonzero only at \(r,\tau_1,\tau_2,\tau_3\) and the terminal stage. At \(\tau_1\), its component \(\tau(P(\tau)-f_{\tau_1})\) is nonzero by the hard marked condition.

The scalar model of \(K\mathbf v\) is zero, since \(xJS-J(xS)-J^2S=0\). Thus \(K\mathbf v\) belongs to the true seventh defect space \(U_f+\mathbf h\mathcal P_4(C)\) of the [anchored chart][anchor]. Lower triangularity makes it zero before \(\tau_1\). Its quartic part therefore vanishes at five distinct signed abscissae, and the remaining part on the two earlier axes is also zero. Evaluating \(K\mathbf v=0\) at its first possible nonzero row gives
\(-a_{\tau_1,\tau_1}^2v_{\tau_1}=0\), so \(a_{\tau_1,\tau_1}=0\).

## Use the two genuine clean-row evaluations

Set \(\mathbf u\coloneqq A\mathbf v\). It is zero through \(\tau_1\). The weighted origin \(O\), even if it lies between \(\tau_1\) and \(r\), has \(u_O=JS(0)=0\) by the grade-six clean law. At \(r\) the [anchored clean law][anchor] gives \(u_r=JS(r)\) and \((A\mathbf u)_r=J^2S(r)\), through grades six and seven respectively. The clean diagonal is \(g=JK_r(r)\), where \(K_r\) is the clean cardinal polynomial for \(r\), by applying the same clean law to its coordinate vector modulo the terminal axis with zero column. Consequently
\[
 \sum_{\substack{i\ \text{signed}\\\tau_1<i<r}} A_{ri}u_i
     =J^2S(r)-gJS(r).
 \tag{2}
\]
The right-hand side is nonzero by the exact check below. The interval therefore contains a signed stage. If it contains only \(x\), the single summand is \(A_{rx}A_{x,\tau_1}v_{\tau_1}\ne0\). At that stage the equation \(K\mathbf v=0\) reduces to
\((x-\tau-a_{xx})u_x=0\), proving the diagonal identity.

## Exact nonzero check

By the [saturated cardinal formulas][sat], up to a common nonzero factor, \(S=S_0\), with
\[
 D\coloneqq L_7'/56,\qquad H(X)\coloneqq XD(X),\qquad
 S_0(X)\coloneqq\frac{XD(X)}{(X-r)(X-\tau)},\qquad
 K_r(X)\coloneqq\frac{H(X)}{(X-r)H'(r)} .
 \tag{3}
\]
Here \(L_7\) is the shifted Legendre polynomial and \(r,\tau\) are distinct roots of \(D\). At the prime \(1361\) the polynomial \(D\) has unit leading coefficient and six distinct simple roots. In any splitting field place above that prime, each root is integral, and the full split factorization forces different roots to reduce to different residues. The checker evaluates \(J^2S_0(r)-JK_r(r)JS_0(r)\) for all 30 ordered distinct residue pairs. The product is \(514\bmod1361\), not zero. All integration and cardinal denominators are units. This proves nonvanishing in characteristic zero without reducing unknown tableau entries or their common scale.

Run **python3 -B check.py | diff - exact-replay.log**. The checker was independently derived using residue root products rather than synthetic division. The [pinned inputs](PINNED.tsv) are from the revision in SOURCE-REVISION. This is a written proof with exact arithmetic, not a Lean certificate.

[six]: ../dirk14-m6-coprime-six-grade-five/README.md
[early]: ../dirk14-m6-coprime-early-grade-five/README.md
[late]: ../dirk14-m6-coprime-late-shared-determinant/README.md
[sat]: ../dirk14-m6-saturated-shared-cardinal-proof/README.md
[anchor]: ../dirk14-width-twenty-marked-full-eleven-m5-m6-one-reverse-core-live-visible-anchored/README.md
[hard]: ../dirk14-width-twenty-marked-full-eleven-m6-one-reverse-core-live-hard-tau-order/README.md
