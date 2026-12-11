# M6 live visible quartic: the exact eighth-grade defect and a later core cut

**Scope.** Use the original real width-twenty order-fourteen \(M_6\)-double tuple \((13,15,17,18,19,20)\) and the [weighted-core reduction](../dirk14-width-twenty-marked-full-eleven-m6-one-reverse-core-live-weighted-tau-triple/README.md): one reverse invariant direction, live numerical \(q\)-pools, visible cubic \(d\notin U_r\), full fourth inclusion \(U_f\subset F_4\), nonzero quartic \(f\in F_4\), and a genuine grade-eight model-zero stage. Let \(\tau\) denote the exceptional clock, \(r\) the genuine off-core proper clean, \(s\) the literal last stage, and \(z=\dim U_f\).

* The standard \(T(\tau)=0\) case with just one unweighted coordinate supporting the reverse core at \(\tau\) is impossible.
* In every other weighted-core case there is a localized \(W\in F_8\) with \(w^{\mathsf T}W\ne0\) and \(b\odot W\in U_r\), where \(w\) spans \(U_r\). It accounts for the exact extra \(E_8\) direction beyond the numerical clock advance of \(E_7\). Every \(u\in F_8\) then satisfies \(u_r=rL_7(r)u_s\), indexing the left side by the actual clean row at clock \(r\). In particular every **terminal-zero** eighth-grade pure defect vanishes there.
* In the hard three-weight case there are at least two distinct additional ordinary-weighted clocks strictly after the second weighted \(\tau\) row, different from \(\tau\) and one. If there are exactly two, their reflected numerical values satisfy the explicit positive-quadrature rule below. At \(z=3\), the cut at \(r\) also has an exact barycentric normalization on all twelve signed pools.

These are scoped restrictions; no full hard-triple or unrestricted stage exclusion follows.

## 1. Construct the extra direction in the physical exceptional fibre

Use \(f=hR(C)\in F_4\), the proven off-core mask clearing, and the normalized \(H=xD,\ D=L_7'/56\). Up to a fixed nonzero coefficient,
\[
           P=D/[(x-r)(x-\tau)],\qquad p=P(\tau)\ne0 .
\]
The true relations are \(bf=dT(C)\), \((f-P(\mathbf c))\odot d\in U_r\), \(d=\alpha q+\delta w\), \(\alpha\ne0\). Products written \(bf\) denote coordinatewise products. In particular, at \(\tau\) there is a scalar \(\mu\) with \((f_i-p)d_i=\mu w_i\). Off-core, \(f_i=P(c_i)\) whenever \(q_i\ne0\), and \(f_i=0\) otherwise: \(h\)-live off-core coordinates are dirty, as in the [silent-head argument](../dirk14-width-twenty-marked-full-eleven-m6-one-reverse-core-live-visible-silent-core/README.md).

For any scalar \(a\) and any \(u\in U_f\) supported at \(\tau\), the genuine grade-four lift \(g=a f+u\) has the same off-core matching with \(aP\). Thus
\[
                         W=g\odot(g-aP(\mathbf c))\in F_8
\]
is localized at \(\tau\). Both products are pure because \(g\) has zero scalar model. On that fibre \(w^{\mathsf T}g=0\), hence \(w^{\mathsf T}W=\sum_{i:c_i=\tau} w_i g_i^2\).

**Three nonstandard weighted values.** Set \(g=f,\ a=1\). Here the three weighted core amplitudes are distinct, and \(w\) is supported precisely there. It annihilates the local unit and \(f\) but cannot annihilate \(f^2\) by the three-value Vandermonde test. Also \(bW=T(\tau)\mu w\) by the two true pointwise relations above.

**Standard values with \(T(\tau)\ne0\).** Use the weighted zero-head row \(O\), the weighted \(p\)-row \(Q\), and the unweighted set \(Z\) of the standard alternative. Here \(w_O,w_Q\ne0\), \(w_Z\cdot f_Z=-p w_Q\ne0\), and \(U_f|_\tau\) consists exactly of the vectors supported on \(Z\) killing \(w_Z\). Keep the two weighted amplitudes and change \(f_Z\) by such a vector. If \(S=\sum_Z w_i\ne0\), choose the constant value \(-p w_Q/S\) on all of \(Z\). It is neither zero nor \(p\), since \(w_O+w_Q+S=0\) and \(w_O,w_Q\ne0\); consequently \(w^\mathsf{T}W\ne0\). If \(S=0\), add a common \(t\) on \(Z\). The change in \(w^\mathsf{T}W\) is \(2t(-p w_Q)\), so a choice with nonzero pairing exists. In both cases \(bW=0\) pointwise, since the weighted amplitudes are still \(0,p\).

**Standard values with \(T(\tau)=0\).** By the same reduction, the only ordinary-weighted row there is \(O\), with \(w_O\ne0\), \(f_O=0\). Let \(Z\) be all unweighted \(\tau\)-rows. The actual local criterion says \(U_f|_\tau\) is supported on \(Z\) and consists there of the vectors orthogonal to \(w_Z,q_Z\). The genuine trace equality
\[
      w^\perp|_\tau=\operatorname{span}(1_\tau,U_f|_\tau,h_\tau)
\]
is a consequence of \(M_6=U_r+q\mathcal P_3\): a head polynomial of degree at most three cannot vanish at all the other live numerical \(q\)-pools, so the local \(E_7\) annihilator is exactly \(\mathbb Rw\). Conversely the actual high forward bands give the displayed trace span. Since \(R(\tau)\ne0\) by the silent-head theorem, replace \(h_\tau\) by \(f_\tau\) in that equality. At row \(O\) only the unit survives. Thus every vector on \(Z\) orthogonal to \(w_Z\) is the restriction of a genuine \(g=a f+u\), \(u\in U_f|_\tau\), with zero \(O\) entry.

If \(w_Z\) has at least two nonzero entries, choose two whose sum is nonzero. This is possible since \(\sum_Z w_i=-w_O\ne0\) for two entries, and for at least three distinct positions their nonzero values cannot all sum pairwise to zero. On the chosen two positions \(i,j\) prescribe \(g_i=w_j,\ g_j=-w_i\), and zero elsewhere on \(Z\). This is orthogonal to \(w_Z\), but its square pairing is \(w_iw_j(w_i+w_j)\ne0\). This gives the desired \(W\); \(bW=0\) since \(g_O=0\).

The remaining case has exactly one nonzero entry of \(w_Z\), on \(Z_*\). The core line is a difference of the two physical rows \(O,Z_*\); their \(f\)-entries are zero and all \(U_f\)-entries there vanish. Since \(q\perp w\) its two entries are equal. Summing \((f-p)d=\mu w\) over this pair gives \(d_O+d_{Z_*}=0\), hence \(q_O=q_{Z_*}=0\) because \(d=\alpha q+\delta w\) and \(\alpha\ne0\). At every other \(\tau\)-row, \(w_i=0\); if \(q_i\ne0\) then \(d_i\ne0\) and \(f_i=p\). An axis with \(q_i=w_i=b_i=0\) is a genuine \(U_f\) axis by the local criterion. Such axes are disjoint from the two head-zero rows.

Subtract from \(\Theta=P(\mathbf c)-f\) its values on these pure axes and on the disjoint true off-core invariant masks, all at grade four. The resulting genuine grade-four column with model \(P\) is supported only on retained head-zero rows of clocks \(0,r,\tau,1\). Indeed the off-core masks are indicator directions on which \(f=0\), and away from masks only the two actual weighted cleans and the literal terminal can have nonzero contrast off-core. At the exceptional clock only \(O,Z_*\) can retain it. Its value at the real clean \(r\) stays \(P(r)\ne0\). Thus its clock multiple, of model \(xP\), has first nonzero coordinate at a proper clock \(a_*\in\{r,\tau\}\) whose \(h\)- and \(U_f\)-entries vanish. The actual grade-six primitive error and grade-seven commutator vanish there by the high bands; there is no omitted-row correction. At that first-current row the commutator is minus the diagonal square times the nonzero input. Forcing the diagonal zero gives \(J[xP](a_*)=0\). The [exact fixed quartic primitive test](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-rankone-visible-complete/README.md), §3, forbids this at either proper root. This excludes the stated singleton-support zero-coupling case.

## 2. The tenth signed moments pay the exact eighth-grade scalar separation

In all cases with a constructed \(W\), \(w\) kills \(B_8=E_7+CE_7\), since \(w\) kills \(E_7\) and is localized. The genuine \(M_6=U_r+q\mathcal P_3\) gives
\[
                 \operatorname{Ann}B_8=U_r+q\mathcal P_2
\]
by comparing a head polynomial and its clock multiple at at least eleven off-core live labels. Thus \(\dim B_8=16\), and the actual \(e_8=17\) and \(w^\mathsf{T}W\ne0\) give \(E_8=B_8\oplus\mathbb RW\). This does not assert \(E_8=B_8\) or \(U_r\subset M_5\).

By the genuine terminal relation \(e_s=H(\mathbf c)+u_s+hS(C)\), \(\deg S\le6-z,\ u_s\in U_f\), multiplication by \(C-I\) reduces the degree-eight scalar power into \(\mathcal P_7(\mathbf c)+U_f+h\mathcal P_{7-z}\): \((C-I)e_s=0\), \(H\) has degree seven and nonzero leading coefficient. Thus
\[
                      B_8=\mathcal P_7(\mathbf c)+U_f+h\mathcal P_{7-z}.
\]
Take a genuine \(v\in F_8\) and write \(v=\Pi(\mathbf c)+u+h Q_0(C)+\gamma W\) with \(\deg\Pi\le7\), \(u\in U_f,\deg Q_0\le7-z\). The true ordinary pure pairing kills \(b\,v\) against scalar tests of degree at most five. The \(U_f\) term is ordinarily annihilated, and the \(W\) term is too because \(bW\in U_r\) is localized of sum zero. The genuine \(b h\in U_r+q\mathcal P_{z-2}\) and the signed scalar moments through degree ten kill the remaining head pairing: the exact degree budget is \((z-2)+(7-z)+5=10\), with no head coefficient if \(z=1\). Ordinary quadrature therefore gives \(\Pi\perp\mathcal P_5\), so \(\Pi\in\operatorname{span}(L_6,L_7)\). At the genuine grade-eight zero-model origin, \(v,U_f,h\) are zero and \(W\) is away from the origin. Hence \(\Pi(0)=0\) and \(\Pi=a_0(L_6+L_7)\). At the literal terminal \(U_f,h,W\) vanish, so \(v_s=2a_0\). At the actual off-core weighted clean \(r\) those same terms vanish. The standard shifted Legendre derivative identity gives \(L_6(r)=(2r-1)L_7(r)\) at the proper \(D\)-root \(r\), proving
\[
                              v_r=r L_7(r)v_s.
\]
In particular this vanishing at \(r\) for terminal-zero defects is exact. One cannot infer that every eighth-grade defect is terminal-zero: the pure defect \(Ae_s-JH(\mathbf c)\) has terminal \(-JH(1)=-1/56\). The identity above is consistent with this example, since \(JH(r)=r L_7(r)/56\).

## 3. Hard triple: an exact tail quadrature after the second weighted row

Use the [physical hard-core chronology](../dirk14-width-twenty-marked-full-eleven-m6-one-reverse-core-live-hard-tau-order/README.md) \(\tau_1<r<\tau_2<\tau_3\). All three raw \(d\)-entries at these weighted rows are nonzero. Write \(Y=I-C\), \(l=1-\tau>0\), and let
\[
  v=\frac{e_{\tau_2}}{d_{\tau_2}}-\frac{e_{\tau_3}}{d_{\tau_3}},
  \qquad \beta=b^\mathsf{T}v=T(\tau)\left(\frac1{f_{\tau_2}}-\frac1{f_{\tau_3}}\right)\ne0 .
\]
Here the subscripts on \(e,d,f\) index actual physical rows. This literal vector is orthogonal to \(M_5=d\mathcal P_2(C)\) because both stages have the same clock. The genuine reverse primitive error for the scalar input \(b\,p(Y)\), \(\deg p\le4\), is in \(M_5\); this follows by pairing with actual \(E_8\) and exact integration by parts at total grade at most thirteen. Thus
\[
            \frac{b^\mathsf{T}\big(p(Y)\odot Av\big)}{\beta}
                                =\int_0^l p(t)\,dt,\qquad \deg p\le4 .
\]
Triangularity makes \(Av\) zero strictly before \(\tau_2\). The endpoints \(0,l\) in reflected clock allow the literal terminal and the later core rows; no positivity of any raw coefficient was used. If the weighted support has at most one other numerical clock \(a\), the test \(t(l-t)(t-a)^2\) (or \(t(l-t)\) with no other clock) vanishes on every sample and has strictly positive integral. Therefore at least two additional distinct ordinary-weighted receiving clocks occur strictly after \(\tau_2\). If exactly two occur, at \(a,b_*\), both effective weights for the measure \(t(l-t)\,dt\) at those two nodes are positive (test each degree-one cardinal squared in the resulting degree-two rule). This measure has mass \(l^3/6\), and its normalized mean and variance are \(l/2\) and \(l^2/20\). Exactness on \((t-a)(t-b_*)\) gives
\[
                         (a-l/2)(b_*-l/2)=-l^2/20 .
\]
This requires neither \(a,b_*\) to have been in the interval in advance nor individual positive ordinary weights.

At \(z=3\) the hard theorem pays exactly twelve live numerical signed pools, the other eleven singleton dirty axes, and \(R\) is a nonzero constant. On all off-core dirty coordinates write the true \(Ae_r\) as \(JK_r(\mathbf c)+f S_r(C)\), \(\deg S_r\le3\), after removing its actual \(U_f\) component, which is zero at those coordinates and the weighted core rows. Here \(K_r=H/[(x-r)H'(r)]\) is the proper clean scalar cardinal. Set \(Q_r=JK_r+P S_r\), a polynomial of degree at most seven. The signed pools satisfy
\[
              [d\odot Ae_r]_x=[d]_x Q_r(x)
                                =\lambda \frac{Q_r(x)}{V'(x)}
\]
on all twelve clocks, where \(V\) is their numerical hull and \(\lambda\ne0\). Off-core this is immediate, while at \(\tau\) it uses \(\sum_\tau d_i f_i=p\sum_\tau d_i\), not equality of the three raw entries. The pure component is disjoint from these signed entries by the saturated count and local criterion. In particular every off-core dirty label physically preceding \(r\) is a root of \(Q_r\). If seven precede \(r\), \(Q_r\) is a nonzero multiple of their monic hull, since its value at \(\tau\) is nonzero. The five remaining nonzero receiving pools then have exactly the barycentric residues on their own five-label hull, with the common scale fixed by the \(\tau\) pool. This is the literal late-cut normalization, not a claim that seven earlier labels are forced.

## Replay

The direct pins give the verified weighted-profile alternatives, the hard physical chronology, and the exact fixed quartic primitive. The new work is exact filtered vector algebra, local physical chronology, and degree-four scalar quadrature. No whole-tableau Lean-native certificate or unrestricted bound change is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
