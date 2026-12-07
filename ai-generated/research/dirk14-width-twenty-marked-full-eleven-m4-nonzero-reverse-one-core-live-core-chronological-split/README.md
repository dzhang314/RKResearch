# Full-eleven M4-double: the two genuine clean interactions force the core to straddle the proper clean

**Scoped theorem.** Keep the anchored real one-reverse-core, live-pool, visible-reflected-cubic setting of the [reflected quartic contrast](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-visible-reverse-core-contrast/README.md). For an actual nonzero admissible profile \(P=D/[(x-r)(x-\tau)]\), suppose its defining actual \(f\in F_6\) satisfies \(f,Cf,C^2f\in F_6\). This includes every true \(F_4\) quartic and the admissible fifth head in the invisible rank-three fourth cell.

The true forward and reflected scalar pairings force an interaction from the core fibre \(\tau\) into the physical weighted clean \(r\), and another from that clean back into the core fibre. They are nonzero before any stage projection. In particular the local grade-seven trace modulo its forward invariant part has dimension two.

In the nonzero \(T(\tau)\kappa\) four-weight visible exception of the preceding proof, **exactly two** of the four distinct weighted core amplitudes occur before the actual clean \(r\), and **exactly two** after it. In the invisible \(F_4=U_f,\ z=3\) three-amplitude exception, **exactly one** unmasked core row occurs before \(r\) and **exactly two** after it. These sharply restricted core chronologies remain necessary conditions, not impossibility claims.

## 1. Local contrasts and their genuine integration budget

Use forward indexing and define \(\theta=P(\mathbf c)-f\), \(\eta=b\odot\theta\). For any numerical clock \(x\) write \(\theta_x,\eta_x\) for the localized physical columns, so \(\eta_x=b\odot\theta_x\); also \(\Delta_x=\sum_i(\eta_x)_i\). The admissibility identities, local \(q\)-pairing of \(\theta\), and the ordinary degree-thirteen/signed degree-ten moments used in §3 of the preceding proof do not need the grade-eight square of \(\theta\) to obtain
\[
       \Delta_x=\omega_xP(x)\quad(x\in S=\{0,r,\tau,1\}),\qquad
       \Delta_x=0\quad(x\notin S),\qquad
       q^\mathsf T\theta_x=u^\mathsf T\theta_x=0.
\tag{1}
\]
The \(\omega_x\) are the exact Lobatto weights, positive at the two proper labels. The actual nonzero \(\eta_r\) is \(b_rP(r)e_r\), and \(\eta_0\) is supported on the literal zero forward row at the origin. Indeed the nonterminal off-core weighted cleans are just those two rows, all other off-core dirty amplitudes equal \(P(c_i)\), and at a joint-zero row there is no ordinary contribution. Thus \(\eta_x=0\) outside \(S\) pointwise, not merely after pooling.

Each \(\eta_x\) annihilates the whole true \(F_7=U_f+h\mathcal P_{6-z}\): its product pairing with \(U_f\) is zero because \(b\odot U_f\) is localized in \(U_r\) and \(\theta_x\perp U_r\); its pairing with \(h\) is zero by \(b\odot h\in U_r+q\mathcal P_{z-2}\) and (1). On the forward side, \(\theta_y\in U_f\) for \(y\notin S\). Such a column is supported only on raw joint-zero axes outside the core, so the exact local characterization pays this assertion. At \(y=1\), \(\theta_1=P(1)e_s+w_1\) with \(w_1\in U_f\), by the same argument. The actual \(Ae_s=0\) and \(AU_f\subset F_7\) therefore give
\[
 \eta_x^\mathsf T A\theta_y=0\quad(y\notin S\setminus\{1\}),\qquad
                       \eta_0^\mathsf T A=0.
\tag{2}
\]
This uses the actual forward invariant core, not its representation in \(F_4\) or \(F_5\).

Set \(K_{xy}=\eta_x^\mathsf T A\theta_y\) for \(x,y\in S\). For any polynomial \(p\) of degree at most two, the actual scalar input \(Pp\) has degree at most six and the omitted pure term \(p(C)f\) is genuinely \(F_6\) by hypothesis. Its forward primitive differs from \(J(Pp)(\mathbf c)\) by \(F_7\), so its pairing with \(\eta_x\) is exact. Equation (2) now gives
\[
             \sum_{y\in S}K_{xy}p(y)=\Delta_x \int_0^xP(t)p(t)\,dt.
\tag{3}
\]
For the reflected identity, \(\eta\odot p(\mathbf c)=b\odot(Pp)(\mathbf c)-p(C)(b\odot f)\); the scalar degree is at most six and the actual signed part belongs to \(M_6\) since \(b\odot f\in M_4\). The reflected primitive error belongs to \(M_7^0=U_r+q\mathcal P_4\) and is annihilated by the localized \(\theta_y\) by (1). Thus
\[
             \sum_{x\in S}p(x)K_{xy}=\Delta_y \int_y^1P(t)p(t)\,dt.
\tag{4}
\]
No square or high-grade product of the admissible fifth head has been used in (1)--(4).

Apply (3) at \(x=r\) with \(p(t)=t(t-r)/[\tau(\tau-r)]\), using the actual zero terminal column in (2). Apply (4) at \(y=r\) with \(p(t)=(t-r)(t-1)/[(\tau-r)(\tau-1)]\), using the actual zero origin row. We obtain
\[
\begin{aligned}
 K_{r\tau}&=\frac{\Delta_r}{\tau(\tau-r)}
                  \int_0^r t(t-r)P(t)\,dt,\\
 K_{\tau r}&=\frac{\Delta_r}{(\tau-r)(\tau-1)}
                  \int_r^1(t-r)(t-1)P(t)\,dt .
\end{aligned}
\tag{5}
\]
The exact ordered thirty-role computation in the companion script gives a nonzero residue for every first integral with monic \(P\) (product 1195 modulo 1361). The second integral is the same test after reflection, since \(D(1-x)=D(x)\). All proper-root denominators are guarded. The polynomial reduction is valid over the localized splitting ring: the leading coefficient \(429\) of \(D\) and every integration denominator up to seven are prime units, and its six roots reduce to distinct residues. Thus the product nonzero modulo the split prime proves each characteristic-zero value nonzero. In particular both entries in (5) are nonzero.

## 2. Two independent quotient directions at the actual core clock

The clean \(r\) has the actual \(E_6+\mathbb Re_s\) scalar-cardinal representation of §2 of the profile dispatch. Its \(A\)-column therefore lies in \(E_7\), because \(A E_6\subset E_7\) and \(Ae_s=0\). At the core clock let \(V_\tau\) denote the local \(E_7\)-trace and \(U_\tau\) the local \(U_f\). We have \(V_\tau=u^\perp\) and \(V_\tau=U_\tau+\operatorname{span}(\mathbf1_\tau,h_\tau)\). The functional \(A_{r,\tau}\) on this space kills \(U_\tau\), since \(AU_f\subset F_7\) and \(F_7\) vanishes on the actual off-core weighted clean \(r\). It evaluates \(\theta_\tau\) nontrivially by \(K_{r\tau}\ne0\).

Also \(\eta_\tau^\mathsf T A e_r\ne0\), since \(\theta_r=P(r)e_r+w_r\) with \(w_r\in U_f\), and \(\eta_\tau\) annihilates \(AU_f\). Hence the class of \((Ae_r)|_\tau\) modulo \(U_\tau\) is nonzero. It is annihilated by \(A_{r,\tau}\), since the actual input taps \(A_{ri}\) and column entries \(A_{ir}\) cannot both be nonzero at any \(i\) with \(c_i=\tau\ne r\): \(A\) is physically lower triangular. Thus this class and \(\theta_\tau\) are independent in \(V_\tau/U_\tau\), which must have dimension two.

This establishes a true local rank requirement even if there are extra omitted masks at \(\tau\). It also distinguishes the actual zero-pool root: for \(f=w+hR(C)\), \(w\in U_f\), the local pairing yields \(R(\tau)[qh]_\tau=P(\tau)Q_\tau\). If \(R(\tau)\ne0\), then \(Q_\tau=0\) would imply that \(q_\tau\) annihilates the unit, head and local \(U_f\), as well as \(u\), giving \(q_\tau=0\) and the contradiction of the preceding proof. Conversely \(R(\tau)=0\) forces \(Q_\tau=0\). This does not equate that zero *numerical pool* with a pointwise-zero raw \(q_\tau\).

## 3. Exact physical splits in the two surviving exceptional fibres

First take the nonzero \(T(\tau)\kappa\) surviving visible quartic of §3 of the preceding proof. All four weighted core rows have distinct \(f\)-amplitudes and are exactly the support of \(u\); every other raw row at this clock is joint-zero and has its literal axis in \(U_f\). The true returned local \(w=f\odot(P(\mathbf c)-f)|_\tau\) in \(U_f\) can be cleared of all those joint-zero axes, giving a genuine \(U_f\) vector supported exactly at the four weighted rows and nonzero at each. Since \(A_r\) kills \(U_f\), the nonzero \(A_{r,\tau}\theta_\tau\) cannot come from those axes. Nor can it use only one preceding weighted core row: that row's tap would vanish by the true \(w\)-equation. At least two of the four must therefore precede \(r\).

The actual \(Ae_r\) local trace on these four rows is a polynomial of degree at most two in their distinct \(f\)-amplitudes, since it lies in \(E_7\) and the three-dimensional trace is \(\operatorname{span}(1,f,f^2)\). Its values vanish by causality at all weighted core rows preceding \(r\), while \(\eta_\tau^\mathsf T A e_r\ne0\). A nonzero quadratic cannot have three distinct roots. Thus at most two precede \(r\). Exactly two precede and two follow the actual \(r\), with no assertion that these are contiguous physical rows.

In the invisible \(F_4=U_f,\ z=3\) exception, all masks have actual zero \(h\) values and the unmasked triple is exactly the support of \(u\), with three distinct \(h\)-amplitudes. The masks at this clock are literal singleton joint-zero axes, so their contribution to \(A_{r,\tau}\theta_\tau\) is zero by \(AU_f\subset F_7\). Therefore at least one of the unmasked three precedes \(r\). The actual \(Ae_r\) has an affine local trace in the three distinct \(h\)-amplitudes (the unmasked grade-seven trace is \(\operatorname{span}(1,h)\)); it is zero at every preceding row but nonzero in the unmasked block by the nonzero \(\eta_\tau\)-pairing. At most one of those three can precede. The exact split is one before, two after, again allowing arbitrary other labels between them.

The fixed two-way integration argument is more general than either exceptional fibre; no unrestricted lower-bound increase or whole-tableau Lean theorem is claimed.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
