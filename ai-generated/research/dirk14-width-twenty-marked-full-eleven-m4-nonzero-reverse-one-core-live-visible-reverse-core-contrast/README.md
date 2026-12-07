# Full-eleven M4-double: the reflected quartic contrast and the exceptional physical core

**Scoped theorem.** Use the original real ordinary lower-triangular width-twenty order-fourteen tuple \((13,15,16,17,19,20)\), with one reverse invariant direction, live numerical \(q\)-pools, \(d\notin U_r\), and \(C(2)\). Then:

* Any admissible nonzero quartic profile is impossible if its defining actual vector preserves the reverse invariant line by coordinatewise multiplication, or if the whole localized \(q\)-vector at the reverse-core clock is zero.
* In particular, a visible \(f\in F_4\) is impossible whenever the actual local \(E_5\)-trace at the core clock equals its \(E_7\)-trace. This excludes all visible \(z=3,\ U_f\subset F_5\) cells, and the \(z=2,\ U_f\subset F_5\) cells whenever some true \(F_5\) moving multiplier is nonzero at the core clock. Neither assertion requires all of \(U_f\) to be in \(F_4\).
* A surviving visible \(F_4\) profile has a specific actual \(b f\) relation on the core fibre. If the two scalar coefficients specified in §3 are nonzero, precisely four physical weighted rows at that clock have four distinct quartic amplitudes, and their grade-five local trace is only two-dimensional. A two-pair repetition is impossible.
* If \(F_4=U_f\) with \(z=3\), so that the quartic space is invisible, the only surviving admissible fifth-grade head has exactly three unmasked physical rows at the core clock, with three distinct head amplitudes and a nonzero numerical \(q\)-pool there.

These are further scoped exclusions and small physical-fibre reductions, not a closure of all remaining one-core live cells.

## 1. Reflected first-current argument without forward mask refund

Use the [profile dispatch](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-profile-dispatch/README.md). In forward indexing the reverse line is supported at a single clock \(\tau\). Choose a nonzero generator \(u\), and write
\[
d=\lambda q+\gamma u,\quad \lambda\ne0,\quad q\perp u,\qquad
M_3=\mathbb Rd,\quad M_j=U_r+q\mathcal P_{j-3}\ (4\le j\le6),
\quad M_7^0=U_r+q\mathcal P_4.
\]
The actual nonterminal off-core weighted cleans in \(C(2)\) are the literal forward origin and a proper root \(r\) of \(D=L'_7/56\), in addition to the separately marked terminal at one, with \(\tau\ne r\) another proper \(D\)-root. Up to nonzero scale the profile is \(P=D/[(x-r)(x-\tau)]\). Here \(L_7\) is the shifted Legendre polynomial. In particular \(P\) is nonzero at \(0,r,\tau,1\).

An actual admissible \(f\in F_6\) means \(b\odot f\in M_4,\ d\odot f\in M_7^0\). Thus
\[
b\odot f=qT(C)+\beta_bu,\qquad
d\odot f=\lambda qP(C)+\gamma' u,\qquad \deg T\le1.
\tag{1}
\]
Off the core clock, \(f_i=P(c_i)\) at every raw \(q_i\ne0\). At off-core weighted cleans \(f_i=0\) by the first equation, including the literal terminal since \(F_6\) is terminal-zero.

Set the actual reverse contrast \(\eta=b\odot(P(\mathbf c)-f)\). Switch to reverse physical order, \(Y=I-C,\ N=A^{\mathsf T}\) reflected, \(v\) the reflected ordinary weights. Use the reverse earliest-pivot clock-local projection \(\pi\) along \(U_r\), with zero insertion \(E\), \(Q_*=I-E\pi\), and \(N'=\pi N E\). The projected contrast always satisfies
\[
                 \eta'=\pi\eta=v'\widehat P(Y)-q'\widehat T(Y),
\tag{2}
\]
where hats substitute \(x=1-y\). This statement does not require that \(\pi\) commute with the arbitrary diagonal multiplier by \(f\).

Suppose first that \(u\odot f\in U_r\). Then multiplication by \(f\) is symmetric and preserves \(U_r\), so \(q\odot f\perp U_r\). The second identity in (1) now gives \(q\odot f=qP(C)\) exactly. Choose the causal projection along the joint clock and \(f\)-amplitude blocks; it commutes with both multipliers. Thus \(\eta'_i=v'_i(\widehat P(y_i)-f'_i)\) is supported at \(q'_i=0\). The same support conclusion holds without multiplier invariance if the entire localized \(q_\tau\) is zero: outside the core the projection is the identity and (1) gives the support, while at the core \(q'=0\).

The support of \(\eta'\) is confined to forward clocks \(0,r,\tau,1\). The off-core row at \(r\) is unchanged and has nonzero value \(b_rP(r)\). Hence the first physical nonzero entry of \(Y\eta'\) has reverse clock \(a\in\{1-r,1-\tau\}\): the reverse initial terminal at zero is killed, and the forward literal origin is last in reverse order. Its projected \(q'\)-entry is zero and its scalar base \(v'_i\) is nonzero by (2).

The genuine reverse primitive and commutator estimates on \(Y\eta\) use scalar degree five and the signed part \(Y(b\odot f)\in M_5\). Explicitly, before projection their errors belong respectively to \(M_6\) and \(M_7^0\). Projecting does not exceed these spaces: the primitive correction is \(-\pi NQ_*\) with image in \(\pi M_5\); the commutator difference is
\[
\pi(-YNQ_*+NQ_*Y+NQ_*N+N^2Q_*-NQ_*NQ_*),
\]
in \(\pi M_6\) because \(U_r\subset M_4,\ NU_r\subset M_5\) and the next true advances. Thus
\[
\begin{aligned}
N'(Y\eta')-v'J[y\widehat P](Y)&\in q'\mathcal P_4,\\
(YN'-N'Y-(N')^2)(Y\eta')&\in q'\mathcal P_4.
\end{aligned}
\]
At the first active row both errors vanish. The first-current commutator equals minus the square of its actual projected diagonal times the nonzero current input. Hence that diagonal is zero. The primitive identity gives \(J[y\widehat P](a)=0\). Reflection preserves the six proper \(D\)-roots, and \(\widehat P\) is proportional to the fixed quartic obtained by deleting \(1-r,1-\tau\). The exact thirty ordered proper-role obstruction in the [rank-one visible proof](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-rankone-visible-complete/README.md), §3, rules out this integral at either role (residue product 1033 modulo 1361). No original forward mask algebra or forward chronology was needed.

## 2. The grade-five local trace and the fully represented fifth core

Every clock-local annihilator of \(E_7\) belongs to the corresponding localized \(U_r\): a nonzero head-polynomial part of \(M_6=U_r+q\mathcal P_3\) cannot be localized because at least eleven nonzero numerical \(q\)-pools differ from \(\tau\), and the actual head polynomial has degree at most three. At \(\tau\) the local \(E_7\)-trace is therefore precisely \(u^\perp\) in that physical fibre. It is spanned by the local unit, localized \(U_f\), and the head \(h\) from the true \(F_6=U_f+h\mathcal P_{5-z}\).

For \(f\in F_4\), the localized \(u\odot f\) annihilates the true \(E_5\), since the product \(f E_5\subset E_9\) and \(u\in M_4\). If the two local traces coincide, this puts \(u\odot f\) in \(U_r\), and §1 applies. There is no claim about local trace equality where a forward direction is still missing.

In particular, suppose \(U_f\subset F_5\) and \(f\in F_4\) has a nonzero quartic profile. Write \(f=w+hR(C)\), \(w\in U_f,\ \deg R\le3-z\), with \(R\ne0\). Indeed an admissible vector in \(U_f\) has zero local \(q\)-pair on every clock; its profile multiplied by each of the at least eleven off-core nonzero \(Q_x\) would vanish, so its profile would be zero. If \(R(\tau)\ne0\), the local \(E_5\)-trace contains \(h|_\tau\), as well as all localized \(U_f\) and the unit. More generally any actual \(F_5\) vector with nonzero head multiplier at \(\tau\) supplies that same trace. For \(z=3\), \(R\) is a nonzero constant, so this is automatic. For \(z=2\), it includes all \(R(\tau)\ne0\) and every full three-polynomial moving fifth space, but does not assume a value at the possible missing root.

## 3. A genuine local product refund and a four-weight exceptional fibre

For this section let \(f\in F_4\) be a visible quartic. Keep the original forward indexing. The actual ordinary product of the head has the true cap
\[
                         b\odot h\in U_r+q\mathcal P_{z-2},
\tag{3}
\]
as in §2 of the [fully represented fourth-core proof](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-visible-full-fourth-exclusion/README.md). Its degree comparison uses \(b\odot C^{5-z}h\in M_6\) and the many off-core live labels, not an assumption that \(U_f\subset F_4\). Likewise \(b\odot U_f\subset U_r\) locally by the exact local characterization.

Let \(\theta=P(\mathbf c)-f\). At every clock the local \(q\)-pairing of \(\theta\) is zero: off-core this follows pointwise from the profile, and at \(\tau\) pool the second equation of (1), using \(u^{\mathsf T}f=0,\ u^{\mathsf T}\mathbf1=0\). The local \(q\)-pairing of \(\theta^2\) is zero too, because off-core it vanishes pointwise against \(q\), while its total pairing is zero by the genuine grade-eight product and \(q\in M_4\). Both local columns are orthogonal to \(u\).

The numerical ordinary contrast \(\Delta_x=[b\odot\theta]_x\) is supported at \(0,r,\tau,1\). Equation (1) gives, with \(B_x=[b]_x,\ Q_x=[q]_x\),
\[
                  \Delta_x=P(x)B_x-T(x)Q_x.
\]
Its moments through degree nine equal the exact integral moments of \(P\): the ordinary degree is at most thirteen and the signed cap at most ten. The genuine eight-node Lobatto quadrature has the same moments, with \(P\) vanishing at its four other proper nodes. (Its degree-thirteen exactness follows by division by the node hull \(x(x-1)D\) and the orthogonality of \(D\) for \(x(1-x)\,dx\).) The four-label Vandermonde identity therefore gives \(\Delta_x=\omega_xP(x)\) at these four labels. In particular \(\Delta_\tau\ne0\): the ordinary Lobatto weight at a proper node is positive by the degree-twelve nonnegative cardinal-square test \(x(1-x)(D/(x-\tau))^2\).

Consider now the localized actual vector \(w=(f\odot\theta)|_\tau\). It is orthogonal to \(u\) by the grade-eight pairing and to the local \(q\) by the two \(\theta\)-pairings. Its local ordinary sum is zero, since
\[
[b\odot f]_\tau=T(\tau)Q_\tau,\qquad
[b\odot f^2]_\tau=T(\tau)[q\odot f]_\tau=T(\tau)P(\tau)Q_\tau.
\]
The ordinary product \(b\odot w\) annihilates the local unit by this equality, the head \(h\) by (3), and every localized \(U_f\) vector by \(b\odot U_f\subset U_r\). The local \(E_7\)-trace is \(u^\perp\) by §2, so \(b\odot w\in U_r\). The exact clock-local forward characterization now gives \(w\in U_f\). This refund is valid even if the returned local direction is missing from \(F_4,F_5\).

Write the two actual local identities as
\[
d\odot\theta=\kappa u,\qquad
b\odot f=(T(\tau)/\lambda)d+\beta u
\quad\text{on the fibre }\tau,
\qquad \kappa=P(\tau)\gamma-\gamma'.
\tag{4}
\]
In fact the first is globally supported there. Multiplying the second by \(\theta\), the refund just proved yields
\[
                 (T(\tau)\kappa/\lambda)u+\beta(u\odot\theta)\in U_r.
\]
If \(\beta\ne0\), the multiplier preserves \(U_r\), impossible by §1. Thus every survivor has \(\beta=0\) in (4).

Suppose additionally \(T(\tau)\kappa\ne0\). Every row on the support \(S\) of \(u\) then has nonzero \(b_i,f_i,\theta_i\) because \(b_i f_i\theta_i=(T(\tau)\kappa/\lambda)u_i\). Since \(u\) genuinely annihilates \(1,f,f^2\) locally, and \(u\odot f\) must not be a multiple of \(u\), at least four rows belong to \(S\): with at most three distinct amplitudes, their grouped \(u\)-sums each vanish by Vandermonde, forcing at least two rows per nonzero group.

Let \(W\) be **all** nonzero ordinary weight rows at this clock, so \(S\subset W\). The restrictions of \(U_f\) to \(W\) are at most one-dimensional, since localized \(b\odot U_f\subset\mathbb Ru\) and all \(b_i\ne0\) on \(W\). The full local trace restricts to \(u_W^\perp\), of dimension \(|W|-1\), and is spanned by unit, head and those \(U_f\) restrictions. Hence \(|W|-1\le3\), proving \(|S|=|W|=4\). There are no additional weighted rows at this clock.

The four actual amplitudes are either all distinct or two pairs with different values. Three distinct groups would include a singleton with nonzero \(u\)-entry, contradicting the three Vandermonde identities. In the two-pair case, the \(u\)-sum on each pair is zero. By (4), \(d_i=\kappa u_i/\theta_i\) and \(b_i=T(\tau)\kappa u_i/(\lambda f_i\theta_i)\) on the four weighted rows. Then their ordinary contrast weights \(b_i\theta_i\) sum to zero within each pair, and there are no other weighted rows. This contradicts \(\Delta_\tau\ne0\). Thus all four amplitudes are distinct.

Every actual grade-five local trace vector on these four rows is affine in \(f\). Indeed the local trace of \(E_7\) there is the three-dimensional space \(u_S^\perp=\operatorname{span}(1,f,f^2)\). The actual \(u\odot f\) annihilates \(E_5\) but not \(f^2\), because the four-amplitude Vandermonde yields \(u^{\mathsf T} f^3\ne0\). Hence its local \(E_5\)-trace is exactly \(\operatorname{span}(1,f)\). Also every other row at this same clock is joint-zero \(b=q=0\): it is outside \(S\), has \(b_i=0\), and the \(\beta=0\) identity in (4) with \(T(\tau)\ne0\) forces \(d_i=\lambda q_i=0\). In particular \(Q_\tau\ne0\) in this surviving subcase, because the sum \(\sum_{S} u_i/\theta_i\) is nonzero for four distinct nonzero \(\theta_i\) (otherwise the four independent functions \(1,\theta,\theta^2,1/\theta\), after clearing nonzero factors, would annihilate \(u_S\)). Equations (4) and the zero \(u\)-sum give \(Q_\tau=(\kappa/\lambda)\sum_{S}u_i/\theta_i\). The zero \(T(\tau)\kappa\) alternatives are not asserted excluded.

## 4. Invisible fourth space of full invariant rank three

Now assume \(F_4=U_f\) has rank three. This hypothesis is separate from the visible \(F_4\) of §3. The invariant two-detector gain in the profile dispatch gives \(f_5\ge5\); the true forward strip therefore gives
\[
               F_5=U_f+h\mathcal P_1,\qquad
               F_6=U_f+h\mathcal P_2,\qquad E_6=E_5+CE_5.
\]
Both \(h,Ch\) are genuinely grade five. Thus \(d\odot h\) annihilates \(E_5+CE_5\) by the true grade-ten pairing, and is terminal-zero. Equation (3) puts \(b\odot h\in M_4\) for \(z=3\). Consequently \(h\) is admissible; it has nonzero profile by the kernel theorem, since \(h\notin U_f\). It has exactly the fixed visible polynomial \(P\) used in §1. No assertion that \(h\) has actual grade four is made.

The mask-algebra calculation in §2 of the fully represented fourth-core proof applies through its indicator construction: it uses the anchored origin, the actual forward strips and (3), the pure \(F_8\) scalar line and \(U_f\subset F_4\), not visibility of a particular fourth vector. It makes \(U_f\) a coordinate algebra with disjoint full local indicator classes \(m_j\). Each \(m_j\) is genuinely grade four. Since the local \(E_5\)-trace now equals \(E_7\) at every clock, each mask multiplier preserves \(U_r\) by the true grade-four/five pairing. Hence the single reverse relation lies on one complete mask, or entirely outside all masks.

The actual head \(h\), orthogonal to \(U_f,U_r\), vanishes pointwise on the masks. If \(b\odot m_j=0\), the genuine local grade-nine product \(m_j h\) is orthogonal to \(u,q\), its ordinary product is zero, and the local criterion puts it in \(U_f\). Disjointness makes it a multiple of \(m_j\), and its zero sum on that mask gives zero. If \(b\odot m_j\ne0\), the core relation is supported in that mask, and the mask has at most three raw rows by its unit/head local trace and one core relation. The raw restrictions of unit and relation are orthogonal, and \(q\) there is orthogonal to both (the mask has zero local \(q\)-sum). If the restricted \(q\ne0\), then the three functions span the whole physical mask, and \(h\) is orthogonal to them: for \(q\) this is the true grade-nine product \(m_j h\). Hence \(h=0\) there. If restricted \(q=0\), write \(b|_{m_j}=\nu u\), \(\nu\ne0\), and use (3); the head is constant on the support of \(u\). An additional mask row outside that support would have \(b=q=u_i=0\), so its individual axis would belong to \(U_f\) by the local characterization, contradicting the complete indicator-class property. Therefore the head is constant on the whole mask and its orthogonality makes it zero.

If the reverse relation lies on a mask, \(h\) preserves it and §1 gives a contradiction. Otherwise all its support is in the unmasked block at \(\tau\), whose true \(E_7\)-trace is spanned by unit and \(h\); it has at most three raw rows. All masks there are now literal singleton axes (their local trace is just the unit and they have no core relation). If at most two distinct amplitudes occur on the support of \(u\), its annihilation of \(1,h\) makes each grouped \(u\)-sum zero. With at most three physical rows, two nonzero amplitude groups would require at least four. Thus \(h\) would again preserve \(U_r\), impossible by §1.

Only exactly three unmasked rows with three distinct \(h\)-amplitudes, all in the nonzero support of \(u\), can remain. Their localized \(q\) is nonzero by §1. Its numerical pool also cannot vanish: the profile identity of \(dh\), pooled as in §3, gives \([qh]_\tau=P(\tau) Q_\tau\). A zero \(Q_\tau\) would therefore make \(q\) orthogonal to unit, head and \(u\) on the unmasked triple, forcing \(q=0\) since these span all three dimensions. The singleton masks have \(q=0\) by their local criterion; thus the whole localized \(q\) would vanish. This proves the stated necessary triple without claiming it impossible.

## Replay

Only the three direct pinned mathematical endpoints are needed, including the already published fixed quartic arithmetic. No new duplicate arithmetic, Lean theorem or unrestricted stage bound is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
