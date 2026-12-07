# Full-eleven M4-double: general quintic nonzero-remainder shadow, including the affine fifth factor

**Scoped theorem.** In the original real width-twenty ordinary order-fourteen M4-double tuple \((13,15,16,17,19,20)\), with one reverse and one forward invariant core, live numerical \(q\)-pools and \(d\in U_r\), suppose
\[
 F_4=U_f+\mathbb RhR,\qquad F_5=U_f+hL\mathcal P_2,\qquad \deg L=1 .
\]
The genuine mixed-product profile of the preceding fifth analysis is \(hRL=T\) at every actual head row, \(\deg T\le5,\ R=Lr,\deg r\le1\). If its terminal remainder is nonzero, then \(\deg T\ne5\). Equivalently, the nonzero-remainder quintic in this affine-fifth-factor case is excluded as well. We also obtain the literal class space and exact clean residues for **every** nonzero remainder here, and a genuine selected common-root shadow for lower-degree \(T\).

This is a compact generalization of the [quintic remainder exclusion](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-rankone-quintic-remainder-exclusion/README.md), whose §§3–5 can be reused without any new fixed arithmetic.

## 1. Exact clean residue before identifying the local class trace

Use the actual rank-one saturation and fifth-profile theorem pinned there. Write \(P=RL=L^2r\) for the degree-at-most-three denominator, to distinguish it from the tableau matrix \(A\). Thus \(hP=T\) on each actual head, \(G=xD,\ D=L'_7/56\), hereditary head cap \(\deg S_5\le5\), true terminal identity \(e_s=G(\mathbf c)+u_s+hS_5(C)\), ten distinct nonzero head-pool labels with monic hull \(V\), and
\[
                          PG+S_5T=\zeta V,\qquad \zeta\ne0 .
\tag{1}
\]
Indeed both left terms have degree at most ten and vanish at the ten labels by the actual terminal relation. The scalar signed moments vanish through ten, the head-pool moments through eight, with rational sums \(\mathcal Q=\sum_x[q]_x/(z-x)\), \(\mathcal H=\sum_x[qh]_x/(z-x)=\eta/V,\ \eta\ne0\). Local pairing of the terminal gives \(G\mathcal Q=-S_5\mathcal H\) by the same polynomial-moment argument as in the previous proof.

The true grade-five contrast
\[
                        \Theta=T(\mathbf c)-hP(C)-T(t_m)m
\tag{2}
\]
is legitimate because \(hR\in F_4\), so \(hRL\in F_5\); \(m\) is the single actual mask and \(t_m\) its clock. It is zero on all live head coordinates and the mask. Its numerical \(q\)-pools have rational sum
\[
                        T\mathcal Q-P\mathcal H=-\eta\zeta/G
\tag{3}
\]
by (1), with all moment budgets paid (\(\deg P\le3,\deg T\le5\)). This identity does **not** need a literal class algebra first. At every one of the seven roots \(r\) of \(G\), the residue is nonzero, so \(T(r)\ne0\): otherwise every raw value of \(\Theta\) at that clock would be zero. This conclusion includes the actual exceptional reverse-core clock whenever it is a root of \(G\).

## 2. Restore the literal class trace even at the common fifth factor

The actual rank-one saturation gives nineteen total dimensions after the sole localized reverse relation: eight ordinary directions, ten head directions, one mask. The pointwise \(hm=0\), zero local ordinary \(h\)-sums and \(bF_6\subset U_r\) were already proved without a premise on the visible cubic. Off the single core clock \(\tau\), each ordinary or head direction is a literal singleton apart from the mask. If the reverse relation is in the mask, the same local dimension argument as in the previous quintic proof gives precisely two mask copies with their difference relation; all other rows have the stated singleton traces.

If the relation is outside the mask, any mask present is a literal single axis. At \(\tau\), if only an ordinary direction is represented, \(h=0\) on its entire fibre by saturation, so the two unmasked rows have the same clean value and their reverse relation is a difference. If only a head direction is represented, the scalar unit and \(h\) are collinear there modulo the absent mask, giving the same nonzero amplitude at both unmasked rows. A nonzero unmasked reverse relation without either direction would have only one coordinate and zero sum, impossible.

It remains that both ordinary and head directions occur at \(\tau\), with three unmasked raw rows. If \(\tau\) is a root of \(G\), then \(T(\tau)\ne0\) by (3), and at its actual head \(hP=T\) makes \(L(\tau)\ne0\). The true grade-five mark \(hL\) has square in \(E_{10}\), annihilated by the local reverse relation \(d\). Therefore that relation annihilates \(1,h,h^2\) there, since \(L(\tau)^2\ne0\). The true amplitudes are nonconstant by the positive ordinary pool, zero ordinary \(h\)-pairing and nonzero head pool. Three distinct amplitudes would give a Vandermonde contradiction, so there are exactly two amplitude classes and the relation is the difference in the duplicate one. The ordinary \(h\)-product \(bh\in U_r\) has zero sum on each of these classes. Hence one amplitude is zero, carrying the ordinary pool, and the other is the unique live head class. Finally the only ordinary clock not a root of \(G\) is one, the literal terminal clock. At that clock the true terminal relation makes every unmasked nonterminal row have the same head value \(-1/S_5(1)\ne0\). Thus that fibre also has just the literal terminal and one possible duplicate head class.

We have recovered the full class-constant \(E_{10}=\operatorname{Ann}d\) with exactly eight ordinary clean, ten distinct head, and one mask class, one of them duplicated physically. The actual \(q\)-clean mass at every \(G\)-root is now given by (3),
\[
                             -\eta\zeta/[T(r)G'(r)] .
\tag{4}
\]
All clean values, actual earliest-representative diagonals, reverse causal class quotient and the scalar/marked reverse budgets (6) of the previous quintic proof hold verbatim. They use only the true reverse core and bands, not \(h\in F_5\). The actual \(F_8,F_9\) clean interpolation lines and \(E_8=\mathcal P_7+U_f+h\mathcal P_6,\ F_7=U_f+h\mathcal P_5\) also remain unchanged. No claim that the contracted tableau preserves order fourteen is made.

## 3. A general polynomial guard for every common root

Let \(K=\gcd(P,T)\) be monic. By (1), \(K\mid V\), so every root of \(K\) is a simple real head label. Write \(P=K P_0,T=K T_0\) with coprime \(P_0,T_0\). At any root \(\rho\) of \(K\), the canceled terminal equation and the actual head identity \(G+h_\rho S_5=0\) give
\[
 S_5(\rho)\big(T_0(\rho)-P_0(\rho)h_\rho\big)
                              =\zeta (V/K)(\rho)\ne0 .
\tag{5}
\]
In particular the anomaly \(\Delta_\rho=T_0(\rho)-P_0(\rho)h_\rho\ne0\) at every common root, including when one of the canceled polynomials is zero there.

A useful general factor argument follows. If polynomials \(X,Y\) satisfy \(PX=TY\), write \(X=T_0 Z,\ Y=P_0 Z\) by coprimality. If in addition \(X(\rho)=h_\rho Y(\rho)\) at every common root, (5) forces \(Z(\rho)=0\) at each of them. As \(K\) is squarefree, \(K\mid Z\), hence \(T\mid X\). This supplies the full denominator, not just its coprime quotient.

## 4. General single-head shadows

Restriction of the actual \(E_6\) to the ten live head classes is surjective. Otherwise a nonzero covector supported on those head classes would annihilate the actual \(E_6\), by insertion at their earliest physical representatives. Its literal terminal coordinate is zero, so it belongs to \(M_7^0=U_r+q\mathcal P_4\). Passing to its class sums eliminates \(U_r\). On the seven clean roots of \(G\) its sums are zero, whereas their actual clean \(q\)-masses (4) are nonzero, so its degree-at-most-four head polynomial is zero. This contradicts the nonzero head-only class covector.

Now assume \(\deg T=5\) and select a head \(\xi\) after the first proper forward clean \(a\). If \(P(\xi)\ne0\), choose a genuine \(Z=U(\mathbf c)+hB(C)\) with its mask value cleared, nonzero just on the selected head among the head classes. Here \(\deg U\le6,\deg B\le4\) by the true \(E_6\) band. The polynomial \(PU+TB\) has degree at most nine and vanishes at the nine other distinct heads. At \(\xi\) it is \(P(\xi)Z_\xi\ne0\). Normalize \(Z,U,B\) so
\[
                           PU+TB=V/(x-\xi).
\]
Subtract this multiple from (1). It yields \(P X=T Y\) for \(X=G-\zeta(x-\xi)U,\ Y=\zeta(x-\xi)B-S_5\). All common roots \(\rho\) are nonselected here, so \(U(\rho)+h_\rho B(\rho)=G(\rho)+h_\rho S_5(\rho)=0\), proving \(X(\rho)=h_\rho Y(\rho)\). Section 3 gives \(T\mid X\). Therefore
\[
                         G=\zeta(x-\xi)U+T V_2,\quad\deg V_2\le2 .
\tag{6}
\]
Subtract \((\alpha+\delta C)\Theta\) from the true \(Z\), using \(T(0),T(a)\ne0\) to anchor the scalar model at zero and \(a\). Its nonzero selected head value is unchanged because \(\Theta\) is clean-only. The resulting genuine grade-six \(\Phi\) has scalar model \(F=x(x-a)Q,\deg Q\le4\). Relation (6) becomes \(G=\zeta(x-\xi)F+\gamma x(x-a)T\). Exactly as in §2 of the previous proof, \(\gamma\ne0\) by the fixed ordered unequal-center integral, \(F\ne0\) by nonzero \(T\) at all proper clean nodes, and the proper ratio is \(T(r)\propto(r-\xi)Q(r)\) for every proper \(r\ne a\).

If \(P(\xi)=0\), then \(T(\xi)=0\) by the actual head equation, so \(\xi\) is a root of \(K\). There is an even simpler genuine shadow: let
\[
                      Z=\left(T/(x-\xi)\right)(\mathbf c)
                             -h\left(P/(x-\xi)\right)(C)
\]
with its mask value cleared. The displayed divisions are exact polynomial divisions, and its scalar and head polynomial degrees are at most four and two respectively, so this is genuinely in \(E_6\). It vanishes on all other heads by \(hP=T\). At the selected head its value is \((K/(x-\xi))(\xi)\Delta_\xi\ne0\) by (5). Subtract \((\alpha+\delta C)\Theta\) to anchor zero and \(a\). Its scalar model is
\[
             F=\frac{T}{x-\xi}\big(1-(\alpha+\delta x)(x-\xi)\big).
\]
The bracket is nonzero (value one at \(\xi\)) and has the two roots zero and \(a\), so \(F=x(x-a)Q,\ Q\propto T/(x-\xi)\), with a nonzero scale. This gives exactly the same ratio at all other proper cleans. In fact this selected-common-root shadow also works with \(\deg T<5\), a necessary restriction for the surviving lower-degree cells.

We have supplied every scalar-model and support hypothesis of the single-head shadow used by §§3–4 of the prior nonzero-remainder proof, independently of a linear denominator or any simple-factor assumption on \(T\) itself.

## 5. General clean advance comparison and completion

For any genuine grade-six input with model \(F\) whose actual advance is clean-only, write \(U=JF\) and \(A\Phi=U(\mathbf c)+u+hB(C)\) with \(\deg B\le5\). The polynomial \(PU+TB\) vanishes on the ten head labels in degree at most ten, so subtracting its proportional multiple of (1) gives \(P(U-\ell G)=T(\ell S_5-B)\). At every common root the actual clean-only advance and the terminal give \((U-\ell G)(\rho)=h_\rho(\ell S_5-B)(\rho)\). The factor argument of §3 therefore yields \(T\mid U-\ell G\). For \(\deg T=5\) this is exactly the degree-two quotient needed in §§4–5 of the previous proof.

All remaining deductions there now apply unchanged: the actual grade-six shadows and fixed ordinary/clean signed ratios give the checked late-head determinants, no head after the second proper clean; choosing the latest remaining head after the first proper yields a full zero commutator by nine earlier distinct head zeros in the degree-six band. The general clean advance comparison gives the same two-scalar Euler identity and Jacobi simple-pole contradiction. Finally all heads before the first proper clean gives \(A(C\Theta)=\ell e_s+B_1(C)C\Theta\) with \(B_1\) affine; the two actual first-clean diagonal cases give the same first-five or all-six quadratic \(L_7/T\) fits, and the genuine reflected budgets contradict the first two head diagonals. These transfers use only the actual class constancy, primitive bands, fixed ratios, single-head supports and quotient degrees verified here, not an affine or coprime denominator premise. Thus the entire claimed quintic nonzero-remainder cell is impossible.

For lower-degree \(T\), (1) with \(\zeta\ne0\) requires \(\deg P=3\) (and hence \(r\) genuinely affine), and the general clean advance comparison still gives \(T\mid U-\ell G\) but its quotient can have degree larger than two. Selected common-root heads still have the precise shadows in §4, hence the old late-head determinant excludes such a selected head after the second proper clean. These are necessary restrictions only; the remaining lower-degree or zero-remainder affine-fifth cases are not claimed closed. No new unrestricted stage bound is asserted.

## Replay

The single pinned parent contains the exact fixed arithmetic and physical deductions used after the new general shadow and comparison. This extension adds only mathematical factor, rank and physical trace arguments; no new duplicate arithmetic is needed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
