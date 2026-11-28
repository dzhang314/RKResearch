# Dormant physical 8: exclusion of the regular zero derivative-cross slice

**Scope.** This is an ordered-field exclusion inside the 17-row ordinary ERK11 equality problem, all output weights live, maximal half-clock two-carrier branch, both seventh boundaries genuine, unequal nonendpoint widths, \(q=10,\ n=12\), both full active plateau pairs. Dormant physical row 8 has the same clock \(s\) as active physical row 9; physical row 10 has the different active clock \(z\). Reflection gives the corresponding dormant-10 chart. The established regular atlas is used: both actual old initial slopes live, both endpoint reads of the ordinary quintic cofactor \(Q\) live, its primitive vector nonzero, and at least one temporal content live. Here \(z\notin\{0,1\}\) by the separate outer-endpoint packet. No claim is made for other chronologies, derivative-cross-live widths, or a stage bound.

## Which determinant is zero and what it does not assume

Use the immutable definitions of the regular finite atlas:
\[
 W=X^2(X-a)^2,\quad V=(1-X)^2(X-d)^2,\quad d=1-b,
 \quad \mathscr P=JW,\quad\mathscr Q=\bar J V .
\]
Write \(H=\langle\mathscr P,V\rangle,\ S=\langle XW,\mathscr Q\rangle,\ J_0=\langle\mathscr P,\mathscr Q\rangle\), with the paid coefficient integral, and \(s=S/H,\ z=z_N/z_D\) as in that atlas. Let \(\ell_t,r_t\) be the physical endpoint-constrained evaluation rows for the degree-four inverse moment bridge, and let \(D_0,D_a,E_0,E_d\) denote their derivative rows at the indicated plateau reads. The normalizing bracket is \(210N\), the fixed inverse matrix displayed in the replay. The width-only determinant under test is
\[
 \det\begin{pmatrix}
 [D_0,E_0]&[D_0,E_d]\\
 [D_a,E_0]&[D_a,E_d]
 \end{pmatrix}.
\]
After dividing only by already live mixed locks, its primitive polynomial \(K(a,b)\) has bidegree \((3,3)\). This determinant is not the actual initial slope against a calibrated physical row. In particular, \(K=0\) does not by itself violate either old initial slope. Nor is the determinant inverted in any of the two measured ordinary comparison formulas used below.

From the regular finite atlas, both actual endpoint reads and the primitive width vector are live, and at least one physical temporal cofactor survives, so the width polynomial \(\Pi_{98,84}\) must vanish. This remains a true necessity on \(K=0\): the atlas did not divide by the derivative-cross determinant. Likewise \(\eta=-[L_7,r_s]/[L_7,r_d]\), \(R_8=r_s+\eta r_d\), \(D_8=1/b_8\) and
\[
 \rho=b_8\,s(1-s)(s-a)(s-d)
\]
are the **actual dormant-8** mass computation, not quantities transferred from the distinct dormant-9 chart. The denominator of \(\eta\) was earned from the two physical reciprocal rows with the shared clock and the positive rational \(WV\) Gram. On this regular topology both genuine signed ordinary comparison equations remain necessary even if \(K=0\).

## Exact projection and all fibers

Taking primitive rational coefficients and then integer lifts for the resultant, the replay reconstructs \(\operatorname{Res}_b(K,\Pi)\) by 46 good primes with a 2761-bit modulus, against the coefficient bound 2749 bits. It checks the attained integer degree 546 against the a priori bound 546 and independently compares one surviving modular resultant. Its complete irreducible degree/multiplicity ledger is
\[
 (1,9),\ (3,2),\ (3,3),\
 (12,3),\ (12,3),\ (12,7),\ (15,3),\ (321,1).
\]
The linear factor is \(a\), not an eligible nonendpoint plateau width. Each smaller field is dealt with as follows. The degree-two first fiber of the multiplicity-two cubic is computed *exactly before reduction*; this is a genuine leading drop and not a lost degree under reduction. For the other cubic, division in the exact width field removes one \(b\) factor then the whole degree-two \(z_D-z_N\) factor. The surviving quotient is a unit; both removed factors are forbidden by the actual width and the outer-endpoint exit.

For each remaining small factor the specified division is exact in its width field. A residue witness at its simple \(a\) root verifies full degrees for the surviving two polynomials in \(b\) and unit gcd. Thus the claim is over the entire corresponding characteristic-zero field, not that an unknown real width is reduced modulo a chosen prime.

| Exact width factor | Removed from \(K\) first | Simple place \((p,a,F'(a))\) | Surviving \(b\)-degrees vs. \(\Pi\) |
|--|--|--|--|
| cubic, multiplicity 2 | none, exact leading drop | \((23,10,5)\) | \(2,82\) |
| degree 12, next monic coefficient \(-1244/275\) | \(J_0\) once | \((37,7,30)\) | \(2,84\) |
| degree 12, next monic coefficient \(-1442/275\) | \(S\) once | \((29,19,6)\) | \(2,84\) |
| degree 15 | \(S-aH\) once | \((17,6,6)\) | \(2,84\) |
| degree 12, multiplicity 7 | \(z_D\) once | \((17,12,12)\) | \(2,80\) |

The calibrated guards justify exactly these divisions: \(J_0\ne0,\ z_D\ne0,\ H\ne0,\ s\notin\{0,a\}\). No division by one of the two ordinary comparison numerators is made.

For the final degree-321 width field there is a full, simple place at \(p=29,\ a=28,\ b=8\). Both width polynomials keep their exact \(b\) degrees, their full residue gcd is \(b-8\), and the \(a\)- and \(K\)-in-\(b\) derivatives at the place are respectively \(19,10\). Here is why it suffices even if the original candidate was at a different embedding. Complete into the simple \(a\)-place. Any common \(b\) is integral at that place because the leading coefficient of the degree-three anchor is a unit after the recorded local normalization. Its residue must lie in the full common gcd just computed, hence is \(8\) even in the algebraic residue extension. The simple root lifts uniquely. Evaluation of the true primitive shape there gives \(Q=(13,25,8,23,25)\); the checked physical mass is \(\rho=22\). The two ordinary residuals are respectively \(8,21\), and all denominators used in those residuals are units. Thus no simultaneous characteristic-zero root in this field satisfies the actual ordinary equations. This last argument does not need a converse reconstruction of an ERK tableau from the cofactor.

All reduced-volume replays are exact. The comparison to ordered fields is via the genuine previous paid physical width atlas (including its positive rational moment matrix), not numerical tests of real widths.

## Replay and formal scope

With Python and python-flint 0.9.0, run **python3 -B replay_erk11_dormant8_derivative_cross_exit.py** from this packet. The companion Lean file checks the last-place unit and ordinary arithmetic independently of the Python exact algebra. It was checked sequentially with Lean 4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1. The CRT/factor/localization and physical paid bridge are mathematical/exact-computation findings, not a full Lean ERK theorem.
