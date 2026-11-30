# A genuine ordinary hole at physical five is incompatible with the actual quiet eighth

Consider the ten-stage strict order-eight SDIRK one-dirty-first, nine-distinct nonfirst, eight-ordinary plus one reverse-live silent chart. Assume the true ordinary silence is **8**, T is genuinely quadratic, S is a genuine combination of the shifted Legendre cubic and quartic, and physical **5** is an ordinary common S,T root. Neither real literal head admits such a tableau. The elimination is characteristic zero. It does **not** require that the root be simple in T or that no further common root exist. No ratio of original terminal weights and no unweighted nodal derivative law are used. The unconditional real stage interval stays **10–11**.

## Mark the actual hole, not its continued amplitude

Let X=c/γ, t=1/γ−1, U=t+1, s=c₄/γ, Y=c₅/γ. The first two nonfirst pegs are A=2+v, with v²=2, and B=2−v on a star or B=3+2v on an arithmetic head. Their actual amplitudes hA=(A−1)/2 and hB=(B−1−m)/2, m=0 or (1+3v)/2, are nonzero. The [ordinary signed cardinal identity](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-cubic-silent8-closed/README.md#signed-low-degree-cofactor-valid-at-shared-roots) makes the actual **h₅=0**, since b₅ and the derivative at an honestly distinct ordinary clock are nonzero. This does not evaluate a canceled rational function at its pole.

Let C,L₄ be the normalized monic cubic and quartic, and write (with argument X)
$$
 q=(L₄(Y)C-C(Y)L₄)/(X-Y).
$$
The adjacent resultant of C,L₄ is exactly 27 U¹²/274400000. Since U≠0 and both coefficients of S are genuinely nonzero, L₄(Y) and C(Y) cannot vanish. The displayed cubic is therefore the actual S/(X−Y) up to a nonzero scale. With the same scale let l=T/(X−Y); it is affine, uniquely fixed at A,B by q(A)/hA, q(B)/hB. Thus q(i)=l(i)hᵢ at every stage with normalized i≠Y, **even if both sides vanish there**. No condition on l(Y) or Res(q,l) is required. The fourth read gives the necessary quadratic in s
$$
 F=(H₄(s)l(s)-q(s))/((s-A)(s-B)).
$$
Its two divisions are original polynomial identities and the two physical spacings are nonzero.

The two true [forward fifth tap equations](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-arithmetic-fifth-cross-zero/README.md) are Eν(h₅−H₄(Y))+E₃Pν=0 with E₃=(Y−A)(Y−B)(Y−s). The reduction is still valid at a shared root: the three paid nonfirst columns h,Xh,L₄ are independent, since a dependence would give a polynomial relation (a+bX)S+dT L₄ on nine distinct clocks, hence identically, and the degree-six term forces d=0, then a=b=0. The actual fourth Legendre pivot D cannot vanish. A vanishing D would force both calibrated fourth residuals R_A,R_τ to vanish; they are 1/4,1/4 on a star, and their original resultant in s is a nonzero constant in Q(v) on the arithmetic head. The replay checks this directly. Thus the true fifth compatibility Q(Y,s,t) also vanishes (D Q=P_A Eτ−Pτ E_A after the common scale). At the actual zero fifth write
$$
 z_A=E₃P_A-E_AH₄(Y),\qquad z_τ=E₃P_τ-E_τH₄(Y).
$$
Require z_A=z_τ=0, never h₅=q(Y)/l(Y). All four head equations are independent of the unknown terminal weights.

## Terminal projection and transfer without degree loss

Use the [genuine repeated-gap law](../sdirk-eight-silent-eighth-entire-arithmetic-closed/TERMINAL-WEIGHT-ERRATUM.md). With u the true terminal gap, φ=u³−4u²−u+2=0 and 2h(t−u)=(1+2u−u²)h(t). Both terminal clocks differ from Y. Consequently
$$
 H=\operatorname{Res}_u(φ,\ 2q(t-u)l(t)-(1+2u-u²)q(t)l(t-u))=0.
$$
This cross multiplication is necessary even if q and l share a root elsewhere. In Q(v)[Y,t] form the original fixed-grade rows
$$
 P=\operatorname{Res}_s(Q,F),\quad
 J=\operatorname{Res}_s(z_A,Q),\quad
 R=\operatorname{Res}_s(z_A,z_τ)/L₄(Y)^2 .
$$
Both exact L₄(Y) divisions are multiplied back before reduction and paid above. The respective (Y,t)-grades are P=(10,20), J=(12,20) on star or (13,20) on arithmetic, R=(15,16), H=(18,39). A finite common fourth is a zero of each original determinant even if a leading coefficient drops at that fifth.

Now B(t)=Res_Y(P,R) has degree ≤10·16+15·20=460. At both places 65537,65521 **and both v signs**, the true input Y-grades survive and its actual degree is exactly 460, so its characteristic-zero leading coefficient is a unit. Thus a hypothetical height is integral at each chosen extension of the place. No integrality of the fourth, the fifth, an amplitude or an unspecified tableau coefficient is assumed. The exact Companion X(t)=Res_Y(P,H) reduces to degree 606 on star or 615 on arithmetic, and Y₁(t)=Res_Y(J,H) to degree 828 or 849. No top-degree assertion is needed for the companions: their actual resultant input grades (10,18) or (12/13,18) survive at the place. B and X alone are already coprime in every residue; the code also checks X and Y₁ are coprime. A finite integral common height would reduce to a common residue root, impossible. The two star literal signs give identical coefficient arrays, verified rather than presumed.

With python-flint 0.9.0 and SymPy run `python -Bu certify.py` and `python -Bu direct.py`. The control directly constructs, in 684 sample triples per literal at 12289, the two Vandermonde predecessor sums evaluated at h₅=0 and their slopes from the trial h₅=1. It checks the fourth law, the actual reduced polynomial pair, the cubic-gap norm and the genuine compatibility determinant; it independently evaluates the whole primary height polynomial at 462 scalar determinant values per orientation. `stock.py LEAN EMPTY_DIRECTORY` verifies the public Init-only module and a separate consumer. Its six bounded-bit-lane Bézout gates encode the full coefficients of the primary modulus and its genuine amplitude remainder. These check the arithmetic, not a formalized tableau-to-polynomial reduction.
