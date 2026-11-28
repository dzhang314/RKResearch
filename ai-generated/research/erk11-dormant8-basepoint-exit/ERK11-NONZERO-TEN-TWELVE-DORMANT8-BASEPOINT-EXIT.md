# Dormant 8 sharing active 9: the primitive second-pool vector has no basepoint

**Scope.** Use the ordered-field, all-live, seventeen-stage ordinary ERK11 equality chart with two half-clock carriers, both new boundaries, ten nonzero-first-pool labels, twelve active noncarrier rows and two full plateau pairs. The sole dormant noncarrier is physical 8 at clock \(s\) shared with actual active 9. This excludes every **all-zero evaluation of the five primitive \(Q\)-cofactor coordinates** in this actual topology. It does not assume that one temporal cofactor is already live. Combined with the [complete simultaneous temporal content exit](../erk11-dormant8-simultaneous-temporal-exit/ERK11-NONZERO-TEN-TWELVE-DORMANT8-SIMULTANEOUS-TEMPORAL-EXIT.md), an actual cofactor is now always live. Remaining regular finite widths are not excluded, and no unrestricted stage bound changes.

## 1. Width equations before any true shape inversion

Use the exact primitive cofactor vector \(q=(q_0,\ldots,q_4)\) of the [measured width atlas](../erk11-dormant8-regular-finite/ERK11-NONZERO-TEN-TWELVE-DORMANT8-REGULAR-FINITE.md). Its corrected three-row moment block uses the actual \(\rho=b_8\omega(s)\) and \(D_8=[L_8,R_8]=1/b_8\) from physical 8. The formal vector \(q\) is polynomial in the two widths: no proportionality to an actual profile is invoked on a basepoint. In particular the argument does not invert any of its coordinates, a fixed moment matrix or a temporal cofactor.

Take \(A\) and \(B\) to be the live-deflated versions of \(q_0\) and \(\sum_i q_i\), respectively. Use the same width and live slope/port guards from that atlas. Write \(U_1,\ldots,U_4\) for the respective live-deflated \(q_1,\ldots,q_4\). An all-zero primitive vector forces every one of these polynomials to vanish, because all removed factors are nonzero **at the actual width**, not assumed nonzero in any residue. Their exact first eliminant is
\[
 \deg_a\operatorname{Res}_b(A,B)=605,\qquad
 1^{12},\ 4,\ 4^2,\ 8^{25},\ 12^2,\ 36,\ 57,\ 264
\]
for the degree and multiplicity of its irreducible factors. The degree-one factor is \(a\), forbidden. \(A,B\) are primitive in \(b\), of bidegree \((19,16),(18,17)\). The proof uses the full exact projection, including potential losses of leading \(b\)-degree.

## 2. The two quartics, the small guard fields and the large spurious factor

The two degree-four factors are distinct and named by their multiplicities. For degree four/multiplicity one, the **true** anchor degree over that exact \(a\)-field drops from 16 to 15. The replay computes that drop exactly before reduction; the reduced degree 15 at the selected place is therefore full, not an omitted leading case. For the two other small fields perform the indicated saturation over the exact \(a\)-field by a true nonzero guard.

| Factor degree / multiplicity | Exact saturation | Full simple \(a\)-place / derivative | True retained \(b\)-degree of anchor | Complete check |
|---|---|---|---:|---|
| \(4/1\) | none; exact degree drop | \((p,a)=(23,4)\) / 18 | 15 | whole gcd of \(A,B,U_1,\ldots,U_4\) is 1 |
| \(8/25\) | five successive linear factors of \(H\) | \((17,8)\) / 16 | 11 | same whole gcd 1 |
| \(12/2\) | one linear factor of \(z_D\) | \((23,8)\) / 20 | 15 | same whole gcd 1 |
| \(4/2\) | none | \((19,16)\) / 14 | 16 | \(A,B\) sole residue \(b=0\); \(U_1=17\) |
| \(264/1\) | none | \((17,3)\) / 7 | 16 | \(A,B\) sole residue \(b=14\); \(U_1=0,U_2=3\) |

The whole gcd in the last two rows is computed after adding the displayed additional needed coordinates. At each place the anchor has its **exact** retained \(b\)-degree and hence a unit leading coefficient. Every \(b\)-root of an actual candidate is integral at that place and enters the checked whole residue system. This makes the contradiction valid for the entire exact irreducible field. In particular, the \(b=0\bmod19\) row is excluded by its additional polynomial equation, not by mistaking that residue for an actual forbidden \(b\).

## 3. The final two fields force actual slope losses

For degree 36, let \(L\) be the true second left slope \([D_a,R_{11}^\circ]\) with its live mixed guard factors removed, of bidegree \((10,7)\). The exact auxiliary resultant \(\operatorname{Res}_b(A,L)\), of degree 286, is divisible by the degree-36 factor. At its simple place \((p,a,b)=(43,26,5)\) the \(a\)-derivative is 8. The two complete residue gcds \(\gcd(A,B)\) and \(\gcd(A,L)\) both equal \(b-5\), and the full anchor has derivative 35 there. Both leading coefficients in the exact auxiliary resultant are units at that place, so its exact vanishing gives some affine common root of \(A,L\), not just a shared infinity root. It and every actual candidate of \(A,B\) reduce to the same simple root of \(A\). Uniqueness of the simple root in that disk identifies the actual width with the exact auxiliary one, forcing true \([D_a,R_{11}^\circ]=0\), contrary to the two live left slopes. No inference of an exact vanished slope is made from a residue alone.

For degree 57, the factor is exactly the same monic polynomial as in the [excluded original right initial-slope field](../erk11-dormant8-right-initial-exit/ERK11-NONZERO-TEN-TWELVE-DORMANT8-RIGHT-INITIAL-EXIT.md). Reconstruct its old exact \(b=n(a)/d_0(a)\) by the primitive polynomial remainder sequence. In the exact degree-57 field, homogeneous substitution verifies all three true right initial-loss equations as well as **both** \(A,B\). At the complete place \((p,a,b)=(19,10,3)\) the \(a\)-derivative is 9, the full-degree anchor \(A\) has derivative 2 at 3, and the sole whole \(A,B\) residue root is \(b=3\). The exact prior ratio has unit denominator there (residue 6) and reduces to that root, so the same simple-root uniqueness identifies every true width with the previous exact right-loss ratio. Both right initial slopes vanish, impossible.

This covers every projected factor. Thus the primitive polynomial vector is nonzero at every actual width. Both temporal contents cannot vanish simultaneously by the separate ordinary quadratic argument; at least one actual temporal cofactor now measures the true second pool. Both actual endpoint readings are live by their independent complete exits. This justifies using the irreducible first-pool equation and the ordinary width marks on the entire remaining width family, without borrowing a shape normalization on the former basepoints.

Replay **python3 -B replay_erk11_dormant8_basepoint_exit.py** using python-flint 0.9.0. The deterministic standalone calculation uses no coefficient checkpoint or added large resultant. The recorded exact run took 12.05 seconds. The adjacent portable Lean, checked on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1, checks unit factor removal and the two decisive additional-coordinate residues. Actual grade payments and the exact algebraic width-place transfers remain mathematical.
