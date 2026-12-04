# The only possible inactive shared root is the origin

**Theorem.** In the real nineteen-stage ERK12 late-surplus, full-spread, one-adjoint-escape chart with head lengths \((2,3)\), an inactive root shared by the affine marker and \(F(X)=XD_5(X)\) must equal zero. This excludes the midpoint and all four conjugate interior roots of \(66X^4-132X^3+84X^2-18X+1\). It does not exclude the shared origin, the coprime case, an active shared root, or all nineteen-stage methods.

The [inactive-root theorem](../erk12-late-surplus-two-three-shared-clean-pools/README.md#2-inactivity-still-leaves-exactly-two-surplus-rows) gives the decisive extra datum: on a clean at the shared root \(\xi\) the actual forward head is **zero**. The root is not one of the four late measured labels; it occurs among the seven distinct early clean labels. Five are already known: \(0,2t,zt,rt,xt\), with \(t=c_3\ne0,\ z=c_6/t,\ r=c_8/t,\ x=c_{10}/t\). We test old labels using their actual readings and new labels using the moment of the one missing quadrature node.

## Old labels: use the true early readings

The nonzero calibration factor between normalized and monic heads does not affect the question whether a reading is zero. The heads at \(2t\) and \(zt\) are proportional to \(-4/3\) and \(-z^3(3z^2-15z+20)/12\), respectively. Both are nonzero since \(z\ne0\) and \(3z^2-15z+20\) has negative discriminant. Thus a nonzero inactive root is distinct from both anchors.

Write \(T=1/t\) and \(Y=\xi T\). If \(\xi=rt\) or \(xt\), the [original scalar fit](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md) gives
\[
 W_Y=-\frac{JE(Y)}{D_{\rm fit}(Y)},\qquad
 E(X)\coloneqq(X-r)(X-1)X(X-2)(X-z).                               \tag{1}
\]
Here \(J\) integrates from zero with \(z,r\) held fixed and \(D_{\rm fit}(r)D_{\rm fit}(x)\ne0\). In particular \(JE(Y)=0\), including at a pole of the affine marker. We have not evaluated the continued scalar head \(F/(X-\xi)\) at this pole.

Use the original equations \(f_r,A_2,Z_q,R_3\) and the necessary bivariate \(N(z,t)=0\) of [the inlet elimination](../erk12-late-surplus-two-three-unmarked-shared-complete/README.md). Put \(P_z=3z^2-15z+20,\ P_*(X)=D_5(X)/(X-\xi)\). The independent marker equation, now with both calibration denominators nonzero, is
\[
 S_*(z,t)\coloneqq\frac{z^2P_z P_*(2t)-8P_*(zt)}{z-2}=0 .          \tag{2}
\]
For this old-label test, express each polynomial in \(T\) by clearing its degree in \(t\). If \(r=\xi T\), eliminate \(z\) from (2) separately against \(JE(\xi T),R_3(z,\xi T,1/T),T^{125}N(z,1/T)\), clearing negative powers of \(T\). If \(x=\xi T\), first eliminate \(r\) in the four pairs
\[
 (f_r,JE),\quad(A_2,JE),\quad(Z_q,JE),\quad(f_r,A_2).                 \tag{3}
\]
Then eliminate \(z\) as before, retaining \(T^{125}N(z,1/T)\) as the last input. The exact good-place verification is given below.

## A new early label: remove its Lobatto mass before forming the moment line

Suppose the inactive shared root occurs at stage 11 or 12, and denote the other new early clean clock by \(k\). Let
\[
 B(X)\coloneqq X(X-2t)(X-zt)(X-rt)(X-xt),\qquad
 P_\xi(X)\coloneqq F(X)/(X-\xi).                                      \tag{4}
\]
Write \(P\) for the actual seven-label primary interpolant, with the affine marker monic. At the six nonshared labels it agrees with \(P_\xi\), while \(P(\xi)=0\), \(P_\xi(\xi)=F'(\xi)\ne0\). Consequently
\[
 P(X)=P_\xi(X)-\frac{F'(\xi)}{B(\xi)(\xi-k)}B(X)(X-k).                \tag{5}
\]
All the divisors here are nonzero by the seven-label census, for either physical order of \(\xi,k\).

Let \(m_j(Q)\coloneqq\int_0^1(1-X)^jQ(X)\,dX\), and let \(\omega_\xi\) be the fixed seven-node Lobatto weight at \(\xi\). For \(2\le j\le5\), Lobatto exactness gives
\(m_j(P_\xi)=\omega_\xi F'(\xi)(1-\xi)^j\): the integrand vanishes at every other fixed nonterminal node and at 1. In particular \(\omega_\xi=m_2(P_\xi)/[F'(\xi)(1-\xi)^2]\) belongs to the coefficient field and can be computed there without a table.

Use the corrected moments
\[
 s_j\coloneqq m_j(B)-\omega_\xi B(\xi)(1-\xi)^j,\qquad 2\le j\le6.     \tag{6}
\]
Inserting (5) shows that \(m_j(P)\) equals the same nonzero scalar times \((1-k)s_j-s_{j+1}\) for \(2\le j\le5\). Thus the nonzero [primary Hermite vector](../erk12-late-surplus-two-three-primary-clock-recovery/README.md) places the point \((1,d,d^2,d^3)\) on the line of the two scaled rows \((s_2,s_3/3,s_4/8,s_5/20)\) and \((s_3,s_4/3,s_5/8,s_6/20)\), where \(d=1-u\). The pivot-free [three-by-three determinant](../erk12-late-surplus-two-three-unmarked-shared-complete/README.md#a-sixth-clean-abscissa-would-force-a-line-to-meet-a-cubic) formed from their minors must vanish. Denote it by \(D\). This time (6), not an uncorrected hull and not a value assigned by continuity, is essential.

For \(q=A_2,Z_q\), eliminate \(x\) between \(q,D\), then \(r\) between that resultant and \(f_r\), and finally \(z\) against (2). **Do not divide by any new factor**, even if one appears in a modular projection.

## Why the finite-field arithmetic excludes characteristic-zero solutions

Use \(p=109\) and \(\xi=55\) at the midpoint, or the simple residue \(\xi=71\) in the irreducible quartic coefficient field. The latter covers all four conjugates. In either field \(F'(\xi)(1-\xi)\) is a unit at that place; the remaining denominators in the modified moment coefficients are factorials of integers below 109. The [full marker guard](../erk12-late-surplus-two-three-no-new-clean-shared-half-or-double/README.md#3-certified-reduction-in-characteristic-zero) has exact upper degree 984 and exact valuation 45 in \(t\). Its two endpoint coefficients are units at both places, as checked in the [shared-guard replay](../erk12-late-surplus-two-three-shared-half-double-complete/check.py). Since \(t\ne0\), any actual \(t\) and \(T=1/t\) are both integral units at an extension of the place.

The eliminated-variable degrees at the inner resultant steps are retained: in the old \(x\) case the degrees in \(r\) of \(f_r,A_2,Z_q,JE\) are \(4,4,3,1\). In the new-label case the \(x\)-degrees of \(A_2,Z_q,D\) are \(2,3,6\); the two resulting \(r\)-degrees are 36 and the \(r\)-degree of \(f_r\) is 4. These are also upper bounds in characteristic zero by inspection of the formulas. To cover all outer degree losses, the replay uses fixed-degree Sylvester resultants in \(z\): \(S_*\) has degree 3, and a reduced second input of degree \(e\) below its declared bound \(E\) receives the factor \(\operatorname{lc}_z(S_*)^{E-e}\). The declared bounds in the three cases are respectively \((1,34,149)\), \((8,12,8,48,149)\), and \((384,336,149)\). They follow from the original degrees and the bihomogeneity of the resultant. The leader is coprime to the projection with \(N\) in each row; the checker also takes the gcd of the **padded** results directly.

| location of \(\xi\) | variable | ordinary projection degrees after reduction | gcd after padding |
|---|---|---|---|
| \(rt\) | \(T\) | \(22,202,935\) | \(T^{11}\) |
| \(xt\) | \(T\) | \(116,126,98,268,935\) | \(T^{38}\) |
| either new clean | \(t\) | \(1872,2106,765\) | \(t^{36}\) |

Both coefficient fields give exactly this table. None of its gcds can vanish at an integral unit. This contradicts every possible location of a nonzero inactive shared root. Only the origin remains; no conclusion about an active shared root follows from a zero-reading argument.

The replay uses exact polynomial arithmetic, not floating point or Lean. Run `python3 check.py` and compare with `check.expected.txt`.
