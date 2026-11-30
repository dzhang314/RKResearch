# Four nonzero-weight clocks cannot attain eight-stage strict SDIRK7

A strict eight-stage SDIRK tableau with nonzero common diagonal and ordinary order at least seven must have **at least five distinct clocks among its nonzero-weight stages**. This is a characteristic-zero obstruction, so applies in particular over the reals. It rules out four zero weights (the largest allowed mask), including a ghost at physical stage six. It does not rely on sign, clock position, or distinctness of all eight physical positions. “Clock among nonzero-weight stages” counts a label if it appears on any stage with nonzero weight, before aggregating weights at repeated labels.

## 1. Two literal rear reads of the nodal polynomial

Let \(B=A/\gamma\), \(z=1/\gamma\ne0\), \(x=B{\bf1}\), and use one-based physical indices. As in the [two-ended proof](../strict-sdirk7-eight-real-visible-ghost/README.md), the exact quadrature is
\[
\mathcal I_z(X^k)=z^k/(k+1),\quad 0\le k\le 6 .
\]
Fewer than four nonzero-weight clocks are impossible even over characteristic zero: a nonzero monic nodal polynomial of degree at most three would pair to zero with every polynomial of degree at most three, contrary to the nonsingular cubic uniform Gram. With exactly four such clocks, their monic nodal quartet belongs to the two-dimensional degree-four orthogonal complement of degree two. A basis is
\[
 L_3(X)=20X^3-30zX^2+12z^2X-z^3,\qquad
 L_4(X)=70X^4-140zX^3+90z^2X^2-20z^3X+z^4 .
\]
Both leading coefficients are nonzero; pairing with degree two by the moment identity checks the basis directly.

Physical weights \(b_7,b_8\) are nonzero, \(x_8=z-1\), and \(v=x_8-x_7\ne0\). Thus the quartet contains those two literal clocks, forcing the \(2\times2\) Legendre determinant to vanish. Set
\[
D(z,s)=\frac{L_4(z-1-s)L_3(z-1)-L_3(z-1-s)L_4(z-1)}{s}.
\]
This is a polynomial because the numerator has zero constant in \(s\); the actual evaluation \(D(z,v)=0\) cancels only \(v\ne0\).

When \(b_6\ne0\), the true reflected last-three chart of the earlier proof has third spacing \(w=2-v\) in phase Z, or \(w=2v\) in phase A, with \(w\ne0,v\). This third clock is also a root of the nodal quartet, so in addition
\[
 D_2(z,v)=\frac{D(z,v)-D(z,w)}{v-w}=0 .
\]
Again this quotient is an explicit polynomial and the actual guard was earned on the literal block, not presumed globally. When \(b_6=0\), the [terminal-ghost calculation](../strict-sdirk7-eight-real-hidden-head/README.md#2-exact-rear-branch-when-weight-six-is-zero) instead gives \(j(v)=v^3-4v^2-v+2=0\). In this case do **not** require \(x_6\) to be a root of the quartet. The two equations in \(v\) are \(j,D\).

The degree-three coefficient of \(D(z,v)\) is \(70(z-2)(z^2-10z+10)\). In particular a quotient that discarded all its zeros would lose actual finite candidates. That case is accounted for below.

## 2. All projection factors, with low-degree guard retention

For rear Z or A compute the full exact \(\mathrm{Res}_v(D,D_2)\); for rear G compute \(\mathrm{Res}_v(j,D)\). Every putative solution has \(z\) in one of the resulting irreducible characteristic-zero polynomial factors. The code recomputes the exact factorization, including multiplicities. In Z and A the degree-one factor is \(z-2\), the degree-two factor is \(z^2-10z+10\), and the respective large factors have degree 9 and 16. In G there is a degree-18 factor. All polynomial coefficients are printed by the replay.

On each \(z\)-factor \(f\), reduce the \(v\)-coefficients of the **first** equation modulo \(f\) before deciding its degree. In particular at degrees one and two the exact \(v\)-degree is 2, not 3; no leading-zero chart is removed. The residue factorization, preservation of both the \(z\)-degree and the first equation's exact \(v\)-degree, and the following inventories are checked:

| Rear | Exact \(z\)-factor degree/multiplicity | Prime | Residue pairs (degree of \(z\) factor, degree of common \(v\) polynomial) |
| --- | --- | --- | --- |
| Z | 1 / 1 | 11 | \((1,0)\) |
| Z | 2 / 1 | 13 | \((2,0)\) |
| Z | 9 / 2 | 71 | \((2,2),(7,2)\) |
| A | 1 / 1 | 11 | \((1,0)\) |
| A | 2 / 2 | 13 | \((2,1)\) |
| A | 16 / 1 | 11 | four copies of \((4,1)\) |
| G | 18 / 1 | 13 | \((3,1),(6,1),(9,1)\) |

For the two quadratic \(v\) components the code checks the quadratic character of the discriminant in each \(z\)-field and forms the quadratic extension (both discriminants are nonsquares at the selected prime). Thus both geometric \(v\) choices are included by conjugacy. The other surviving components have exact modular linear \(v\) identities, not a coincidence of projected intervals.

At each remaining modular fiber apply the phase-specific **unchanged** shared crossing equations \(Q=P=0\) from the earlier visible-ghost proof. The front profile can be either Z or A, with no restriction on \(u\) except that already imposed by the genuine phase; the modular test actually includes all its possible roots. Use \(K_{\rm G}(Y)=(Y-1)(Y-1-v)\) in the ghost rear. For front Z the two crossing polynomials are constant in \(u\), and at least one is nonzero on every tested fiber. For front A their exact displayed \(u\)-degrees are preserved, and they are coprime. No division by \(T\) is made; the computed crossing equation is the pivot-free one from the four actual pairings.

### Why this is exact in characteristic zero

For each projection factor, work over \(O=\mathbb Z_{(p)}\) at its selected prime. The degree check makes \(f\) monic up to a unit. The leading coefficient of the reduced first \(v\) equation is a unit in \(O[z]/(f)\): its multiplication matrix is invertible modulo \(p\), so its determinant is a unit in \(O\). Make that \(v\) equation monic. The two imposed equations now define a finite free \(O\)-algebra \(R_0\) of rank \((\deg f)(\deg_v D_{\rm first})\), with no selected \(z\) or \(v\) factor dropped. Every actual characteristic-zero solution induces an evaluation of the resulting rational algebra, irrespective of the integrality of its own coordinates.

Inside \(R_0\), add the second \(v\) equation and one of these sets of constraints:
- front Z: the pair \(Q,P\);
- front A: the fixed-size \(u\)-Sylvester determinant of \(Q,P\).

Both model polynomials were cleared only by nonzero rational constants and globally divisible \(z\)-powers; exact \(z=0\) is already forbidden. Every actual solution kills the added elements. Modulo \(p\), any proper ideal containing the added elements would lie in a maximal ideal, yielding a geometric point of the finite algebra. The component/gcd tests above rule out every such point. In A preservation of both degrees ensures the checked coprimeness is nonvanishing of the **same** fixed-size Sylvester determinant. Thus multiplication by the list of added elements is a surjective linear map \(R_0^k\to R_0\) modulo \(p\). In an integral basis it has a full-size minor that is a unit at \(p\), hence the map is surjective over the rationals as well. In particular the ideal contains one there, and no actual evaluation can kill all the required elements. This proof does not extrapolate from an empty finite-field tableau search.

## 3. Consequences and scope

The [signed midpoint bound](../strict-sdirk7-eight-stage-signs/README.md) permits at most four zero weights. Exactly four are now excluded: four physical nonzero weights give at most four clocks. For exactly three ghosts the earlier ghost rank forces \(F_3\) fully hidden. This packet forces at least five distinct active clocks, and the [clock-stable hidden plane obstruction](../strict-sdirk7-eight-real-hidden-head/README.md#4-a-clock-stable-hidden-cubic-plane-is-also-impossible) then excludes it. For exactly two ghosts with all cubic defects hidden the same latter obstruction applies directly by the actual first-two coordinate plane.

Together with the visible-ghost packet, all remaining zero-weight candidates must have exactly one or two zero weights, \(b_1=0\), \(\kappa(u)=0\), and \(D_b g=0\) but \(D_bNg\ne0\). The entirely all-active real chart also remains open. No change to the unrestricted real interval is claimed by these packets.

## Replay

Run `python3 -B check-four-clocks.py` with Python 3 and SymPy, with the adjacent visible-ghost source present. It reconstructs the rational crossing polynomials, exact Legendre projection factors and reduced leading degrees, and checks all residue factors and fiber arithmetic. The adjacent stock Lean module checks the fraction-free rank and cubic divided-difference identities, not an assembled native HasOrder theorem.

