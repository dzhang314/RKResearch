# Adjacent terminal double excluded in scalar homogeneous ERK6

**Theorem.** Over any field of characteristic zero, a six-stage explicit Runge–Kutta tableau of formal scalar time-dependent homogeneous order at least six cannot have \(c_5=c_6\) with \(c_1,\ldots,c_5\) pairwise distinct. Here \(c=A\mathbf1\), and scalar homogeneous order refers to the weighted jet identities for \(y'=g(t)y\). This excludes exactly the adjacent terminal double among five-clock width-six tableaux. It does not resolve a nonadjacent repeat or six distinct clocks, and is not a positive-characteristic or Lean-native result.

## Reduce to a place above 23 on the regular chart

All order identities and \(c_5=c_6\) are finitely many equations in \(A,\mathbf b\) over \(\mathbb Q\). Adjoin one equation \(T\prod_{1\le i<j\le5}(c_i-c_j)=1\) to keep the clock differences nonzero. If the system has a point in a characteristic-zero field, its ideal over \(\mathbb Q\) is proper and stays proper after extension to \(\overline{\mathbb Q}\). The weak Nullstellensatz gives an algebraic point with the same clock pattern. Any further nonvanishing conditions, if imposed before this step, are retained by multiplying them into the product after clearing their stated nonzero denominators. Choose a place above 23 on the number field of the algebraic point. It suffices to contradict the identities in this valued field; no assumption that the original tableau coefficients are algebraic or 23-integral is needed.

Write the clocks as \((0,a,b,z,x,x)\). The existing characteristic-zero exclusions apply first: the singleton-clock-\(1\) note handles any clock \(1\); the V5 chart note excludes the exceptional exact terminal values \(1/2,2/3,3/4\), the singular clock geometry, the necessary zero singleton-mass degeneracies, and the zero chronological and tail pivots and sextic leading coefficient. Thus on the remaining characteristic-zero chart its sextic \(R(x,z)=0\) and its cleared centered and leading residuals are necessary. In particular \(a+b=U/D,\ ab=V/D\) with the same denominator \(D\) and numerators \(U,V\) used by the older checkers. These statements concern exact values, not their residues.

The x/z-infinity check first makes \(x,z\) integral. The finite geometry check then makes \(D\) a unit and \(a,b\) integral. The collision check makes all ten differences among \(0,a,b,z,x\) units; its centered-cube argument also makes the two pair parameters \(\mu,\nu\) integral. The pivot extension makes \(p=x+z-a\) a unit: at \(p=0\) in the residue the compatibility numerator would have to vanish since it is \(7200p\nu\); it is nonzero in each of the four unit-\(D\) residue fibers left by the pivot projection. These are all specific arithmetic facts at the selected place, not an assumed good-reduction principle.

## Pay for every remaining saturation guard

Let \(\Pi(u)=u(u-a)(u-b)(u-z)(u-x)\). In this section \(J_i=60\int_0^1\Pi(u)/(u-c_i)\,du\) at one of the five distinct clocks. All \(J_i\) are integral by the clock result. The new checker proves they are units and excludes the other cuts listed below. It uses the common \(z\)-resultant with \(R\); for each irreducible \(x\)-factor, it discards only the \(z\)-factors where \(D\) or a clock difference vanishes, never an entire \(x\)-fiber merely because one sheet fails a guard. On the remaining \(z\)-fibers the gcd of the \(z\) polynomial and both quadratic norms of the two necessary residuals is \(1\). Using the norms only as necessary conditions is enough; no presumed ordering or table reconstruction at a zero residue denominator enters the argument.

| Condition forbidden in the residue | Resultant degree | Retained \(z\)-degree sum |
|---|---:|---:|
| Leading \(z\)-coefficient \(r_6(x)=0\) | 66 | 15 |
| \(x\in\{1,1/2,2/3,3/4\}\) | 24 | 19 |
| \(z=1\) | 11 | 3 |
| \(a=1\) or \(b=1\) | 34 | 3 |
| \(J_0=0\) | 51 | 4 |
| \(J_z=0\) | 29 | 2 |
| \(J_x=0\) | 39 | 2 |
| \(J_a=0\) or \(J_b=0\) | 34 | 5 |
| Tail coefficient \(l=0\) | 62 | 1 |

For the early masses put \(L_1=60\int u(u-x)(u-z)\,du\) and \(M_1=60\int u^2(u-x)(u-z)\,du\). Then \(J_a=M_1-bL_1,\ J_b=M_1-aL_1\), so their product is the small quartic \((D M_1^2-U M_1L_1+V L_1^2)/D\). This avoids a large spurious denominator contribution in the projection.

The remaining two tail coefficients do not need separate projections. For the physical \(q_i=[v^i]720Q_z((z-x)v)\), the checked identities give \(q_0=12(z-x)J_z\) and \(q_4=(z-x)^4\), both units. The actual quadratic tail has coefficient \(\eta\) with \(k=\eta l\) and \(q_0\eta^2-d\eta+q_4=0\), where \(d\) is the integral linear combination of the \(q_i\) from the V5 argument. The latter equation makes \(\eta\) integral and then a unit. Thus \(k\) is a unit because \(l\) is.

## The contradiction is exactly the old modular saturation

Let \(\zeta=r_6z,\ \lambda=r_6^3D,\ \omega=\lambda a\). All are integral and \(\lambda\) is a unit. These give a point of the monic rank-twelve residue algebra used in the earlier mod-23 saturation: \(r_6^5R(x,\zeta/r_6)=0\) and
\[
 \omega^2-r_6^3 U\,\omega+\lambda r_6^3 V=0.
 \tag{1}
\]
The polynomial evaluations of \(U,V,D\) inside this presentation are the scaled substitution \(z=\zeta/r_6\), not divisions by a nonunit. The scaled clocks are \(Y_i=\lambda c_i\).

The two equations at the residue point are precisely those in the saved saturation, not new tests. Under this scaling \(J_i\) acquires a factor \(\lambda^4\), its polynomial divided difference a factor \(\lambda^3\), and \(p\) a factor \(\lambda\). In the saved circuit, the intermediate \(U_{\rm pair},H,W,\mathrm{de}\) scale by \(\lambda^7,\lambda^{10},\lambda^{11},\lambda^5\), respectively. The scaled \(q_i,l,k\) have factors \(\lambda^4,\lambda^5,\lambda^7\); the centered and leading polynomials therefore have factors \(\lambda^{25}\) and \(\lambda^{35}\). In particular the characteristic-zero zero equalities give both zero equalities after reduction. The guard tested by that computation is nonzero: it consists of \(\lambda,p,q_0,l,k\), the five \(J_i\), the clock differences, and \(\lambda-Y_i\), with scalar gates \(r_6\ne0\) and \(x\notin\{0,1,1/2,2/3,3/4\}\). All these were paid above. Here \(x=0\) and the origin component of \(\lambda-Y_i\) are already covered by clock separation and \(\lambda\) being a unit.

This contradicts the exact saturated elimination over \(\overline{\mathbb F}_{23}\). The local arguments were required because that elimination alone did not lift. The regular characteristic-zero chart is now excluded, and the earlier characteristic-zero degeneracy exclusions promote this to the whole adjacent-terminal-double chart.

The proof does not use a full reduction of the tableau. In particular it need not choose integral individual weights on the repeated stages or integral fifth and sixth rows: it reduces the clocks and the cleared necessary equations. The first four rows are in fact integral once the singleton masses are units, by the integral pair weights and row reconstruction, but this stronger physical fact is not required.

## Proof dependencies and exact replay

The argument reuses these steps in order:

1. [The singleton-clock-one exclusion](../ERK6-HOMOGENEOUS-ADJACENT-TERMINAL-DOUBLE-CLOCK-ONE.md) and [the finite clock chart](erk6-homogeneous-adjacent-terminal-double-finite-v5.md) reduce the problem to the regular exact chart.
2. [The saturated residue calculation](erk6-terminal-double-rank12-mod23-saturation.md) rules out a solution of the reduced equations with every guard nonzero.
3. The local arguments [rule out poles](erk6-terminal-double-padic-infinity.md), [make the geometry denominator a unit](erk6-terminal-double-padic-finite-geometry.md), and [keep the clocks distinct](erk6-terminal-double-padic-clock-collisions.md). The pivot and final guard checks complete the reduction above.

Run the whole chain from the repository root:

```sh
python -B ai-generated/research/erk6-homogeneous-adjacent-terminal-double/replay.py
```

The replay uses SymPy and NumPy and benefits from SymPy's optional FLINT backend. It verifies all eight input hashes, including the existing clock-one helper, before running. It also checks that the normalized sextic agrees with the one in the modular computation and has unit content modulo 23 when viewed as a polynomial in \(z\). No expanded resultants or copies of the helper are stored. This checks the exact arithmetic used in the written proof, not a Lean formalization.
