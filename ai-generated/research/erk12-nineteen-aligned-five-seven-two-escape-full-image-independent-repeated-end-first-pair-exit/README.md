# A genuine repeated inlet cannot host the first middle pair at rank three

**Theorem.** Retain the full ordinary-image independent fifth endpoint-marker real width-nineteen ERK12 chart. Suppose the first inlet is genuinely repeated, and the first two physical middle stages have a common clock. If the once-advanced middle pairing has rank three, this is impossible when the opposite inlet is repeated, or when the opposite inlet is fresh and the first advance of its genuine grade-four seed vanishes on its first two middle reads in the reflected orientation. If both inlets are repeated and both extremal middle pairs are present, that case is impossible with **no** rank premise.

Together with the [no-extremal-pair theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-both-repeat-no-extremal-pair-exit/README.md), this excludes all rank-three both-repeat independent-marker charts without a scalar-pool premise. In particular it closes the full both-repeat split of mixed nonuniform nonzero-pool \(L=10,11\). For mixed \(L=11\) with exactly one genuine repeated inlet, the sole possible middle pair must now be the first pair at the **fresh** end. The both-fresh split and the other mixed \(L=10,11\) cases are not eliminated here. The unrestricted real ERK12 interval remains **19–20**. Exact written proof and arithmetic replay, not native Lean.

## 1. A supported column gives a two-variable recurrence at the paired end

Use \(t\ne0\) for the first half scale, \(z\notin\{0,1,2\}\) for its genuine repeated harmonic clock in normalized coordinates, and \(\lambda\) for the common clock of physical middle sites 1 and 2. As in the [actual independent inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-general-compression-and-independent-inlet/README.md), the genuine forward grade-four prefix-zero seed has scalar model
\[
 f(X)=X H_f(X),\qquad H_f(X)=(X-t)(X-2t)(X-tz).
\]
On the middle its reads are \(f(c_i)\); the physical correction only touches the quadratic peer. The forward grade-five scalar-only hull column of the [clock-relation theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-middle-clock-recovery/README.md) has scalar model
\[
 F(X)=H_f(X)+H_f(0)D_5(X).
\]
Its original middle reads are \(H_f(c_i)\), since its endpoint contrast and quadratic corrections are supported outside the middle. In particular the genuine forward model \(f-\lambda F\) is zero at the first middle site. These support facts do not ask for either first-pair seed read to be nonzero.

The true forward and reflected grade-five zero-inlet restrictions \(U,V\) have dimension four on the five middle sites, by the [middle endpoint theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-middle-sparse-endpoint-exclusion/README.md). Select a nonzero genuine \(V\)-column supported on the first two sites (the dimension intersection is at least one). Let \(\mathbf d\ne0\) be the coefficients of its scalar model \(d(X)\) in the reflected anchored basis. Coefficient injectivity is part of the genuine inlet theorem. Use forward basis \(X^j\) and reflected basis \((1-X)^i\), \(1\le i,j\le5\); let \(B_J,B_C,B_0\) be the once-advanced, marked and ordinary anchored pairing matrices. In particular
\[
 B_J(i,j)=\frac{i!j!}{(i+j+2)!},\qquad
 D_*=\operatorname{diag}(2,3,4,5,6),\qquad
 B_C=B_JD_*,\quad B_0=D_* B_J+B_JD_* .
\]
Every indicated product of two grade-five models, with at most one extension or mark, is paid through order twelve. All original products have no outside-middle contribution because of the prefix/suffix zeros.

The supported column is clock-constant at \(\lambda\), so \(\mathbf d^{\mathsf T}(B_C-\lambda B_0)\) annihilates \(U\). Let
\[
 \ell_{f,j}=\frac{t^{j-1}(16z^j-2^j z^3(3z^2-15z+20))}{z(z-2)}
\]
be the nonzero repeat row defining the forward model hyperplane. The quotient is polynomial and the original normalization divides only by nonzero factors. With \(\eta=\mathbf d^{\mathsf T}B_J\), there is a scalar \(\mu\) such that
\[
 \eta\big((1-\lambda)D_*-\lambda T\big)=\mu\ell_f,\qquad T=B_J^{-1}D_*B_J .
\]
We use the exact anchored matrix \(T\) from the middle endpoint theorem: its \(j\)-th column for \(2\le j\le5\) is \(j e_{j-1}-(j+1)e_j\); the first is \((38,-360,1200,-1650,792)^{\mathsf T}\). Hence
\[
 (j+1)\eta_j=\lambda j\eta_{j-1}+\mu\ell_{f,j}\quad(2\le j\le5),\qquad
 \eta Q_\lambda=\mu\ell_{f,1},
\]
where \(Q_\lambda=(2-40\lambda,360\lambda,-1200\lambda,1650\lambda,-792\lambda)^{\mathsf T}\).
In particular \(\eta_j=x\,X_j+\mu\,Y_j\), with \(x=\eta_1\), \(X_j=2\lambda^{j-1}/(j+1)\) and \(Y_j=\sum_{k=2}^j\lambda^{j-k}\ell_{f,k}/(j+1)\) (empty sum at \(j=1\)). This recurrence solves for every coordinate without division by any clock or unknown. Since \(B_J\) is invertible, \((x,\mu)\ne(0,0)\).

The actual prefix-zero inputs \((C-\lambda I)f\) and \(f-\lambda F\) have their first middle read zero, because the clock there is \(\lambda\). Their strict advances vanish on both of the first two middle sites. They are grade at most five before applying the advance. Thus the true model \(\eta\) annihilates \((X-\lambda)f\) and \(f-\lambda F\). Together with its first-column recurrence this gives three linear equations in \(x,\mu\). All three \(2\times2\) row minors vanish, with no rank-two assumption. Nothing so far used the opposite type of inlet, any nonzero scalar pool, or any rank premise on the once-advanced pairing.

## 2. The three forward parameters have a single characteristic-zero half-scale field

Call the primitive integer row minors \(M_{01},M_{02},M_{12}\) (the first-column recurrence row is numbered zero in the replay). For the last minor remove its polynomial factor \(t^3 z\), earned nonzero at a genuine repeated inlet. The degree triples in \(t,z,\lambda\) are \((7,4,4),(7,4,5),(7,4,4)\) after this removal.

The genuine marker supplies
\[
 R_f(t,z)=\frac{16D_5(tz)-z^3(3z^2-15z+20)D_5(2t)}{z-2}=0 .
\]
Use each of the three pairs of row minors, take their primitive resultant in \(\lambda\), and then take its primitive resultant with \(R_f\) in \(z\). The three \(\lambda\)-projections have degrees \((60,36),(44,31),(60,36)\) in \(t,z\). The three characteristic-zero \(t\)-projections have exact degrees \(290,231,290\), and their common primitive integer gcd is \(t^{52}P_{138}(t)\), with \(P_{138}\) of degree 138. These calculations use original polynomial resultants, not saturation at unknown leading coefficients. A true \(t\) is nonzero, so \(P_{138}(t)=0\). The replay proves \(P_{138}\) irreducible by full-degree squarefree factor-degree partitions modulo 13, 23 and 61, with Rabin irreducibility checks and only common possible rational factor degrees 0 and 138.

We may therefore use the place above 29 at the simple root \(t=17\) of the full-degree reduction of \(P_{138}\). The original \(R_f(17,z)\) at that place has full degree four and its common \(z\)-gcd with all three \(\lambda\)-projections is \(z-5\). Thus every actual \(z\) is algebraic and integral at an extended place and reduces to 5. The three original normalized row minors at \(t=17,z=5\) have full degrees \(4,5,4\) in \(\lambda\) and common gcd \(\lambda-28\). Hence \(\lambda\) is algebraic and integral at a further extended place and reduces to 28. No smaller-field selection by a guessed numerical value is being made here; all characteristic-zero solutions in the unique irreducible field admit such an extension of this place.

At those residues the first-column recurrence row in \(x,\mu\) is \((8,23)\), nonzero. Thus its two characteristic-zero coefficients are not both zero. The actual nonzero row \(\eta\) can be normalized by setting \((x,\mu)\) equal to the signed cofactor pair of this row, with no division. This gives \(\eta\) over the field of \(t,z,\lambda\), integral at the place just constructed, and fixes the actual \(\mathbf d^{\mathsf T}=\eta B_J^{-1}\) up to nonzero scale. Every other row may have lower rank; the necessary vanishing checks above did not discard any such case.

## 3. Opposite repeat: rank three and actual reflected membership are incompatible

Let \(u,w\) be the corresponding half scale and normalized harmonic repeat in the reflected inlet. Write \(\ell_r=\ell(u,w)\) for its repeat hyperplane row, and \(R_r(u,w)=R_f(u,w)\). The actual reflected membership of the chosen supported \(\mathbf d\) and the rank-three pairing condition give, respectively,
\[
 K_d=\eta B_J^{-1}\ell_r^{\mathsf T}=0,\qquad
 L=\ell_f B_J^{-1}\ell_r^{\mathsf T}=0 .
\]
The second identity follows because the restriction of the invertible anchored pairing to the two four-dimensional hyperplanes has rank three exactly when its forward null vector \(B_J^{-1}\ell_r^{\mathsf T}\) belongs to the forward hyperplane. The first identity does not require rank three.

Each of \(L,K_d\) is a constant row applied to \(\ell_r^{\mathsf T}\) when the forward parameters are fixed. They have formal degree at most three in \(w\). At \(u\to+\infty\), three roots of \(R_r\) are \(O(u^{-5/3})\), and the fourth is \(4+O(u^{-1})\), as proved with the original quartic in the no-extremal-pair theorem and rechecked here. On the first three roots, each component of \(\ell_r\) is \(O(u^{2/3})\) at worst. On the fourth it is \(O(u^3)\) at worst: its only \(u^4\) component is \(-80u^4w^2(w-4)\). The replay checks the exact exponent bounds using the coefficient lists. Since the quartic's leading \(w\)-coefficient has degree five in \(u\), the product formula for the \(w\)-resultant makes both characteristic-zero projections \(\operatorname{Res}_w(R_r,L)\) and \(\operatorname{Res}_w(R_r,K_d)\) have degree at most \(5\cdot3+3(2/3)+3=20\).

At the good place in §2 both original rows retain full formal \(w\)-degree three, \(R_r\) retains degree four, and the two reduced \(u\)-resultants have degree 20 and gcd one. Their leading coefficients are therefore units at this place in characteristic zero. The first resultant forces any actual \(u\) to be algebraic and integral, and the coprime residue projections are then a contradiction. No integrality of \(w\), the original supported column's other coordinates, or any tableau tap was used. This closes the opposite repeat at rank three.

If *both* extremal middle pairs are present in the both-repeat chart, the same forward recurrence can be applied to the reflected inlet independently, so \(P_{138}(u)=0\) without a rank premise. At that same place \(P_{138}\) retains its unit leading coefficient and is coprime to the original membership projection \(\operatorname{Res}_w(R_r,K_d)\) in reduction. This excludes that configuration regardless of the once-advanced pairing rank.

## 4. Opposite fresh with its first reflected advance zero at both end sites

If the opposite inlet is genuinely fresh, let \(g(Y)=Y^2(Y-2u)^2\) in its own anchored coordinate \(Y\) and let \(\rho\) be its derivative inlet parameter. Its exact grade-five hyperplane has row
\[
 \ell_r=(1-\rho,4u,12u^2,32u^3,80u^4).
\]
Assume its first advance is zero on the first two **reflected** middle reads. Choose a nonzero genuine \(U\)-column supported on those two physical sites at the far end. Its model coefficients \(\mathbf e\) are nonzero. The opposite support argument of the no-extremal-pair theorem gives that \(\mathbf e^{\mathsf T}B_J\) annihilates the three independent models \(g,Yg,Jg\) in the reflected coordinate. Both derivative evaluations at 0 and \(2u\) annihilate these models. They are independent, span the two-dimensional annihilator, and may be expressed as \(\ell_r\) and the derivative-at-zero row \(e_1^{\mathsf T}\). Independence of the three models follows from the two distinct degrees of \(g,Yg\) and their common zero at \(2u\), where \(Jg\) is nonzero.

Rank three still gives \(L=0\). At the good place in §2 the known scalar \(e_1^{\mathsf T}B_J^{-1}\ell_f^{\mathsf T}\) reduces to 25, hence is nonzero. Since \(\mathbf e\) belongs to \(U\), its row \(\mathbf e^{\mathsf T}B_J\) vanishes on \(B_J^{-1}\ell_f^{\mathsf T}\), so it is a nonzero multiple of \(\ell_r\). Thus \(\mathbf e\) is a nonzero multiple of \(B_J^{-1}\ell_r^{\mathsf T}\).

The two supported columns have disjoint physical support on the middle, so their ordinary product is zero. In addition to \(L=K_d=0\), this gives
\[
 \eta B_J^{-1}B_0 B_J^{-1}\ell_r^{\mathsf T}=0 .
\]
These are three equations affine in \(\rho\) with constant \(\rho\)-coefficients. Eliminate \(\rho\) between the first equation and each of the other two, with no division. Both resulting polynomials in \(u\) have degree at most four and vanish identically at \(u=0\), since at zero the hyperplane row has only its first entry. Divide each by \(u\), which is earned nonzero for the actual half scale. The two cubics reduce at the good place to \((7,28,17,13)\) and \((4,20,25,2)\) in ascending coefficients, with unit leaders and gcd one. One makes the actual \(u\) integral, after which coprimality contradicts the necessary vanishing. No integrality of \(\rho\) is assumed, and no affine coefficient was divided out.

## 5. Mixed-pool consequences and exact scope

The [mixed clock count](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-mixed-L13-exit-and-L12-hulls/README.md) and the [middle endpoint theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-middle-sparse-endpoint-exclusion/README.md) force **exactly** rank three whenever at most one complete pair can occur in the middle: each anchored hyperplane has dimension four and the full pairing is invertible, so the rank is at least three; rank four requires two distinct complete adjacent pairs. This covers both-repeat \(L=10,11\) without leaving a rank-loss case. The no-extremal-pair theorem forces an extremal pair; §3 excludes it in either orientation.

For \(L=11\) with one repeat, only one complete pair is available in the middle. If both extreme pairs of clocks are unequal, both genuine first advances vanish on their own first two reads by the exact commutators. This makes the three-step pairing zero by disjoint support, as in the no-extremal-pair theorem. The [one-repeat supported-model proof](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-one-repeat-no-pair-complete-exit/README.md) applies unchanged: after obtaining those two advance vanishings and the zero three-step pairing, it used distinctness of no other physical middle clocks. Thus an extremal pair is required. If it is at the repeated end, the reflected fresh advance vanishes on its own first two reads since those clocks differ, so §4 excludes it. The sole remaining one-repeat \(L=11\) placement is therefore a pair at the fresh end. This does not exclude it, or treat general configurations with two complete middle pairs.

## Replay

The replay constructs the original recurrence, both actual paired-advance rows, the three exact integer projections, the irreducibility certificate, the original fiber gcds with all degree guards, and all opposite-inlet tests. It requires Python and python-flint. Measured cold exact replay: 1.185 s, exit zero.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
