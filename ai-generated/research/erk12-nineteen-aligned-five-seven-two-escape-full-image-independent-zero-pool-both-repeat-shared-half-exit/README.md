# Both repeated inlets cannot share their first half-clock in the independent zero-pool chart

**Theorem.** Retain the nonuniform square, zero pooled third adjoint branch of the full ordinary-image independent fifth-head endpoint marker of real nineteen-stage order-twelve ERK. Suppose both physical inlets have the genuine seventh repeat, as in the [independent inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-general-compression-and-independent-inlet/README.md). Then their two first half-clocks **cannot coincide as physical numerical clocks**.

This is a complete exclusion of the single-cross singleton-match subchart of the both-repeat zero-pool branch. The no-cross both-repeat case and all other independent-marker branches are separate. The unrestricted real ERK12 interval remains **19--20**. Exact characteristic-zero proof with a short standalone FLINT polynomial replay, not native Lean.

The proof uses the [unique Cauchy hull and silent diagonal theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-cauchy-hidden-pairing/README.md). The actual early repeat equations and the fixed-residue degree-three condition yield a univariate polynomial of degree 384. Removing only the earned nonzero fixed-host factors leaves one irreducible degree-224 factor. One fully guarded good place then excludes the silent diagonal for all remaining algebraic candidates.

## 1. Actual shared-half-clock chronology

Write \(D=D_5=132X^5-330X^4+300X^3-120X^2+20X-1\). The forward first half-clock is \(t=c_3\), the own paired clock \(p=2t=c_4=c_5\), and the actual repeated sixth/seventh clock is \(a=tz\). The reflected half-clock in physical coordinates is \(r=c_{17}\); the reflected normalization scale is \(1-r\), its own paired physical clock is \(q=2r-1=c_{15}=c_{16}\), and its repeated clock is \(b=1-(1-r)w\). The actual dimensionless repeated labels \(z,w\) are not \(0,1,2\).

Suppose \(r=t\). Then \(p=2t,\ q=2t-1,\ a=tz,\ b=1-(1-t)w\). Both normalizing constants \(t,1-t\) are nonzero. The two early completed pairs at each end use their only two \(v\)-peers, and the sole singleton at each end has the shared clock \(t\). The five already known distinct active labels are therefore \(t,p,a,q,b\), all nonfixed (none is a root of \(D\)). The middle five physical sites consist of two new active pairs and one silent site \(\eta\). Thus the actual eight-label hull has form
\[
H_8=H_E H_{\rm new},\qquad
H_E=(X-t)(X-2t)(X-tz)(X-(2t-1))(X-(1-(1-t)w)),
\]
where \(H_{\rm new}\) is monic of degree three with three distinct real roots, disjoint from the early and fixed labels. One of these roots is the silent site \(\eta\); the other two are the new active labels.

The exact repeat marker equations from the independent inlet theorem are
\[
\begin{aligned}
16D(tz)&=z^3(3z^2-15z+20)D(2t),\\
16D((1-t)w)&=w^3(3w^2-15w+20)D(2(1-t)).
\end{aligned}
\]
For the second use \(D(1-X)=-D(X)\) in physical coordinates, so the same normalized formula applies. Divide the first polynomial by \(z-2\) and the second by \(w-2\), exact polynomial divisions (the trivial own-pair clock is always a root). Let \(R_f(t,z),R_r(t,w)\) denote the primitive integer polynomials of the resulting quartics. Both actual equations \(R_f=R_r=0\) hold, since the repeated labels are different from 2. Their parameter degree bounds are \((5,4)\).

## 2. One exact univariate clock gate

The zero-pool Cauchy transform and the fixed-weight formula imply
\[
H_E H_{\rm new}\equiv -42\nu X^2(1-X)^2D'(X)\pmod D,\qquad \nu\ne0.
\]
In the quotient \(\mathbb Q(t,z,w)[X]/(D)\), write \(K\) for the degree-less-than-five remainder of \(42X^2(1-X)^2D'\). The five polynomials
\[
H_E\bmod D,\quad XH_E\bmod D,\quad X^2H_E\bmod D,\quad X^3H_E\bmod D,\quad K
\]
therefore have linearly dependent coefficient columns at every actual parameter, since a nonzero multiple of \(K\) belongs to the span of the first four. Let \(F_0(t,z,w)\) be the primitive integer polynomial of their five-by-five coefficient determinant. This is a polynomial identity without division by unknown clock differences. The fixed denominator of the remainder computation is only a rational denominator from \(D\)'s leading coefficient.

Each of the four hull columns has \(t\)-degree at most five and \(z,w\)-degree at most one; the last column is fixed. Thus \(\deg F_0\le(20,4,4)\) componentwise. The exact replay constructs it by the 120-term determinant formula using rational polynomial arithmetic, and verifies its degrees \((20,4,4)\) and 375 nonzero terms.

An actual solution is therefore a common zero of \(R_f,R_r,F_0\). Form
\[
A_1(t,z)=\operatorname{Res}_w(R_r,F_0),\qquad
A(t)=\operatorname{Res}_z(R_f,A_1).
\]
The construction with formal degrees \(4,4\) in \(w\), then \(4,16\) in \(z\), is exact. At a specialized degree drop the corresponding full Sylvester determinant still vanishes at any common finite root; no assumption about a monic quartic in the actual parameter was made here. The rough parameter bounds are \(\deg_t A_1\le100,\deg_z A_1\le16,\deg_t A\le480\); the exact computation gives \((88,16)\) and 384 respectively, with nonzero \(A\).

The replay computes the exact nested integer-polynomial resultants using FLINT. It divides \(A(t)\) in \(\mathbb Q[t]\) by
\[
D(2t)^{16}D(2(1-t))^{16}
\]
with zero remainder. The quotient has degree 224. Removing its rational nonzero scalar content gives a primitive integer polynomial \(P(t)\) of degree 224, so the exact factorization contains no other candidate factors. The two removed factors are nonzero at every actual parameter: \(p\) and \(q\) are nonfixed in this chart and \(D(2(1-t))= -D(q)\). Thus \(P(t)=0\) is necessary. This reduction did not need to assume the leading coefficient of either repeat quartic is nonzero over the reals.

The degree-224 polynomial is irreducible over \(\mathbb Q\). For completeness, the replay verifies exact factorizations at three primes, preserving its degree, with irreducible factor-degree partitions
\[
\begin{array}{c|l}
19&2,2,4,40,176\\
23&2,26,196\\
31&18,52,77,77 .
\end{array}
\]
Each finite-field factor is verified by the Frobenius irreducibility test: \(X^{p^d}\equiv X\) modulo a degree-\(d\) factor, and the gcd with \(X^{p^{d/\ell}}-X\) is 1 for every prime divisor \(\ell\) of \(d\). The factor products and degree-preserving reductions are also checked exactly. A rational factor of \(P\) must have a degree among the subset sums of each such partition. The intersections of the possible degrees have sizes 20, 4, and finally 2; the final intersection is \(\{0,224\}\). This proves irreducibility by Gauss's lemma.

## 3. A fully guarded place gives a unique pair of residue inlets

Use prime 67. The replay checks that \(P\)'s leading coefficient is a unit at this prime and that 59 is a simple root of its reduction. Because \(P\) is irreducible, the number field of any actual \(t\) embeds at a place over 67 with \(t\) reducing to 59 (equivalently use the simple Hensel root in \(\mathbb Q_{67}\)). This is a choice of place of the one irreducible field, not a claim that an arbitrary real coefficient can be reduced.

Extend that place to the algebraic fields generated by \(z,w\). The two normalized repeat quartics at this residue have respective coefficient lists, in ascending order,
\[
(8,11,40,57,41),\qquad (8,38,59,39,65).
\]
In particular their leading coefficients are units; hence every actual root \(z,w\) is integral at this place. We need not assume the quartics themselves split over the base residue field. The exact gcd of the forward quartic with \(A_1(59,z)\) has coefficient list \((30,1)\), forcing **every** residue candidate to have \(z=37\). Substituting this value, the gcd of the reflected quartic with \(F_0(59,37,w)\) is \((15,1)\), forcing \(w=52\). These gcds are over \(\mathbb F_{67}\) and determine the only possible roots even in its algebraic closure.

The five resulting early physical labels in the order \(t,p,a,q,b\) are
\[
59,\ 51,\ 39,\ 50,\ 2\pmod {67}.
\]
The replay explicitly verifies their distinctness, all five nonzero \(D\)-reads, both nonzero normalization scales, and the simple degree-five reduction of \(D\). In particular \(H_E\) has an inverse modulo \(D\) with integral coefficients at this place.

By the exact unique-hull theorem, the recovered monic \(H_{\rm new}\) is the monic normalization of the remainder \(Z=K/H_E\bmod D\). At the chosen place \(Z\) has degree three and nonzero leading coefficient. Its monic normalization has ascending coefficient list
\[
H_{\rm new}(X)=X^3+36X^2+37X+10\pmod {67}.
\]
The replay verifies pairwise coprimality with the early hull and \(D\), and absence of repeated roots. The actual characteristic-zero monic cubic therefore has integral coefficients under this chosen place and reduces to the displayed cubic. Every potential silent root \(\eta\) is integral, and reduces to some root of this cubic in the residue algebraic closure. This covers all three real assignments and any algebraic conjugate, rather than selecting a root by numerical order.

## 4. The actual strict silent diagonal is impossible

Let the two completed forward labels be \(p,a\), and the two completed reflected labels \(q,b\). For any root \(\eta\) of the actual \(H_{\rm new}\), put
\[
L_3(X)=(X-t)\frac{H_{\rm new}(X)}{X-\eta},\quad
F=L_3(X)(X-p)(X-a),\quad G=L_3(X)(X-q)(X-b).
\]
This is the \(L_3,F,G\) of the silent-diagonal theorem. The grade-five scalar models of the actual prefix/suffix columns localized at that one silent middle site are \(f=F+F(0)D,\ g=G-G(1)D\). Its diagonal of the actual strict \(A\) is zero, so the actual paid integral requires
\[
I(\eta)=\int_0^1 g(X)Jf(X)\,dX=0 .                         \tag{1}
\]
There are no additional matrix coefficients or unearned higher-grade pairings in (1).

To calculate this as a polynomial in the possible \(\eta\), write \(H_{\rm new}=X^3+h_2X^2+h_1X+h_0\). On a root \(\eta\) its quotient in the preceding formula is exactly
\[
X^2+(h_2+\eta)X+(h_1+h_2\eta+\eta^2).
\]
Use that polynomial for a formal variable \(\eta\) to construct \(F,G,f,g,I\), which agrees with the true quotient at every candidate root. The scalar product has degree at most eleven in physical \(X\), so integration denominators through 12 are units at the prime 67. No other unknown denominator is used. Thus \(I\) has integral coefficients at the chosen place (and degree at most four in \(\eta\)).

The exact finite-field replay constructs these bivariate polynomials and integrates each coefficient. The ascending coefficient list of the reduced \(I\) is
\[
(20,25,21,0,58).
\]
Its gcd with the entire reduced \(H_{\rm new}\) is 1, and their exact resultant is \(18\bmod67\), nonzero. Consequently there is no residue root of the recovered cubic (in any extension) satisfying the actual strict diagonal equation. Every possible characteristic-zero silent root had integral reduction there, so (1) is impossible.

This contradiction excludes the shared-half-clock both-repeat zero-pool chart completely, including special leading-coefficient cases of the original repeat equations by the univariate factor argument and subsequent guarded place. The proof is exact and conditional only on the named original tableau chart.

The standalone checker uses python-flint for exact integer multivariate polynomial resultants and finite-field arithmetic. It does not perform a floating search or persist intermediate data.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
