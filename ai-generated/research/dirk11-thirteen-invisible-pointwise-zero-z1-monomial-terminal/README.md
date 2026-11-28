# Exclude the terminal-number monomial and silent-fourth DIRK11 branches

**Result.** In the normalized characteristic-zero no-local/no-early
pointwise-zero one-physical-dirty DIRK11/13 chart, the true commuting
cubic cannot be a monomial of degree 1, 2 or 3. In particular
a silent fourth before first live commuting support is impossible.
This covers a first terminal-number ghost before or after the
fourth/fifth pure weight, arbitrary other h-only numbers, and
arbitrary L₂. No sign or ordering assumption is used. This does
not exclude a nonmonomial first live weighted fourth or a
nonmonomial first ghost. The unrestricted real interval stays
13–14.

## 1. Actual monomial state, Δ, and the pure six-site direction

Use the [no-local/no-early ingress](../dirk11-thirteen-invisible-pointwise-zero-z1-no-early-ingress/README.md)
and the [silent-fourth deduction](../dirk11-thirteen-invisible-pointwise-zero-z1-no-early-finite/README.md#2-silent-fourth-forces-monomial-and-terminal-number-lead).
Keep the ordinary reverse coordinate X=1−c, without rescaling
the ordinary endpoints. Write N=Aᵗ in literal reverse order,
I for the anchored primitive, W(Q)=wQ(X) for actual weights,
and K=XN−NX−N². The true vector V=G−W(P) vanishes through the
first three distinct proper weights, all with live G.
The actual normalized stage slots are literal terminal T
(reverse first), actual origin (reverse last), sole cubic
dirty (forward row 2), five proper weights, and five
physically unweighted h-only ghosts. Their numbers are
pairwise distinct among the five ghosts; all have live G.
All Z₆ coordinates on dirty and T are zero; dirty is killed
by annihilating its sole nonzero forward g and T by the
literal terminal constraint. A coincident dirty clock
introduces no extra live donor.

If P is monomial, divide G,V,P by the same nonzero leading
coefficient and write P=Xᵈ for d∈{1,2,3}. The true fits and
KV=0 give the exact identities
\[
 NV=XV/(d+1),\qquad N^2V=X^2V/((d+1)(d+2)).
\]
The first nonzero V support has diagonal zero from KV=0
(the actual diagonal of K is −d_i²). Its number must be
zero as NV there is also zero. Literal T has V=0; the
proper weights have nonzero reverse numbers, dirty has
V=0, and the actual origin is numbered 1. Thus this is
a genuine h-only ghost of number zero, distinct from T.
It occurs after all three old weights; any extra pure
weight before it is silent (G_j/w_j=jᵈ).
Any silent fourth **before** first V gives IP=BP on four
distinct nonzero numbers and zero, hence identically,
forcing the monomial case by comparing coefficients as
in the cited ingress.

Define the new paid difference
\[
 \Delta=N(X^2V)-X^3V/(d+3)\in Z_6=E_4^{\perp}\cap\{T=0\}.
\]
Indeed N(X²G)∈Z₆ and the degree d+2 weighted primitive
uses (d+2)+4+2≤11; X³G∈Z₆ comes from G∈E₇^⊥.
The first zero-number V support makes X²V actually zero
through it, hence Δ zero there and on all earlier rows.
A second live V support r exists (there are four additional
live ghosts) and has nonzero number: there is no second
zero-number ghost and none of the other available pure
weights are zero. Its true diagonal is r/(d+2) because
N²V has only its own NV entry as nonzero contributor
through this row, the first ghost's NV being zero.
Since X²V first lives there, this row pays
\[
 \Delta_r=\frac{r^3 V_r}{(d+2)(d+3)}\ne0 . \tag{1}
\]

The whole actual Z₆ is the four independent G power
vectors (through X³) plus one **pure** covector L.
To see this, at the five h-only ghosts the live G h
masses annihilate powers zero through three (true
E₇ membership of Xⁱh), so they are the barycentric
five-point vector. Every Z₆ vector annihilates h.
Therefore its five ghost ratios to G interpolate
a cubic, by the vanishing quartic Lagrange coefficient.
Subtract that cubic times G. The residual has only the
six pure ordinary nonterminal slots, and annihilates
ordinary powers zero through four. It is the one
pure six-site barycentric direction. This argument
also covers a ghost at a marked ordinary or endpoint
number without grouping its physical slot with
the pure one. The actual pure Jacobi weight relation
normalizes L so that at every proper pure weight j
\[
 L_j/w_j=H(j),\qquad H(X)=XJ_4(X).
\]
For this relation apply exact ordinary degree-ten
quadrature to X(1−X)J₄(X) times the monic degree-four
quotient of the interior hull at j: J₄ orthogonality
makes the integral independent of that quotient, both
endpoints are killed, and the derivative factors are
exactly the six-site barycentric denominator at j.
This is the pure/ghost separation explained also in
the [first-old-alias proof](../dirk11-thirteen-invisible-pointwise-zero-z1-old-first-alias-full/README.md#-a-genuine-marked-primitive-and-a-geometry-independent-pure-read).

## 2. At least four weights silent before the first ghost

On the prefix through the ghost at zero, Δ=f(X)G+δL
vanishes. Since the ghost has G live and L zero,
f(0)=0. If at least four distinct nonzero pure weights
were silent through that prefix, f has degree ≤3 and
δ cannot be zero by (1) and the samples. Thus
H(j)/jᵈ is a cubic with zero constant on these samples.
Equivalently, J₄(j)/jᵈ fits a quadratic on them.

If all five proper weights were silent, the actual
monic interior hull is the normalized Jacobi pencil
(J₅+αJ₄)/132. For d≤2, the polynomial
Xᵈ times that interpolating quadratic minus J₄ has
degree at most four and five distinct roots, but
constant −1. For d=3 it can only be a scalar multiple
k(J₅+αJ₄); constant and linear coefficients are
−1=−k+kα, 14=20k−14kα, giving 6k=0 then −1=0.
This also shows no unseen order/sign condition is needed.

If exactly four pure weights are before the ghost, let
S₄ be their monic quartic and a the remaining pure number.
The necessary interpolation above is equivalent to a zero
cubic coefficient of the monic remainder of J₄/Xᵈ modulo S₄.
Now use a **different** genuinely paid fifth primitive
\[
 E_*=NW(X S_4)-W(I(X S_4))\in Z_6 .
\]
The actual weighted input vanishes through the four roots
and the terminal-number ghost, even though that ghost is
a physically later duplicate of T's number. Its pure old
entries divided by their live weights are −I(XS₄)(j)
and its ghost entry is zero. By the rank-failure
interpolation already proved for L_j/G_j, every Z₆
vector vanishing at the zero-number ghost, including E_*,
has its ratios to G on the four proper rows given by a
cubic with zero constant. This gives a second zero
cubic coefficient: of I(XS₄)/X^(d+1) modulo S₄.
This uses only the real grade payment 5+4+2=11.

The complement a is nonzero, distinct, and J₄(a)≠0
by coprimality J₄,J₅ and the Jacobi pencil equation.
The actual S₄ is
\[
 (J_5(X)J_4(a)-J_4(X)J_5(a))/(132 J_4(a)(X-a)).
\]
Its constant is live since all four prefix numbers are
nonzero. This justifies the inverse of X in the monic
quotient. The two remainders above have no other variable
denominators than powers of J₄(a) and S₄(0). The exact
`late_pure.py` gives the coefficient numerator degrees
(3,4), (7,0), (11,4) for d=1,2,3 respectively, and proves
each pair coprime by exact Bézout identities over Q.
This excludes the chart with exactly four; it does not
assume anything about the chronology or liveness at a.

## 3. First zero-number ghost immediately after the three old weights

Write S=X³+tX²+uX+v for the three old numbers, whose
product is live, and R₀=XS, J=I(XR₀).
The actual quartic nodal primitive error is
NW(R₀)−W(IR₀)=K₀(X)G, deg K₀≤2, as in the earlier
no-early projection. Its old values are −IR₀(j)/jᵈ,
and K₀(0)=0 from the actual ghost's zero R₀ input
(no new proper weight yet). The constant terms of
the respective remainders for d=1,2,3 are
tv/20, −3v/10, u/6. They follow by reducing the
anchored primitive
X⁵/5+tX⁴/4+uX³/3+vX²/2 divided by Xᵈ.
In degree three the inverse term uses
v/X=−X²−tX−u modulo S. Thus d=2 is impossible;
d=1 has t=0; d=3 has u=0. There can be at most one
more ghost before b (fourth proper weight), since
it also must be a nonzero root of this quadratic.

For each d=1,3, multiply the indicated old monic
cubic by monic X²+pX+q for the two complement roles
b,a. Equate its five coefficients with (J₅+αJ₄)/132.
The rational exact Buchberger elimination gives a
monic `D₆(α)` and unit-linear recovery of the other
four coefficients. The checker regenerates this
system and verifies the recovered polynomial product
by exact remainder. Thus the base is a full monic
sextic, with a full monic complementary quadratic
for both assignments of b,a. The old-role
permutation does not enter any of the following
certificates.

Let A,O₀ be the unique cubics of zero constant
with old values H(j)/jᵈ, −J(j)/jᵈ respectively;
compute them as X times the old quadratic remainders
of J₄/Xᵈ and −J/X^(d+1). Let
\[
 D=L-A(X)G,\quad E=NW(XR_0)-W(J).
\]
Via §1 the actual decompositions necessarily are
\[
 \Delta=\delta D,\quad
 E=O_0(X)G+\epsilon D ,
 \qquad \delta\ne0. \tag{2}
\]
Indeed both Δ and E vanish at the first zero-number
ghost, Δ is zero at the three old samples, and E's
old entries are −w_j J(j). The four anchored samples
fix each cubic up to the pure coefficient as shown.
The error E is a paid degree-five primitive.
Write O=O₀−εA, so at any ghost r, E_r/G_r=O(r),
and at pure j its ratio by actual weight is
O(j)γ_j+εH(j), with γ_j=G_j/w_j. Then let
u_j=γ_j−jᵈ, which is its V divided by that weight.
At any number j the true monomial coefficients
of NV,N²V on V are B(j)=j/(d+1) and
C(j)=j²/((d+1)(d+2)).

### The terminal ghost is immediately followed by fourth b

If b is silent, Δ has zero entry there (the only earlier
nonzero V has number zero). Thus D_b=0 by δ live,
requiring H(b)−A(b)bᵈ=0. Its residue norm is a unit,
so b is live. Its diagonal is d_b=b/(d+2) by (1).
The true quartic R₀ weighted moment at b has only
its own live input, so
\[
 \gamma_b=(d_b R_0(b)-IR_0(b))/K_0(b).
\]
The denominator is a checked clock unit. The actual E
diagonal-only row, and (1) at this second V support,
now pin the coefficients in (2). Write
D_b^∘=H(b)−A(b)γ_b, the normalized pure row:
\[
 \delta=b^3 u_b/((d+2)(d+3)D_b^{\circ}),\quad
 \epsilon=(d_b bR_0(b)-J(b)-O_0(b)\gamma_b)/D_b^{\circ}.
\]
All live distinctions and inversions are verified
in the exact clock tower (the D_b^∘ inversion also
follows here from (1)).

*If a second ghost r is next*, it is distinct from
the first ghost zero. The only weighted R₀ and XR₀
input at it is at b, so with t=N_{r,b}w_b/G_r,
t=K₀(r)/R₀(b) and O(r)=bK₀(r). Remove the first
ghost's V tap from actual KV, giving for its actual
diagonal d_r
\[
 C(r)=r(B(r)-d_r)-b t u_b .
\]
Thus its real NX²V/G row is
b²t u_b+r²d_r=r³/(d+2)+b(b−r)t u_b.
Comparing (2) and using D_r/G_r=−A(r), two necessary
polynomials are
\[
 O(r)-bK_0(r),\quad
 \frac{r^3}{(d+2)(d+3)}
  +b(b-r)\frac{K_0(r)u_b}{R_0(b)}+\delta A(r).
\]
Both have degree at most three and both structurally
vanish at 0; divide only by that proven nonzero
physical difference r. The exact reduced quadratics
have no common root across either complement assignment.

*If pure fifth a is next*, put γ=γ_a,u=γ−aᵈ and use
t=N_{a,b}w_b/w_a and actual diagonal d_a.
The two literal weighted R₀, XR₀ rows give
\[
 \begin{aligned}
 h_0&=IR_0(a)+K_0(a)\gamma,&
 h_1&=J(a)+O(a)\gamma+\epsilon H(a),\\
 d_a&=(h_1-bh_0)/((a-b)R_0(a)),&
 t&=(h_0-d_aR_0(a))/R_0(b).
 \end{aligned}
\]
Both d_a,t are affine in γ. After removing the
actual first ghost V tap by KV and using paid Δ,
the two genuine necessary equations are
\[
 a(d_a-a/(d+2))u+b t u_b=0,\qquad
 b^2 t u_b+a^2 d_au-a^3u/(d+3)
       -\delta(H(a)-A(a)\gamma)=0 .
\]
The exact two quadratics are incompatible. No γ, diagonal
or tap was assumed nonzero in this adjacent-a deduction.

### Another ghost r precedes fourth b

It must be the second root of the actual K₀ quadratic,
whose leader and distinct root are units in the clock
algebra (the first root is 0). No third ghost before b
is possible. The actual r diagonal is r/(d+2);
the E weighted input is still zero so O(r)=0.
Its paid Δ row and E give
\[
  \delta=-r^3/((d+2)(d+3)A(r)),\quad
  \epsilon=O_0(r)/A(r),
\]
with A(r) a checked unit (also forced by (1)).
At fourth b put γ=γ_b,u=γ−bᵈ and
d_b=(IR₀(b)+K₀(b)γ)/R₀(b); only the diagonal
can receive any live weighted R₀ input there.
The now independent true weighted XR₀ row is
\[
 b d_b R_0(b)-J(b)=O(b)\gamma+\epsilon H(b).
\]
This is affine with a live leader, so it fixes γ.
If t=N_{b,r}G_r/w_b, the true KV row after
removing the first ghost's V tap gives
t=b(b/(d+2)−d_b)u/r. Finally (2) requires
\[
 r^2t+b^2d_bu-b^3u/(d+3)
       -\delta(H(b)-A(b)\gamma)=0 .
\]
Its exact substitution is a unit, contradiction.
This also handled a silent b after two ghosts.

These are all physical chronologies when only the three
old proper weights precede the first zero-number ghost.
The cases with four or five earlier weights were
independently handled by §2.

## 4. Exact scope and reproduction

Run **python3 late_pure.py** and **python3 check.py**
with SymPy and python-flint. The four-prefix argument
uses exact rational Bézout; the three-prefix
argument uses exact rational clock bases and good
places **103** and independently **127** to check
finite-free norms. No reduction of a tableau entry
is assumed. Clock-recovery denominators, monic
complement, actual leading terms of each further
polynomial quotient, and all inverses are
checked. Polynomial degree caps are the true
ones in the derivation, and only the analytic
factor r is removed in the middle-ghost case.
Nonzero multiplication determinants in one
degree-stable reduction establish units in
characteristic zero through the full monic towers.
No ordering or real choice of a root is used.

The portable
`RKCert/ReviewedNative/DIRK11MonomialTerminal.lean`
checks the three cleared quartic remainder gates,
the second-support deviation, the marked power row,
and the five-prefix Jacobi coefficient obstruction.
These scalar identities hold over commutative rings
(with an explicit inverse of 6 in the last gate);
the full tableau exclusion above is over
characteristic-zero fields. No unrestricted
native stage lower bound is claimed.
