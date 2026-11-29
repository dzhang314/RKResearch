# Seven Radau scalar labels cannot be rescued by any additional head-only labels

In the [normalized quadratic signed flag](../dirk13-real-seventeen-quadratic-adjoint-flag/README.md)
of a putative real 17-stage DIRK13, some **physical nonzero output
weight** must be at a number outside the seven left-Radau abscissae.
Arbitrarily many additional head-only numerical labels, signed
weights, repeated clocks and zero pairs are allowed. In particular
neither r=6 nor r=7 remains: the true quadratic adjoint has at
least **twelve** distinct nonzero-component numerical labels. This
does not exclude the high-support C(2) case or change the global
integer interval.

For r=6,7, pooled d mass is zero separately on every numerical
label. The [central radical](../dirk13-real-seventeen-radau-clean-slices/README.md)
puts every whole-site indicator 1_z in E₆ and, when its pooled b
mass is zero, in F₆. Then b·1_z=d R for some R∈P₄ by graded
one-mark multiplication. At an inactive pooled-b site all other
d labels (at least five) force R=0. Consequently every actual b
entry is zero there, *not merely the sum*. On sites without d
the same conclusion is immediate from this equality. The seven
pooled-positive sites are exactly the Radau grid. This supplies
the stated scalar-support hypothesis in both cases, even if some
d components are at arbitrary real exterior locations.

## All entrances before six distinct scalar observations

Use the notation A,H,B,F,P,W_j,J and the exact equations of the
[fixed-pair gate](../dirk13-real-seventeen-fixed-quadratic-support/README.md).
Normalize the first nonzero physical clock h to one; t denotes
the second scalar label after normalization. Every scalar label
is one of the seven fixed positive numbers divided by h. A
completed two-direction plane at a scalar label requires at least
six distinct scalar labels on its prefix by the primitive-hull
test there: its scalar hull ignores ALL purely vertical observations,
wherever they are. No first vertical is possible after only one
scalar (T(Y−1)=1). The first two scalar observations are regular
with nonzero heads.

**A first vertical at arbitrary u after those two sites.** It
cannot be a plane at one of them and must obey
a=[t(t+1)−u(t−1)²]/[(u−t)(6t−2)]. The finite fixed ratio t
avoids 1/3,3. Its incoming scalar taps and its own diagonal are
the actual physical ones from the previous packet. A further
independent vertical before the next new scalar is impossible:
TS is affine with its unique root u and one vertical already
retained there. The next scalar x must be a fresh fixed number,
not even u (a plane would be premature). Substituting in the
previous fourth-scalar necessary expression R, but now keeping u
free throughout, gives the exact identity

    48(u−1)(3t−1)(t−3)² R =
        x²(x−1)²(u−x)²(t−x)² [x(t²−6t+1)+2t(t+1)]².

The final bracket is nonzero for all 210 normalized ordered fixed
scalar triples. This eliminates every first-vertical choice u,
including zero, without reducing a free unknown modulo a prime.

**A first vertical after three regular proper scalars 1,t,u.**
In the nonmonomial initialization d,F,J,A,W₃≠0 established in the
fixed-pair gate; its third-time equation is 2u dF=AB, so B≠0.
The next true independent direction at X satisfies the fourth
square and, if vertical, requires K(X)=U(X)=0, as previously.

* If X=0, the exact 12 J W₃ U(0)=tHAB forces H=0, i.e.
  a=d(t+1). Direct substitution gives
  3(2td+2d−1)(2t²d−2d+1)K(0)=−8d(2d−1)t²(t+1)².
  The numerator is nonzero: d≠0 and A=1−2d≠0 on H=0, while
  the normalized scalar ratio t is positive.
* If X≠0, the fourth square forces X=−AH/P as before.
  On W₅=0 put k=a/d−t, d=16/(5k²+22k+5), X=5(1−k)/4.
  Define
      B₀=40tk+56t+25k²−10k−15, C₀=20tk+12t+15k²−10k−5,
      Q₀=32t²+32tk−32t+5k²−10k+5,
      M=375k⁴+(1200t−300)k³+(800t²+1520t−550)k²
          +(2240t²−2800t+500)k+32t²+80t−25.
  Exact cross-products give 4 B₀ u=−5(k−1)C₀ and
  1536 B₀ Q₀ K(X)=−M². Thus both 4u B₀+5(k−1)C₀ and
  M must vanish. For every ordered triple of fixed scalar sites
  the two polynomials in k have unit gcd modulo the good
  splitting prime 40849. This specialization is conclusive:
  M has constant leading coefficient 375, a unit there, so any
  common characteristic-zero root k is integral locally at the
  prime. Its reduction would be a common root in the algebraic
  closure of the residue field. No unknown k integrality or
  boundedness was assumed without this leading-coefficient guard.
* For X≠0, W₅≠0 the homogeneous fourth determinant from the
  fixed-pair gate already treats a zero scalar fourth. It permits
  no fresh nonzero fifth number. At zero both R_f=Y JP−J(YP)
  in that determinant vanish to order at least two (even for
  nonzero P(0)). A new vertical at zero would require both B_f(0)
  to vanish, making their determinant have order at least three,
  but its proved nonzero factorization has exactly order two.
  A scalar at zero is impossible by the scalar-support hypothesis.

If instead the fourth direction is regular, X is fixed, so the
older fixed-grid check excludes W₅=0 and the same homogeneous
determinant stops every subsequent new number, including any
new zero vertical. A second line at a prior fixed scalar site
would make a plane too early. A head-only prior site not in the
scalar grid can never gain a second line; if it belongs to
the grid, a later scalar there again makes a plane too early.
Redundant rows add no new available feature line.

On an exceptional monomial start from 1,t,u, the old proof
gave Nδ=Yδ/(j+1), N(Yδ)=Y²δ/(j+2) with
δ=d_head−vY^j/2, j=0,1,2. If a first departure occurs at a
zero vertical, N(Y²δ) is zero there by causality. Its nonzero
head gives the fourth interpolation constraint at 0, in addition
to three regular nonzero monomial labels, for the degree-≤3
coefficient U(Y²)−T(Y^(j+2))/2. Hence globally
N(Y²δ)=Y³δ/(j+3). Together with N(Yδ) this propagates Yδ=0
through all remaining rows. Restoring h then contradicts
sum Yd_head=0 by the nonzero moment sum vY^(j+1).
Without a departure already sum d_head contradicts the analogous
ordinary scalar moment. The argument handles an arbitrary number
of later purely vertical zero visits.

This exhausts every first projectively independent entrance;
no case is dropped by classifying vertical observations by their
own numerical position rather than their zero scalar values.

Run free-third.py and free-fourth.py with python-flint, then
fixed-gates.py with ordinary Python. The first two use the
physical interpolation code from the sibling fixed-pair packet;
the last uses its fixed splitting-prime data. All polynomial
equalities at a parameter with an exceptional derived representation
are cleared identities of the original physical quantities, whose
actual denominators are just the prior distinct scalar gaps,
nonzero ordinary heads and stated third-time guards.

As a further useful formulation, the fixed H(c)∈F₇ and
F₇=F₆+CF₆ imply b H(c)=d R₅(1−c) for a polynomial deg≤5.
The conclusion above shows R₅ is not identically zero in any
remaining candidate. It also shows why a zero aggregate alone
was not enough to finish r≤7.
