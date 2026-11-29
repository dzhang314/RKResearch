# Unrestricted real 17-stage DIRK order 13: at most three distinct clocks of the quadratic defect

Let A be any real lower-triangular 17-stage RK tableau of ordinary
rooted order 13 and write g=Ac−c²/2, c=A1. If g≠0, then

    #{c_i : g_i≠0} ≤ 3.

The previous [six-clock theorem](../dirk13-real-nonc2-six-defect-clocks/README.md)
contains the saturated rank/canonical terminal proof and the
quadratic-profile closure used below. The present result excludes
4, 5 and 6 labels and also gives a shorter treatment of larger
counts. This is a necessary structural condition, **not the exclusion
of the non-C(2) branch or the change of the 17–18 real stage bracket**.

## Setup and a reusable cubic contrast

Write S={i:g_i≠0} and call its complement clean. This is a
partition of physical rows, not numerical labels: dirty and clean
rows may coincide in clock. No sign or distinct-weight assumption
is made. Let r be the number of distinct labels on S. From the
unrestricted saturated staircase at 17 stages in this branch,
f₆=6, f₅≤5, f₄≤4, the true terminal has c_s=1, and

    K=e_s−H(c)∈F₆,       H(0)=1/7,    H(1)=1,    b_s=1/49.

Here F_j is the space of genuine zero-scalar-profile columns
through grade j=stage-tree size minus one. Products add grades,
A and C=diag(c) raise grade by one. f₅≤5 and f₄≤4 follow from
the strict pure-space increases. For r≥4, gP₃ spans four
dirty-only dimensions and g²P₁ spans two. Both are in F₅,
so their intersection has a nonzero vector. Thus there exist a
nonzero L∈P₁ and a nonzero P∈P₃ with g²L(c)=gP(c)
ON ALL PHYSICAL ROWS, equivalently gL(c)=P(c) on S.
P≠0 since a nonzero L cannot vanish at four distinct dirty labels.
No denominator or clock difference at a repeated label was used.

**Clean-silent branch, for every r≥4, explicitly including r=4.**
If F₆ vanishes at all clean rows, put θ=P(c)−L(c)g.
It is supported on clean rows, has nonzero scalar profile P and
grade ≤3. Both θ and (c−u)θ are nonzero by scalar Gram separation.
The first nonzero row of θ is clean at u≠0, because any clean
origin would have K_i=−1/7. At this chronological pivot the true
commutator Rθ=(CA−AC−A²)θ∈F₅ refunds the diagonal, so the actual
primitive values of C^k θ are zero there. Their pure discrepancies
from J(X^kP)(c) belong to F_(4+k), k=0,1,2, and therefore vanish.
It follows that P(ut) is a nonzero multiple of the shifted cubic
Legendre polynomial Z=20t³−30t²+12t−1; a quadratic or lower is
already impossible. The first nonzero row of (c−u)θ is now clean
at v different from 0,u. Its genuine refund costs grade 6, its
two primitives cost 5 and 6, so J_v[(X−u)P] and J_v[X(X−u)P]
both vanish. The [exact two-pivot calculation](../dirk13-real-nonc2-six-defect-clocks/exact.py)
shows their residual quadratic factors at v/u are 8t²−9t+2 and
20t²−20t+3, without a common root. This excludes clean silence.

## Six or more dirty labels with nonzero clean projection

Now F₆|clean is nonzero. For r≥5 its kernel in F₆ is exactly gP₄:
those are five independent dirty-only columns in dimension six.
In particular g²,cg²,c²g² belong to gP₄. Dividing by g **only on
S**, it follows that g=p(c), with p of degree ≤4, and that c g
and c²g likewise have quartic representations. In particular
there is only one nonzero amplitude per dirty label. If r≥6,
the polynomial Xp of degree ≤5 and its quartic representative
agree at ≥6 distinct labels; thus deg p≤3. Now X²p likewise
has degree ≤5 and agrees with a quartic, so deg p≤2. (This order
of the two comparisons is essential at r=6.) The quadratic
case of the [previous proof](../dirk13-real-nonc2-six-defect-clocks/README.md)
uses only a nonzero P∈P₂ with g=P(c) on S and the bound
dim F₆|clean≤1. Its chronological two-pivot test, or its first
clean-zero grade-six refund when F₅ is clean-silent, therefore
applies already at six labels. The optional intermediate identifications
of F₃,F₄,F₅ there are not required. Hence r≥6 is impossible.

## Five labels and four labels: actual dirty indicators in F₅

If r=5, the preceding kernel argument still gives one amplitude
per label and a quartic interpolant p. A quadratic interpolant
is excluded by the same quadratic proof. Otherwise gP₃ and g²P₁
together span five dimensions: if their span had dimension four,
then g and cg would both have cubic representations after division
on S. Multiplying that cubic by X gives degree ≤4 and equality at
five distinct labels, forcing a quadratic representation. Thus
F₅=gP₄, the entire space of physical columns that are zero on
clean rows and constant on each of the five dirty labels.
In particular all five actual dirty indicator masks are in F₅.

Suppose r=4. The four gP₃ directions in F₅ remain independent
even when amplitudes vary. After division by g on S they span
all functions of these four clock labels. For each label carrying
two different nonzero amplitudes, subtract the divided values at
one selected pair there. On the two remaining features gP₁ after
division (the original g²P₁), these difference functionals are
nonzero multiples of evaluation of an affine polynomial at the
respective labels. Two such varying labels give two independent
features, which would make dim F₅≥6. Hence at most one label varies.
With no variation, Lagrange interpolation times g gives all four
dirty indicator masks in gP₃⊂F₅.

If one label varies and has at least three distinct nonzero
amplitudes, the divided feature g² from the actual column g³∈F₆
adds another dirty-only direction: at a fixed label the preceding
features are affine in the amplitude and cannot match its square
at three distinct values. Thus F₆ is spanned by six dirty-only
columns, returning to the clean-silent impossibility. This reasoning
also covers more than three amplitudes without supposing all their
individual indicators lie in F₆.

The remaining possibility is exactly two amplitudes at that one
label. There are five actual (clock,nonzero-amplitude) classes.
gP₃+g²P₁ in F₅ is five-dimensional by the preceding difference
test, and is supported on S and constant on each of the five physical
classes. It therefore contains **all five class indicator masks**.
A mask means one on every physical row of its named dirty class,
zero elsewhere; no individual rows have been identified.

## The clean chronology excludes all remaining mask cases

We have at least four dirty class indicators in F₅, covering S.
For any p∈P₅, subtract its known value on each dirty class times
that indicator from p(c). The resulting genuine grade-≤5 vector is

    θ_p = p(c) on clean rows,   0 on dirty rows,   scalar profile p.
    d_p = A θ_p − Jp(c) ∈ F₆.

The clean projection F₆|clean has rank at most **two** since the
indicators give at least four independent columns in its kernel.
This rank is not a hypothesis on a fitted tableau. Also, every
dirty mask has zero total physical output weight (pair it with 1).
Thus scalar quadrature through degree 12 is supported on the
remaining clean clock labels, with signed aggregate weights. It
has at least seven distinct labels: if only k≤6 contributed, the
product of their k linear factors squared has degree ≤12, positive
integral, and zero quadrature. In particular the first three
distinct NONZERO clean clock labels u,v,w exist.

Take the physical prefix ending at the first occurrence of the third
such distinct label, with u,v,w listed in chronological order of
first occurrence. The assertions below use only that a polynomial
vanishing at all clean labels of this prefix gives θ_p=0 on its
entire prefix. It vanishes at every dirty physical coordinate by
construction, including dirty states with the same numerical clock
as a clean state. Repeated earlier clean rows have the same zero
value. Lower-triangular causality alone then gives Aθ_p=0 on the
prefix with no restrictions on the individual couplings.

* If no clean origin occurs in this prefix, let
  p=(X−u)(X−v)(X−w)T, T∈P₂. The three evaluated d_p coordinates
  are −Jp(u),−Jp(v),−Jp(w). This linear map on the three-dimensional
  T space is injective: if all vanish, Jp of degree ≤6 has the
  simple root 0 and double roots at the three distinct nonzero
  clocks (p vanishes there), so is zero. Its image therefore already
  has rank three, above two.
* If a clean origin occurs in the prefix, instead use
  p=X(X−u)(X−v)(X−w)T, T∈P₁. The same three evaluated primitives
  are injective in T (Jp has double roots at 0,u,v,w if all vanish).
  This time every resulting d_p has zero coordinate at the first
  clean origin: both the physical causal read and Jp(0) are zero.
  But the genuine K has coordinate −1/7 there, since that physical
  row is not the true terminal, whose clock is 1. This adds a
  third independent clean direction to the rank-two image, again
  impossible. It does not require that origin row to have nonzero
  output weight, or that the terminal is the only clock-1 row.

This closes every case r≥4. No normalization of the first dirty
row, positive-output hypothesis, strict lower triangle, or block
representation entered the proof. Signed-cancellation masks were
used only to **count distinct clean scalar labels**; they were not
used to infer that each dirty physical weight separately vanishes.

The optional exact certificate and stock-Lean lemma below verify the
determinant of the unanchored three-read gate. The two elementary
root-multiplicity arguments in the proof also handle singular signs
and a zero clean clock directly.
