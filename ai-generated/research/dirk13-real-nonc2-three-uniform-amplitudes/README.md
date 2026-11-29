# At the three-label non-C(2) boundary, the nonzero defect is single-valued at each clock

In an unrestricted real 17-stage DIRK of rooted order 13, if
g=Ac−c²/2 is nonzero at exactly three distinct clock labels, then
all its nonzero entries at each of those labels are equal. In
particular the three genuine dirty class indicators belong to F₄.
This reduces the [three-clock necessary condition](../dirk13-real-nonc2-three-defect-clocks/README.md)
without excluding three labels or the real stage count.

Use the same notation S={g≠0}, clean complement, standard F_j grades
with f₆=6 and f₅≤5, and actual K=e_s−H(c)∈F₆, K=−1/7 at every
clean origin (the true terminal is 1). A physical dirty class here
consists of all rows at a fixed pair (clock, nonzero amplitude).
No assumption is made about the number of physical repeats in a
class, the location of its first row, or individual output weights.

Let m be the number of the three dirty numerical labels at which at
least two nonzero amplitudes occur. On S divide by g. The original
columns gP₂ supply all three functions of the clock labels alone;
the extra genuine columns g²P₂ supply at least m more directions,
by taking divided-value differences at a selected pair at each of
those labels. On these differences the features are a nonzero
diagonal times quadratic polynomial evaluation on ≤3 labels.
If m≤2 then affine polynomials already attain these m differences
and these 3+m dirty-only directions are in F₅. For m=3 all six
are in F₆, so F₆ vanishes on clean rows. If some varying label
has ≥3 different amplitudes, the divided feature g² from the
original g³∈F₆ adds another independent direction: all preceding
features are affine in amplitude at that fixed clock.

Clean silence is always impossible here. The monic cubic S₃ whose
roots are the three dirty labels is itself a genuine clean-supported
contrast, as is (c−u)S₃(c). At the first pivot the grade-five
commutator and primitive errors of grades 4,5,6 give that S₃(ut)
is the shifted cubic Legendre up to scale. At the next different
pivot the genuine grade-six refund and primitive errors of grades
5,6 give the same incompatible pair of quadratic factors in the
[previous clean-silent proof](../dirk13-real-nonc2-three-defect-clocks/README.md).
The pivot clocks are nonzero by K at any putative clean origin.
No interpolation of unknown amplitudes was used.

If m=1 or 2 and there are exactly two amplitudes at each varying
label, the 3+m dirty-only columns in F₅ are constant on all
3+m actual classes. They therefore span all those class indicators
including the case m=1, exactly two amplitudes: it yields precisely
FOUR genuine class masks. The masked first-three-clean-coordinate
theorem in the preceding packet excludes any covering of S by ≥4
such masks in F₅. That theorem includes an origin anywhere in the
prefix and all signed-weight and multiplicity cases.

If m≥2 and some varying label has ≥3 amplitudes, the count above
gives at least six independent dirty-only F₆ columns, which is the
excluded clean-silent case. It remains only m=1 at one label z
with ≥3 nonzero amplitudes; its dirty directions in F₆ number at
least five. Hence dim F₆|clean≤1.

## One possibly unmasked varying numerical label

For any polynomial p of degree ≤5 with p(z)=0, a genuine θ_p of
grade ≤5 equals p(c) on clean rows and zero on every dirty row.
Indeed subtract g q(c), where q is the quadratic interpolating
0 at z and p(a)/g_a at the other two, single-amplitude dirty
labels a. This works for arbitrarily many distinct amplitudes at z.
Then d_p=Aθ_p−Jp(c) belongs to F₆.

There are at least two distinct nonzero clean clock labels. In fact
outside z the two uniform dirty class indicators in gP₂ annihilate
their signed output totals, so all scalar quadrature contributions
are supported on clean labels and possibly on z. A real degree-12
rule has at least seven distinct contributing labels by the square
of a nodal polynomial. This counting argument does **not** declare
the total dirty weight at z to be zero. Let u,v be the first two
distinct nonzero clean labels in physical chronology. On the prefix
ending at the first v, a p vanishing at z and all encountered clean
clocks has θ_p identically zero there; hence all its causal reads
Aθ_p vanish, regardless of dirty couplings or earlier repetitions.

If there is no clean origin on the prefix, take
p=(X−z)(X−u)(X−v)T, T∈P₂. The map T↦(Jp(u),Jp(v)) has rank two.
To see this, if both vanish, the primitive of degree ≤6 has the
form W(X)(aX+b), W=X(X−u)²(X−v)². If z differs from u,v, requiring
p(z)=0 gives one nontrivial homogeneous linear condition on (a,b):
the two derivative functionals W′(z),(XW)′(z) cannot both vanish,
since this would force W(z)=W′(z)=0, whose only possibilities are
u or v. This includes z=0; it is a simple, not a double, root of W.
If z=u or v then p has a double factor there, so its primitive must
have a triple root there and a further linear factor at that root,
i.e. az+b=0, again one nontrivial condition. Thus the kernel on
the three-dimensional T space has dimension at most one. The two
evaluations of the true d_p already have rank two, impossible.

If a clean origin does occur on the prefix, instead take
p=X(X−z)(X−u)(X−v)T, T∈P₁. This is a two-dimensional input space
even if z equals 0,u or v. If both Jp(u),Jp(v) were zero, Jp of
degree ≤6 would have double roots at 0,u,v, so lies in just the
one-dimensional span of X²(X−u)²(X−v)². Differentiation is
injective on primitives with zero constant. Accordingly the map
from T has rank **at least one**, independently of z and without
any claim that the extra derivative at z is independent. On the
first clean origin all these physical errors d_p are zero; the
independent K has coordinate −1/7 there. This gives the second
clean direction, again exceeding one.

This excludes every differing-amplitude case, but not the uniform
three-label case or fewer labels. The attached exact algebraic
identity checks the derivative test for W without assuming z and
the two other dirty clocks are distinct from u,v.
