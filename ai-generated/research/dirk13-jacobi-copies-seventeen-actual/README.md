# Physical 17-row Jacobi-copy DIRK: both former cubic tests, exact order ten

Combine the [literal quartic-field old bank](../dirk13-jacobi-compatible-nine-old-bank/README.md)
with the [fixed real nine-site quadrature and two-exception bridge](../dirk13-seventeen-one-exception-bridge/README.md).
The combined tableau admits a new cubic reverse profile which satisfies
**both** earlier failed grade-12 cubic projections. An exact rooted
replay of all 20,299 trees through order thirteen nevertheless gives
**order ten**, not eleven or thirteen. The grade-11 quartic adjoints,
not the two formerly missing cubic reads, obstruct this profile. This
is a testbed, not a bound change.

The old bank is used at scale 1/2, with the specified least quartic
root z in (0,1/4). Set r=z/2, a=r(1−r), b=3/11−a, e=1/2. Then
`(X²−X+a)(X²−X+b)=(66X⁴−132X³+84X²−18X+1)/66`,
as follows from the defining quartic, and 66a²−18a+1=0. The copy
polynomial is B=X(X−e)(X²−X+a). Let
[
      g(X)=\lambda (1-X)(X^2-X+b),\qquad
      \lambda=1/[24(b-1/4)] .
]
The denominator is nonzero, and g(e)=(1−e)³/6. On the new sites
G=w g, including G_t=0. Then G annihilates B times P₄ since
`B(X)(X²−X+b)=X L′₆(X)/constant` and the scalar rule integrates
all these tests exactly with the x(1−x) Jacobi weight. Likewise G
annihilates v times P₃: in the reproducing identity for P use the
test `(1−X)(X²−X+b)X^j`, of degree ≤6; its value at the terminal
is zero and the exceptional weight cancels its value at e. Thus both
true cubic obstructions, including those pairing against c⁸ and
c²·A(c⁵), vanish. The recipe and scale here differ from the earlier
fixed Boole-ratio packet.

In forward chronology the 9 old rows are followed by the six roots of
the rational Radau sextic H (increasing), e, then the true terminal 1.
The latter eight rows use the same decoder correction as the earlier
physical construction. To define the transpose on a proper reflected
ordinate y=1−x, other than e, let h₀=1−e and choose its normalized
tap to e and its diagonal as
[
       T=(g(x)-y^3/6)/[h_0(h_0-y)],\qquad d=y/2-h_0T/y.
]
The remaining terminal tap is y−T−d. At e only the diagonal and
terminal taps h₀/2 are used. Physical tap weights include the indicated
w_source/w_target when transposing. All divisions are valid since
the roots lie in (0,1) and H(e)≠0. Applying this map to arbitrary
stage vectors is implemented in `actual.py`, including every
old-to-new coefficient; it checks the true row sums.

There is also a direct obstruction to *any* remaining tap correction
preserving this G in the same chart. Order 11 would require both
`J=NᵀW₃−W₄/4` and `NᵀG` to annihilate the size-seven band, including B.
For J this follows by the genuine quartic primitive test, and for
NᵀG use the genuine cubic test on the unary extension of every
size-seven tree as in the order-eleven packet. The size-seven rank
for this specific old bank is checked in the [nine-plus-eight
obstruction](../dirk13-nine-plus-eight-bridge-obstruction/README.md).
But g(y)=λ(y³−y²+by), so the two claimed adjoints are dependent, and
the required combination on B is the true quadrature of
[
 \lambda\,B(X)\bigl(b(1-X)^2/2-(1-X)^3/3+(1-X)^4/4\bigr).
]
Its rational polynomial integral reduces to `17/604800−a/5600`.
It is nonzero since a has irreducible quadratic 66a²−18a+1. No
unproved rank jump at a finite prime is used.

`python3 -B actual.py` (python-flint) evaluates all six real
sextic-root coordinates simultaneously in Q[z,X]/(quartic(z),H(X));
the exceptional half-clock and unit terminal are independent coordinates,
not evaluations of an already H-reduced function. All 1,205 rooted
conditions through order ten pass. Grade-eleven count: 1,218/1,842;
grade twelve: 2,215/4,766; grade thirteen: 2,872/12,486. The transcript
contains the first exact nonzero rooted failure, as four rational
coefficients in the degree-four field. `actual.py 11` checks only
through the first failing grade.
