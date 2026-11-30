# A real ten-old decoder on the two-high-test Jacobi locus

This is a genuinely changed real old bank for a width-twenty DIRK14
search. The earlier fixed r=2 clock family cannot pay both global
high tests of the simple-pole marker. Here an exact real choice of
old clocks pays their necessary old-only rank condition, with a
literal ten-row causal degree-six decoder. It does not assert that
the late interpolation pays its actual high terms, or a complete
order-fourteen method.

Use the embedded rational-function eight-row bank with free r.
Its row sums are

    0, 1/4, 1/2, 3/4, 1, 1, -1, r.

Its true cubic defect h=A c^2-c^3/3 has the explicit rational values

    0, 1/384, -1/48, 1/128, -1/84, 0,
    -(r+1)(3r+5)/[6(3r-2)(16r-5)], 0.

The actual first 85 rooted stage profiles through size seven
are replayed over Q(r). Their deviations through size six are
all in span(h,ch,c^2h); the three independent simple dirty sites
give dimension three. The actual evaluation copies 0, clean 1,
and r are scalar through size seven. Their literal rows
integrate powers through degree five and kill the three nuisance
columns. The two nonzero rank-one degree-six action defects at
1,r are exactly

    delta_1=1/2688,
    delta_r=r^3(320r^6-768r^5-20r^4+1561r^3-1687r^2+693r-98) /
                        [2688(5r^2-5r+1)].

The rank-five dirty minor at grade seven is
5(r+1)(3r+5)(170r^2-165r+36) /
[1623497637888(3r-2)^2(16r-5)^2]. It is live on the proved box.

## Ninth compatibility and the actual old decoder

On the original eight physical rows, form the seven scalar
features through power six plus h,ch,c^2h. Their kernel has two
dimensions. The dirty and clean copies at 1 force each nuisance
polynomial q in P_2 of a relation to have q(1)=0. Its scalar
polynomial p in P_6 is then uniquely interpolated at the seven
distinct existing clocks to equal -h q. Thus use q=c-1,c^2-1
for the two independent relations, with scalar polynomials p_1,p_2.

At a candidate ninth copy x, the causal integration row must
integrate all seven scalar powers and kill the nuisance columns.
Compatibility is p_1(x)Jp_2(x)-p_2(x)Jp_1(x)=0. The replay gives
the exact rational factorization

    [x^4(x-1)(x-r) S(r,x)] /
             [3024(2r-1)(3r-2)(4r-3)(4r-1)(16r-5)],

where S is the literal sextic in x in compat.py and root.py.
The displayed old copy factors are not used as a new site.

Use the proved simultaneous root for r,x,Y where the tenth
physical clock is y=1-Y. All five old evaluation clocks in c
are 0,1,r,x,y, distinct. The square ten-feature matrix with zero
nuisances at x,y is invertible: this is exactly the checked
2-by-2 determinant of p_1,p_2 at x,y. Let D be the first seven
rows of its inverse. On the actual old matrix append the rows
evaluation of JD at x and y, where J is the primitive in c
from zero. Compatibility makes the ninth tap at the later
tenth coordinate exactly zero: the ninth-available feature
kernel consists of the one relation vanishing at x, and its
primitive at x is zero. The old eight rows have zero new
columns, so the resulting old matrix is lower triangular.

The resulting decoder reproduces powers through six, kills
all three nuisance columns, and is literal at all five old
evaluation coordinates for every old vector. Its three exact
integration copies are 0,x,y; the old 1,r retain exactly the
two displayed top-coordinate defects. The appended two copies
are actually scalar through size seven by induction on the
children, since their rows integrate lower powers and annihilate
all old size-six nuisance inputs. The old F6,F7 dimensions
remain three and five; the first decoder residual at size
seven is therefore exactly the five-copy hull times P_1.

## The two high-test conditions hold on these same old sites

Let J6 be the monic degree-six orthogonal polynomial for
X^2 dX on [0,1], with coefficients given exactly in compat.py.
The first four reflected old sites are beta=0,1,1-r,1-x;
let B4 be their monic hull. For each beta_i put
a_i=J6(beta_i)/B4'(beta_i)^2 and define the cubic

    H(Y)=sum_i a_i product_(j!=i)(Y-beta_j).

With the fifth old reflected clock Y disjoint from those
four, their full quintic is B=B4(X)(X-Y). The two Jacobi
rank-drop sums are equivalent to

    H(Y)=0,     J6(Y)-B4(Y) H'(Y)=0.

Indeed subtract Y times the zeroth sum from the first,
giving the rational function H/B4 up to sign. Its derivative
at a zero gives the reciprocal-square part of the zeroth
sum, leaving the displayed last equation. No division by
a repeated site is allowed.

The real root certificate solves these two equations
and S(r,x)=0 simultaneously near

    r=0.17811896627098647,
    x=0.38647153684171082,
    Y=0.42137938971046506.

A strict 768-bit outward contraction in a rational
three-dimensional box proves existence on that branch.
It guards all rational old coefficients, distinct sites,
old F7 rank, and the square extension feature determinant.
The packet also checks a nonzero 4-by-4 minor of the old
five-functional high map, so that map has exactly rank four:
the two Jacobi relations give its upper rank, the minor
its lower rank. This is a necessary old-only locus for
the actual D6 and highest marked conditions. No specific
late interpolation is asserted to pass those conditions.

Replay with Python, SymPy and python-flint:

    PYTHONDONTWRITEBYTECODE=1 python generic.py
    PYTHONDONTWRITEBYTECODE=1 python compat.py
    PYTHONDONTWRITEBYTECODE=1 python root.py
    sha256sum -c SHA256SUMS
