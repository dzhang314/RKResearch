# Fixed Radau clean atoms and the 6,7-or-at-least-12 quadratic-label remainder

Assume the [genuine normalized quadratic adjoint flag](../dirk13-real-seventeen-quadratic-adjoint-flag/README.md)
for a putative real DIRK13 in seventeen physical stages. Use forward
clock c=A1, reverse y=1−c and d=D₂ in corresponding coordinates,
without identifying physical rows at repeated sites. Write S for
the physical support of d and r for its distinct numerical labels.
The only remaining possibilities are

    r=6,    r=7,    or r≥12.

There are further exact finite-support restrictions below. None of
these excludes all seventeen-stage tableaux.

## The central radical cuts out five (and nine through eleven)

M₆=dP₄(y)=Ann E₆ has dimension five. If r=5 it is Y-invariant,
hence E₆ is C-invariant. In the genuine symmetric form on E₆,

    (u,w)_b=Σ b_i u_i w_i,

the radical is precisely F₆: E₆=P₆(c)⊕F₆, and every F₆ pairs
to zero while the ordinary scalar block is the positive definite
degree-six integral Gram (budget 6+6=12). Coordinate multiplication
C is self-adjoint for this possibly signed/degenerate form.
Invariance of E₆ would therefore make its radical F₆ invariant.
The actual increase f₆=5→f₇=6 forbids this by the ordinary
outgoing Hermite gain (two distinct detected nonzero scalar clocks
already suffice, and B(13) supplies them). Thus r=5 is impossible.
If r≤11 the true annihilation dᵀP₁₀(c)=0 makes the sum of all d
entries zero separately at every active label, by interpolation
of its r−1 degree cardinals. Each active label therefore uses at
least two nonzero-d physical entries. This excludes r=9,10,11
with just seventeen rows; it imposes no such cancellation at r≥12.

## Every nonhead coordinate is either a fixed Radau atom or a true ghost mask

At any i outside S, e_i is orthogonal to the WHOLE M₆ and hence
belongs to E₆. Write e_i=H_i(c)+f_i. Pair with P₆(c) to obtain

    H_i(X)=b_i K₆(c_i,X),

where K₆ is the reproducing kernel of ordinary degree-six real
polynomials on [0,1]. If b_i=0 then H_i=0, so the literal physical
coordinate e_i belongs to F₆ (a ghost). Otherwise pairing e_i
with every forward pure gives F₆ zero at row i, hence
b_i K₆(c_i,c_i)=1 and b_i>0. F₇=F₆+CF₆ by the noninvariance
and its next single gain, so F₇ also vanishes there.

The [fixed forward polynomial](../dirk13-real-seventeen-terminal-must-miss-one/README.md)
H(X)=X R₆(X) lies in F₇, with R₆ the degree-six monic orthogonal
polynomial for X dX, up to the recorded factor 1716. Hence c_i is
one of the seven Gauss–Radau nodes, namely 0 and the six distinct
interior roots of R₆. For completeness R₆ has six simple interior
zeros by the ordinary real sign-change argument for a positive
weight. Interpolating polynomials of degree six on these seven
nodes gives a rule exact through degree twelve: divide p by H,
whose quotient has degree ≤5 and hence zero H-moment; integrate
the interpolating remainder. The weight at each node is positive
by testing the square of its Lagrange cardinal; reproducing against
P₆ then identifies it as 1/K₆(c_i,c_i). Two clean active physical
rows cannot give the same node: e_i and e_j are orthogonal but
their scalar parts b_i K₆(c_i,X),b_j K₆(c_i,X) are nonzero
multiples of the same polynomial. Thus each carries exactly one
whole Radau weight, independently of any output carried by S at
that same true number.

Let n count those clean nonzero-b atoms, k the physical b=d=0
ghosts; all other rows are in S. Subtract the n whole atoms from
B(13): the signed quadrature on the physical rows of S equals,
through degree twelve, precisely the positive discrete measure on
the 7−n omitted reference Radau nodes. This does not assert that
every member of S lies at a reference node.

For any f∈F_j, j=3,4, the true marked products give

    d f = d Q_f(y),       deg Q_f≤j;
    b f = d R_f(y),       deg R_f≤j−2.

Indeed they are genuine one-mark contexts of grades j+2 and j,
which fit M_(j+2),M_j for j≤4. Thus f=Q_f(y) on S. Elsewhere it
vanishes on every clean active row and may have arbitrary values
on ghosts. Since f is pure, testing its scalar output moments
through degree 12−j shows that Q_f vanishes at every omitted
Radau point (expressed in y). Explicitly choose the interpolating
cardinal of each omitted site, degree at most six, and subtract
the n known scalar atoms when applying B(13) to Q_f times this
cardinal. All degrees are paid even for j=4. Thus if 7−n>j then
every F_j is supported entirely on the k ghosts.

At r=8, at least sixteen physical head rows leave n+k≤1. Hence
7−n≥6>4. The whole F₄ would be supported on at most one ghost,
contrary to f₄≥2. This excludes r=8 without assuming individual
b_i are nonzero or imposing a sign on them.

At r=7 one has n+k≤3, so the nonzero h=Ac²−c³/3 is ghost-supported.
n=3 gives k=0, impossible; n=2 gives k≤1 and all F₄ ghost-supported,
also impossible. Therefore n≤1 and k≥2 with F₄ ghost-supported.
At r=6 one has n+k≤5. At either r=6 or r=7, b h=0: d h=d Q₃
and b h=d L₁. At a d-active numerical label with Q₃≠0 the pooled
b on its S rows is proportional to pooled d and hence zero.
Where Q₃=0 and d is active the linear L₁ must vanish, by b h=dL₁.
If L₁ were nonzero the physical scalar quadrature could have
nonzero pooled mass at only the n clean nodes and at most one
additional label. That gives at most six labels and contradicts
B(13). This does not force h=0 at a zero-b physical head row.

Finally, throughout r≤11, not merely for d=0 positions, every
whole-stage *site indicator* belongs to E₆: it annihilates dP₄
by the separate zero d-masses. Its squared/cross pairing on E₆
shows its pooled b mass is nonnegative, and if zero the indicator
is a genuine member of F₆. A positive-mass site's indicator
has scalar part W K₆(z,X) and zero F₆ pairing at its own site:
testing it against H(c) can instead be justified by its numerical
evaluation via the degree-≤6 scalar cardinal argument. More
explicitly, different positive-mass indicators have mutually
orthogonal nonzero scalar parts in P₆, so there are at most
seven. B(13) needs at least seven. The true physical origin
indicator cannot have zero pooled mass (it would be a pure with
value 1 at the origin). Thus the seven-site hull is X times a monic
degree-six polynomial orthogonal to P₅ for X dX, by B(13);
it is exactly the same Radau grid, with its unique weights.
No degree-seven-by-six stage test is needed.
