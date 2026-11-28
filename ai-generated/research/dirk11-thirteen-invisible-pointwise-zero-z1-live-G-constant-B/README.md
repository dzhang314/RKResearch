# Live-G first weighted fourth: exclude constant B

**Result.** In the characteristic-zero normalized no-local/no-early
one-physical-dirty pointwise-zero DIRK11/13 chart, suppose the
fourth proper reverse weight is the first live commuting support
and its G entry is live. The true affine coefficient B of NV
cannot be constant. The exact ordinary clock projection is a
rank-safe irreducible degree-60 equation. The contradiction
covers all placements of the fifth weight and the next ghosts,
including arbitrary numeric contacts and any L₂. The generic
nonconstant B, C(1)≠0 case is not claimed excluded. No
unrestricted stage bound changes.

## 1. A rank-safe degree-60 ordinary clock

Use the [universal live-G fourth parameter proof](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-fourth/README.md#1-actual-rank-safe-proportionality-independent-of-head-geometry),
with fourth normalized to 1 in X=(1−c)/z, and fifth a.
The polynomial P=XQ, Q=X²+pX+u, has u=p²/(p+6).
Here p, p+6, z, the normalized pure ratios, and B(1)
are live by the actual ingress. The case of constant
B is therefore B=β with β≠0. The exact anchored
identity IP−βP=(1/4) XS shows the monic old cubic is
\[
 S=X^3+(4p/3)X^2+2uX-4\beta Q.
\]
The true ordinary quintic hull is (X−1)(X−a)S.
One proof of its Jacobi pencil is simply that the true
ordinary degree-ten quadrature forces the weighted four
moments of this degree-five hull to vanish:
\[
 \int_0^1 Y(1-Y)(Y/z)^j
        [(X-1)(X-a)S(X)]_{X=Y/z}\,dY=0\quad (j=0,1,2,3).
\]
The two numerical endpoints contribute zero, as do all five
proper weighted nodes (the other physical ghost weights are
zero). These are the exact degree limits 5+2+j≤10.

Let Q_c=(p+6)Q, K_c=(p+6)(X³+4pX²/3+2uX).
Scale each row by z^(5+j)(p+6), live factors.
The four columns are the moments of
\[
 4(X-1)Q_c,\quad -(X-1)K_c,\quad
 -4X(X-1)Q_c,\quad X(X-1)K_c
\]
with each monomial X^i replaced (for row j) by
z^(5−i)/((i+j+2)(i+j+3)).
The resulting four-by-four matrix M annihilates the
actual vector (aβ,a,β,1), not an arbitrarily fitted
fourth coordinate. Thus det M=0, and for each
three-row selection its signed cofactor vector
(v₀,v₁,v₂,v₃) satisfies v₀v₃−v₁v₂=0.
If that selection has rank below three all its
cofactors vanish; if rank three its kernel is generated
by the actual product vector. Therefore these cuts
**do not assume rank three**.

The exact determinant factors as a rational unit times
z⁶ p²(p+6)U(p,z) with degrees (5,8) in p,z.
For row triples (0,1,2) and (0,1,3) the two
cofactor-product polynomials each factor as
a rational unit times z⁶ times V₁,V₂, each degree
12 in p. Remove only the live z,p,p+6 factors.
Each true solution gives zero for both exact
Sylvester p-resultants Res(U,V₁),Res(U,V₂).
They each have z³⁶, an irreducible degree-21 factor
squared, and the irreducible degree-60 D₆₀.
Their exact gcd is z³⁶D₆₀: the two degree-21
factors differ. Thus the actual z lies in D₆₀.
This is a rational exact projection, not a
bound inferred from a mod-prime root count.

## 2. Exact linear recovery with a certified place

Construct fifteen rows of polynomials in p:
p^i U for i=0,…,10 and p^i V₁ for i=0,…,3.
Their maximum p degree is 15. In the coefficient
matrix use the fourteen high columns (degrees
15 down through 2), and append the column at
degree 0 or at degree 1. Write d₀,d₁ for the
two fifteen-by-fifteen determinants.
Every true common root necessarily gives
d₀+p d₁=0 by multilinearity in the final column.
This is an exact division-free linear relation
even at a possible polynomial degree drop.
The replay checks d₁ is a unit at the admitted
clock, hence p=−d₀/d₁. The two polynomials
are also evaluated at this recovery as a
consistency check.

Now the signed cofactor v₃ from rows (0,1,2)
is a unit at recovered p, so this triple really
has rank three. Recover a=v₁/v₃, β=v₂/v₃;
the product v₀=v₃ aβ is checked, as are
the true pure distinctions 0,1,a and the
needed coefficients of P. The recovered S
and old affine fitting are checked exactly
in the corresponding full monic quotient.
Neither d₁ nor v₃ was presumed live in
the earlier projection; they are consequences
of exact arithmetic on D₆₀.

For these and subsequent unit checks one may use
**one good residue place of the irreducible base
field K=Q[z]/D₆₀**, rather than the entire
reduced product at that prime. The replay selects
the irreducible factor of D₆₀ of degree 36 at 103
or degree 31 at 227, verified by exact finite-field
factorization. Since D₆₀ is irreducible over Q,
a nonzero residue of an original element or
multiplication determinant at this good place
proves it is nonzero in K and hence remains
nonzero at every original embedding. All
denominators used in constructing each expression
are first checked nonzero at that place. Above K
we retain the **entire monic basis of every
successive parameter quotient** (e.g. all first
ghost roots and all paid fifth roots). Thus relative
norms are checked for all original assignments,
rather than selecting one parameter root over K.
No integral reduction of a tableau coefficient is
involved; only algebraic clock expressions are
reduced. Determinants at the finite place use
ordinary checked nonzero pivots, not assumptions
on the original tableau's pivots.

## 3. Shared marked setup and the constant-slope debit

Use [the actual grade-six setup and definitions](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-fourth/README.md#3-actual-grade-six-pureghost-reads-through-fourth),
which hold for an arbitrary live-G first weighted
fourth, prior to imposing C(1)=0 there. In particular
R₀=XS, J=I(XR₀), M_P=I(X²P), H=XJ₄(zX), and
E=NW(XR₀)−W(J). The genuine quartic error is K₀(X)G.
The pure six-site direction L and cubic-times-G
give the dimension-five grade-six space. On the
four actual pure samples the three interpolants
A,O,T fit H/γ, −J/γ, M_P/γ, respectively.
Thus D=L−A(X)G has zero through fourth, and
\[
 E=O(X)G+\varepsilon D,\qquad
 N(X^2V)+W(M_P)=T(X)G+\nu D .
\]
Further K(XV) belongs to the same actual Z₆:
the weighted part has the paid quartic commutator
budget; the G part is from N(XG)∈Z₅,
X Z₅⊂Z₆ and N(X²G),N Z₅∈Z₆.
It vanishes through the fourth by the true zero
diagonal and V's zero prior prefix. Consequently
**K(XV)=ηD** for a scalar η. These sample and
flag statements introduce no new clock hypothesis.

If a ghost r is immediately after the fourth,
the known true first-ghost cubic is
F=C(B+X−1)−(X−1)B². The replay guards its
leader and all B(r), A(r) over its full
monic cubic. Its actual d_r=C(r)/B(r),
and its E/G and NX²V/G values are K₀(r)
and B(r)+(r²−1)d_r. These pin ε,ν as in
the live-G fourth proof. At this same row,
using K V=0 and the two live columns
(fourth 1 and r) gives
\[
 K(XV)_r/G_r=(1-r)d_r^2,
 \qquad \eta=(r-1)d_r^2/A(r).
\]
This holds also at a numerical contact;
no r−1 denominator is used.

*If another ghost s is before a*, use verbatim the
[shared two-ghost equations](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-fourth/README.md#first-ghost-r-immediately-after-b).
Their analytic factor at s=r uses only that the two
physical ghost numbers are distinct, and the actual
old, fourth, and first-ghost row formulas. In particular
it does not use C(1)=0. The same two remaining
quadratics have no common root in this D₆₀ tower.

*If a immediately follows r*, the actual pure R₀ and
XR₀ rows and N²V give d, p_b, t as in that same proof.
Here γ=G_a/w_a, u_a=γ−P(a), g_a=B(a)γ−IP(a),
j_a=C(a)γ−I²P(a); p_b is the actual fourth V tap
divided by w_a, and t=(j_a−d g_a)/B(r)
is its preceding-ghost V tap in the same units.
Use the genuine marked primitive
\[
 p_b+r^2t+a^2d u_a+M_P(a)-T(a)\gamma
             -\nu(H(a)-A(a)\gamma)=0
\]
as the first quadratic. Here the unmarked NV
comparison need not give an independent scalar;
**it is not used** for the contradiction.
Instead in K the actual (a,r) coefficient is
(a−r−d−d_r)N_(a,r), because the physical
ghost r is adjacent to a. Together with K V=0
and the diagonal K_aa=−d², this gives
\[
 K(XV)_a/w_a=(1-a)d^2 u_a+(r-1)(a-r-d-d_r)t .
\]
It must equal η(H(a)−A(a)γ). This is a genuine
cubic in γ because d is affine and t has degree
at most two. The quadratic leader is live and
the commutator cubic is a unit throughout the
full quadratic quotient. No assumption on d,
d_r, or any tap being nonzero is used.

*If a immediately follows fourth, before a ghost*,
the [actual adjacent-fifth quadratic and two ghost rows](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-fourth/README.md#pure-fifth-a-immediately-after-b-before-any-ghost)
apply without modification. The exact D₆₀ replay
checks the full quadratic guards on g_a and the
pure D row. It then proves the degree-four and
degree-five equations at the first arbitrary
ghost have no common root. No third chronology
is unrecorded: the census accounts for all later
physical slots up to the first two events.
This concludes the constant-B exclusion.

## 4. Exact reproduction and native scope

Run **python3 check.py** with SymPy and python-flint.
Its default good place is 103; independently run
**python3 check.py --prime 227** for the second.
The exact determinant/resultant factorization is
recomputed before selecting the base place.
Both complete arithmetic receipts and all actual
formal leading-degree caps are included.

`RKCert/ReviewedNative/DIRK11LiveGConstantB.lean`
checks the four weighted moment columns, rank-one
cofactor relation, and exact adjacent marked
commutator identity over commutative rings.
The actual rooted flag/census reasoning and the
finite-free characteristic-zero exclusion are the
separate proof above; no unrestricted native stage
endpoint or ring-wide arithmetic exclusion is claimed.
