# DIRK14, width 19: the M₄ surplus hides every physical cubic state behind local masks

This is a real branch theorem, **not** a new stage lower bound. The
candidate is an ordinary real lower-triangular order-fourteen RK tableau
with 19 stages, C(2), true terminal clock 1, and its one double ordinary
gain at E₉→E₁₀. It gives intrinsic structure and a further necessary
chronology in the largest local reverse core. The existence of such a
tableau is not settled here.

## Exact input from the terminal chart

Grades are rooted size minus one. Eⱼ is the actual numerical-stage
space through grade j, and Fⱼ is the zero-polynomial-model subspace.
We use the following previously isolated chart, stated explicitly so
the result is independent of any wider saturation claim:

* The first forward row is zero, c_s=1 and b_s≠0 at the literal last row,
  e_s∈E₇, f₆=5 and f₇=6. F₆ is zero at both literal endpoints.
* The actual ordinary ranks E₇,…,E₁₁ are 14,15,16,18,19. The rank of
  E₆ is 12. In particular M₃,…,M₆, with
  Mⱼ=Ann(E_(13−j)), have dimensions 1,3,4,5. Since e_s∈E₇,
  all these rows vanish at s, and M₇⁰=Ann(E₆)∩{z_s=0} has dimension six.
  Indeed e_s∉E₆: a grade-six model would have zero value at zero and
  vanish under the six independent x(1−x) moments, contrary to b_s≠0.
* Use the literal reversed chronology, N the reversal of A transpose,
  y=1−c, Y its diagonal matrix, and v the original b column in that
  chronology. The first true reflected errors vanish:
  Nv=Yv, N(Yv)=Y²v/2. In particular the genuine d=N(Y²v)−Y³v/3
  spans M₃, being nonzero as below.

No sign condition at individual stages, no zero-weight convention,
no monotone-clock assumption, and no assertion of a reverse RK method
is used. Multiplication by Y and application of N advance each genuine
Mⱼ by one. Reaching M₇ from terminal-zero inputs still gives rows
in M₇⁰: the first reversed row of N has no earlier inputs, and the
inputs there vanish. The reversed ordinary quadrature is exact through 13.

For a polynomial P of degree m, the primitive error
N(vP(Y))−v(JP)(Y) belongs to M_(m+1) by genuine scalar integration by
parts, where J integrates from 0. All applications through M₇ in this
proof are terminal-zero (the true reversed origin has y=0 and the
normalized first row of N is zero, by Nv=Yv and b_s≠0). Likewise
K_N=YN−NY−N² applied to vP(Y) gives an M_(m+2) error, by applying the
primitive identities twice and using yJP−J(yP)=J²P. On marked pure
inputs K_N advances by two. These are linear chronological reads;
we never multiply two arbitrary reverse marked rows.

## 1. Reconstructing the single-head local core in this chart

Let U⊂M₆ be its maximal Y-invariant subspace. First neither M₆ nor M₇⁰
is invariant. Here and below a local match at a label means a match
on **all physical rows seen at that label**, not on representatives
or on the pooled values. For any invariant W inside M₇⁰ the vector
space splits over the numerical clock blocks; its localized elements
have zero sum because they annihilate 1. At a label with nonzero
pooled v, v cannot match W on that entire block. At least three nonzero
labels have nonzero pooled v: otherwise the square of x times the
product of at most two nonzero factors would have zero quadrature and
strictly positive integral. Hence three chronological detection events
exist, ordered by the first prefix failure of each distinct nonzero
label. Choose the first three, with clocks a,b,u, and the prefix
ending at the third. At each event take a functional on the data of
its own clock up through that event that kills W and is 1 on v. This
exists by the first-failure definition, even for signed pooled masses.

For P=x(x−a)(x−b)(x−u)T with deg T≤2, the whole vP prefix matches a
member of W: use zero at 0 and the three detected labels, and a fixed
local matching element times P at each other label. The same linear
choice of element works simultaneously at all earlier rows. If W=M₆
were invariant, subtract the match, then advance: N is causal, the
subtracted vector is zero through the full prefix, and the error
relative to v JP lies in M₇⁰. The three detecting linear functionals
read exactly the three primitive values of JP from that error, up
to sign, and kill W. The three primitive values have rank three:
simultaneous vanishing would give JP four double zeros at
0,a,b,u with degree at most seven, forcing T=0. This gives the
impossible rank 3 in M₇⁰/M₆ of dimension one. With W=M₇⁰ invariant,
choose T so the same linear match lies in M₆; this costs at most one
linear constraint. Then the detected three primitive values must
vanish since the error is in W, the same contradiction. Identical
outgoing reasoning for any invariant W⊂M₆ gives dim W≤3.

Thus M₇⁰=M₆+Y M₆. Over the reals use the Euclidean complement to U
within M₆, of dimension n=5−dim U. On that complement the compression
of Y is self-adjoint, and its escape to (M₆+Y M₆)/M₆ has one row ℓ.
The ℓ-dual vector for this symmetric compression is cyclic:
otherwise the orthogonal complement of its Krylov span would be
invariant under the compression and kill ℓ, hence be Y-invariant
inside M₆, contrary to maximality of U. Choose q orthogonal to the
first n−1 vectors of that cyclic Krylov basis. It is nonzero, its
powers q,Yq,…,Y^(n−1)q stay inside the complement, and Yⁿq leaves M₆.
A dependence before the escape would make the span of those powers
invariant before the escape, so there is none. Write k=dim U. We get

    M₆ = U ⊕ q P_(4−k)(y),   M₇⁰ = U ⊕ q P_(5−k)(y).

Here P_j means polynomials of degree at most j, and P_j=0 for j<0.
The q row can be and is chosen orthogonal to U node by node. It needs
at least 7−k distinct supported numerical labels; otherwise M₇⁰
would already be invariant by interpolation. Comparing Y Mⱼ and
Mⱼ inside M_(j+1) shows successively

    Mⱼ ⊂ U ⊕ q P_(j−2−k)(y)   (j≤6).

Indeed multiplying a head polynomial by y must again fit inside the
old degree cap. On at least 7−k q labels the difference of the two
candidate polynomials vanishes; the degree in question is at most
5−k. Nodewise orthogonality separates the U part. Equal dimensions give
the displayed form exactly for M₄ and M₅. If k=3 then M₄=U, but the
same outgoing proof with two detectors and P=x(x−a)(x−b)T, deg T≤1,
puts rank two in M₅/U of dimension one. Here deg P≤4 and JP has
three double zeros only if zero, so that test is paid. Consequently
k∈{0,1,2}.

## 2. Forward cubic and the joint reverse projection

Let h=Ac²−c³/3 in original forward numbering. Use the same name for
its reversed coordinate column when paired with a reverse row.
It is an actual F₃ vector. In particular v h∈M₃, and if z∈M₄,
z h (coordinatewise multiplication) belongs to M₇⁰ by the original
rooted grade pairing: testing h times an E₆ input costs at most 9,
and z∈Ann(E₉). Its terminal entry is zero. No reverse product
closure is inferred.

The whole U is invariant under multiplication by h. To see this,
split u∈U over the numerical labels. At any one label its product
with h remains localized and lies in M₇⁰. A nonzero q polynomial
of degree ≤5−k cannot vanish at all ≥6−k other supported labels.
Thus a localized member has no head part and u h lies in U.
The diagonal multiplier by h is symmetric as well as commuting
with Y, so q chosen orthogonal to U has q h orthogonal to U.
This also applies to every Y^j q. For 0≤j≤2−k, Y^j q belongs to M₄.
Consequently q h=q Q(y) for a polynomial Q, initially of degree ≤5−k,
and y^j Q has a representative of degree ≤5−k on q support for
every such j. Comparing the shifts in succession lowers the degree
by one each time: after each previous reduction, the next difference
has degree at most 6−k and vanishes at ≥7−k different labels.
Thus deg Q≤3 for all k, including the minimum supported label count.

U now splits over joint (y,h)-blocks. Within each use earliest
chronological pivots in a row echelon basis for U, cancel the pivot
values and delete those coordinates. Write π for this onto quotient
map, E for its zero-insertion section, and T=I−Eπ. Its image is U;
it commutes with both diagonal multipliers. All these operations
respect chronology (no correction uses a later pivot). N'=πNE is
lower triangular, and v'=πv, q'=πq are genuine quotient columns.
The full sum of πz equals the full sum of z, since we subtract
a member of U and delete only zero coordinates; the sum of every
member of U is zero. The same holds with any polynomial in y.

Define the actual contrast θ=v(Q(y)−h). After projection,
θ'=v'(Q(y)−h') and q'h'=q'Q(y). Thus θ' is supported **only
at q'-zero physical retained coordinates**, without any
division by v or a claim that q is nonzero only on weighted stages.
Here h' is the diagonal entry carried by the retained coordinate.
The q' notation does not presume any sign.

Composition gives

    N'π−πN = −πNT,
    K_(N')π−πK_N = π(−YNT+NTY+NTN+N²T−NTNT).

All primitive differences on the right have range in πM₅, and all
commutator differences have range in πM₆, since T projects into U⊂M₄.
Hence, for every deg P≤3,

    N'(θ' P(y))−v' J(QP)(y) ∈ q' P_(5−k)(y),

and for every deg P≤2,

    K_(N')(θ' P(y)) ∈ q' P_(5−k)(y).

To check the budget directly before quotienting, vQP has degree
≤6 for a primitive and ≤5 for a commutator. The other term
(vh)P starts at true M₃, so costs no more than M₆ and M₅,
respectively. The one/two advances meet M₇⁰ in both cases.
All Y-polynomial multipliers commute with π. This proves both
assertions without any repair of D₁ or D₂ on the projected bank.

## 3. The two clean departs force Q=0

The scalar moments of θ' against powers through degree 10 are I(QP):
v is exact through degree 13 and vh annihilates E₁₀, and π sums are
exact. If Q≠0 there are at least two distinct nonzero y labels in the
physical θ' support. Otherwise take S=x or x(x−a) vanishing on
that whole support, test with Q S² of degree ≤7, and obtain the
false I(Q² S²)=0 over the reals.

At the true first θ'-active nonzero clock a, input xθ' is zero
strictly earlier and has nonzero pivot. Its commutator vanishes at a
since q'=0 there. That commutator at the pivot equals −N'ᵢᵢ² times
the input, so the diagonal is zero. Then the three primitive inputs
xθ',x²θ',x³θ' give J[xQ](a)=J[x²Q](a)=J[x³Q](a)=0, because
v'_i≠0 at a nonzero θ' entry. At the first θ'-active clock t
distinct from 0,a, input x(x−a)θ' gives the same diagonal refund,
and x(x−a)θ',x²(x−a)θ' give the analogous two moments at t. There
is no assumption that either is the first physical occurrence of
that numerical clock, or that repeated weights elsewhere agree.

Scale a to 1 (either sign allowed). By the first three moments,
Q(a x) must be proportional to 35x³−60x²+30x−4 by the
three-dimensional fixed x dx Gram. The two second moments, after
canceling nonzero powers of t/a and t/a−1, are

    35 z²−44 z+12 = 0,     30 z²−35 z+8 = 0,    z=t/a.

Six times the first minus seven times the second gives 16−19z=0;
at z=16/19 the first numerator is −84. This is impossible,
so Q=0 and qh=0. To conclude about vh, use the head cap separately:
vh∈M₃⊂U+q P_(1−k) gives π(vh)=q'L. With Q=0 we have
θ'=−π(vh)=−q'L, but θ' is supported only at q'-zero coordinates.
Thus θ' is identically zero, π(vh)=0, and **vh∈U**. In particular when k=0 the cubic is jointly hidden
from b and q. When k=1 or 2 a nonzero visible cubic can persist
only within U on its local nonzero-h amplitude blocks.

## 4. Each nonzero cubic clock-amplitude indicator is genuinely pure

Let D be the indicator of any one joint (c,h) block with common
c and **nonzero** h=μ. It avoids the true origin and terminal,
because h is zero at both. It is annihilated by q P_(5−k)
and by U: qh=0 gives q=0 there, and U splits over the joint blocks,
with each local element summing to zero. The pooled ordinary mass
there is zero too, because (vh)|block∈U and h=μ≠0.
Thus D∈Ann(M₇⁰)=E₆+span(e_s). Write
D=P(c)+f+λe_s, f∈F₆, deg P≤6. At the true origin P(0)=0.
Pair against b(1−c)c^j, j=0,…,5. The left side is zero by
the local pooled mass, the pure f part is zero by grades,
and e_s has factor 1−c_s=0. Thus the fixed six-dimensional
x(1−x) Gram gives P=0. At the terminal f=0, so λ=0 also.
This proves D∈F₆, not just E₆ or a numerical kernel.

In particular h lies in the maximal forward C-invariant core
U_f⊂F₆. Moreover that core has dimension at most three. The same
outgoing three-detector proof from §1 applies with unit scalar base
and true forward A, F₆, F₇. A local match of the unit on all rows
of any clock would give zero ordinary pooled mass there (true
pure F₆ moments), so the required three distinct nonzero labels
exist; the same compensated P gives three independent J values
modulo U_f at grade seven. Thus the independent indicators above
show that **at most three distinct nonzero (c,h) signatures occur**.
There may be many physical rows per signature. The proof establishes
neither a stage-number improvement nor a bound on their multiplicity.

## Reproduce

    python3 -B scalar_replay.py
    sha256sum -c SHA256SUMS

The replay checks the quotient expansion and all scalar identities exactly.
The chronological bridge, symmetric compression and rooted grade
applications are mathematical. No end-to-end native Lean theorem
or order-fourteen tableau construction is claimed.
