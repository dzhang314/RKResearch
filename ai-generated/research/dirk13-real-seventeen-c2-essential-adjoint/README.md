# The C(2) remainder at 17 real stages has f₆=5 and cannot have D₁=D₂=0

Let an ordinary real, physically lower-triangular, 17-stage RK scheme
have rooted order 13, and suppose C(2), i.e. c=A1 and Ac=c²/2.
Under the independent [full nine-read chronology](../dirk13-real-nonc2-three-reverse-clocks/README.md)
and [small-support signed flag theorem](../dirk13-real-seventeen-forces-c2/README.md),
the following are necessary:

    f₃=1, f₆=5, f₇=6;
    dim E₆,…,dim E₁₀ = 12,13,14,15,16;
    at least one of the genuine signed D₁,D₂ does not vanish.

The f₆≤5 inequality is independent of these two new theorems.
The f₆=4 alternative is excluded below by a *forward* use of
the nine-read chronology, not an unargued equality assumption.
This leaves an unrestricted C(2) branch, not a new integer bound.

## Ordinary forward grade six: the previously allowed value four

The true first stage is c₁=a₁₁=0, since the first coordinate of
C(2) says a₁₁²=a₁₁²/2. Each forward pure is zero at that row.
In C(2) the only possible pure grade-three head is
h=Ac²−c³/3 (the quadratic defect and its A,C descendants vanish);
h≠0 by the first nonzero proper clock: from the two alleged true
identities on c,c² its diagonal would have to be c_i/2 and c_i/3.
There is a nonzero proper clock by the scalar quadrature. Thus
f₃=1, and three strict forward pure gains give f₆≥4.

If f₆=4, the [grade-six equality theorem](../../lower-bounds/proof-dependencies/dirk_universal_grade_seven_surplus_and_grade_six_terminal_head_20261123.md)
yields F_j=hP_(j−3)(c) at grades 3,4,5,6. There are at least
four distinct nonzero-head labels because these columns at grade
six have rank four. Thus in FORWARD physical order set

    N=A,      Y=diag(c),      v=1,      d=h,      L(z)=bᵀz.

This is an actual instance of the nine scalar/head reads: scalar
residual N(Y^kv)−vY^(k+1)/(k+1) is zero for k=0,1, equals h
at k=2 and lies in F_(k+1)=dP_(k−2) for k=3,4,5.
N(Y^m d) is a genuine pure in F_(m+4)=dP_(m+1), m=0,1,2.
The first chronological row truly is zero at Y=0 with v=1.
The signed scalar functional satisfies L(vX^k)=1/(k+1) for
0≤k≤12 and L(d)=L(Yd)=0.

For precision the high-support chronology was phrased with L=ordinary
summation for the reverse specialization. Its local results are
the displayed nine vector identities at successive scalar/head
pairs, linear in incoming pair values; their eliminants contain
neither L nor a weight. The only uses of summation are:
(i) the scalar site count, where the pooled site mass is now
Σ_{i:Y_i=z} b_i v_i and its ≤6-site hull square still contradicts
the positive integral; and (ii) the monomial ending d=κvY^k or
Yd=κvY^(k+1) (κ≠0), which contradicts respectively L(d)=0 or
L(Yd)=0 and the nonzero exact scalar monomial moment.
The local same-clock shears/folds are used only on the nine
vector reads. The TRUE unchanged pair is used in (i),(ii);
alternatively transport L contragrediently through any shear,
since it commutes with Y. No inference is made about the value
of L at an individual sheared row. All labels with nonzero L(v)
mass really have physical scalar support. Therefore the complete
chronological contradiction applies, including a clean subsequent
row at an already dirty numerical clock. This excludes f₆=4.

Independently, f₆≥6 would give dim E₆≥13 by P₆ separation from F₆
at 6+6=12, whence four strict gains force E₁₀ full with unit gains.
The [saturated endpoint theorem](../../lower-bounds/proof-dependencies/dirk_reverse_quotient_independent_audit.md)
gives e_s∈E₆, c_s=1, a_ss=0, b_s≠0 (a zero last weight could
be trimmed to the impossible sixteen). Write e_s=H(c)+f, f∈F₆.
The true origin gives H(0)=0. Pair with (1−X)H/X, degree ≤6:
the true endpoint value is zero yet ∫ X(1−X)(H/X)²>0 unless
H=0. Then e_s is pure against 1, contrary to b_s≠0. Thus
f₆≤5 without using either of the new nine-read results. We have f₆=5.

## Both true signed adjoints would give the impossible opposite minimal flag

Assume D₁=D₂=0. Last-stage trimming gives b_s≠0, and the actual
last column equations give a_ss=y_s and a_ss y_s=y_s²/2 for
y_s=1−c_s. Hence y_s=0=a_ss. Reverse the physical ordering:
v=b,Y=diag(1−c),N=Aᵀ in this order has a zero first row. Write
M_j⁰ for genuine terminal-zero signed pure rows at marked grades
≤j, including the scalar primitive residuals and their
descendants. All primitive, commutator and marked descendants
used here are terminal-zero because N has zero first row, Y is
zero there, and Jp(0)=0. Their membership is in the *actual*
one-mark filtration; no product of two arbitrary one-mark rows
is used.

Delete the true forward origin and true terminal physical coordinate
from both sides, leaving 15 coordinates, whether or not numerical
clocks repeat elsewhere. Three elementary restriction facts matter:

* F₆ vanishes at the origin. A pure in F₆ supported only on the
  terminal has b_s f_s=0 from its constant test, so restriction
  of F₆ to these 15 coordinates is injective. We do **not**
  assume every individual f vanishes at the terminal.
* M₆⁰ vanishes at the terminal by definition. Any such covector
  vanishing on the 15 interiors is supported only at the origin;
  it kills the true all-ones vector and hence is zero. Its
  restriction is injective, without using b₁≠0.
* The scalar bands c P₅(c) and b(1−c)P₅(c) have nonsingular
  cross-pairing ∫ x(1−x)P₅Q₅ of rank six. Omitting the endpoint
  coordinates leaves that pairing unchanged. The forward pure
  F₆ is orthogonal to the reverse scalar band: at the origin
  F₆ is zero, at the terminal the reverse band is zero. Reverse
  M₆⁰ is orthogonal to the forward scalar band for the complementary
  reasons; F₆ and M₆⁰ are orthogonal for the same endpoint reasons.
  Each full pairing is paid at 6+6=12, not grade thirteen.

Thus 15≥5+6+dim M₆⁰, so dim M₆⁰≤4. Explicitly the forward scalar
band plus F₆ has restricted dimension 6+5 by pairing against the
opposite Gram; M₆⁰ annihilates it and injects on that restriction.

The [reverse quotient no-stall proof](../../lower-bounds/proof-dependencies/dirk_reverse_quotient_independent_audit.md)
applies to these terminal-zero spaces. Write d=D₃. If d vanished,
the earliest nonzero coordinate of Yv exists by sum Yv=1/2;
D₂=D₃=0 would force the same diagonal to equal y_i/2 and y_i/3.
It is terminal-zero. If M_j⁰=M_(j+1)⁰ at j=3,4,5 then N,Y
preserve that numerical space W (terminal-zero is preserved),
d belongs to W and summation kills W. Project off W in a
same-site pivot basis: Y remains diagonal, N causal and the
quotient Yv is nonzero by the same summed moment. D₂=0 and d∈W
again force y_i/2=y_i/3 at its first nonzero coordinate.
So each gain is strict and with the rank-four cap the dimensions
are exactly 1,2,3,4. This supplies all hypotheses for the signed
[high-support](../dirk13-real-nonc2-three-reverse-clocks/README.md)
and [low-support](../dirk13-real-seventeen-forces-c2/README.md)
contradictions, including their terminal-zero projected branch.
Thus D₁=D₂=0 is impossible.

## The ordinary staircase and the grade-seven payment

In particular E₁₀ is not full: D₁ and D₂ both kill it at rooted
order thirteen. With f₆=5 the genuine scalar/pure decomposition
and its degree-six Gram give dim E₆=7+5=12. Four mandatory strict
gains to E₁₀ of dimension at most 16 therefore give precisely
12,13,14,15,16. To separate P₆ from F₇ one must NOT use a degree-six
test at grade seven. If H(c)∈F₇ with deg H≤6, the zero origin
gives H(0)=0, and H/X has degree ≤5. The signed test through
7+5=12 yields ∫X(H/X)²=0; hence H=0. So 13=dim E₇≥7+f₇.
The strict pure increase from f₆=5 gives f₇≥6, proving equality.
