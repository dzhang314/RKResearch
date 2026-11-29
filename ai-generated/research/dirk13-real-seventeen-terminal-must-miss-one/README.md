# A width-17 real order-13 candidate cannot end at the scalar clock one

Assume the [unrestricted remaining staircase](../dirk13-real-seventeen-c2-essential-adjoint/README.md)
and [C(2) necessity](../dirk13-real-seventeen-forces-c2/README.md).
No real order-13 ordinary seventeen-stage tableau has c_s=1.
One can choose an order-preserving representative with D₁=0.
In every such representative a_ss=1−c_s≠0, D₂≠0 and its true
last physical component is b_s(1−c_s)²/2≠0. This is a restriction,
not a proof that a suitable seventeen-stage scheme exists.

In the original chronology let y=1−c, b be a column, and
D_j=Aᵀ(b y^(j−1))−b y^j/j (coordinatewise products).
Physical grade j counts normalized elementary inputs, so rooted
order thirteen pairs b with every ordinary input through grade 12.
D_j kills E_(12−j). The last weight b_s is nonzero by known
16-stage impossibility and triangular tail trimming.

First take A'=A−e_s D₁ᵀ/b_s, with b unchanged. This is causal.
The numerical ordinary inputs through grade 12 stay EXACTLY the
same: by induction on the tree operations, A is only applied
to an input of grade ≤11 in these inputs, and D₁ kills them all;
products of already-unchanged inputs are unchanged. In particular
both c and C(2) are unchanged and the full output order is still
13. Its new first adjoint is zero by direct substitution, so one
may start with D₁=0. Consequently a_ss=y_s.

Suppose now y_s=0. There is at least one reverse row with nonzero
b_i y_i because sum b_i y_i=1/2. Let r be its first in REVERSE
chronology (equivalently the largest such i in forward indices).
It is not the terminal. In forward notation every j>r has
b_jy_j=0; also (Aᵀ(by))_j=0 because its only input indices
k≥j then have b_ky_k=0. Thus D₂ has no entry after r, independently
of its own first nonzero pivot. Take w supported at r,s with

    w_r=−1/(b_r y_r),      w_s=1/(b_s y_r).

Then bᵀw=0 and (by)ᵀw=−1. A''=A+w D₂ᵀ is lower triangular
since every column index in that correction is ≤r and both row
indices are ≥r. It preserves c since D₂ kills the constant, and
D₁''=0, D₂''=0 follow by the two scalar products just computed.
All stage inputs through grade 11 remain identical by D₂ annihilating
E₁₀. In grade 12, the only possible new contribution comes from
A being applied to a grade-11 input: it is a multiple of w. A
product with at least two positive-grade factors has each grade
≤11 and so contributes no change. This is the usual rooted
recursion, not a claim of exact internal grade-12 preservation.
Since b kills w, every actual rooted output through grade 13 is
unchanged. The resulting candidate has C(2), D₁=D₂=0, contrary
to the [essential-adjoint theorem](../dirk13-real-seventeen-c2-essential-adjoint/README.md).
Thus y_s≠0 in the first surgery and already in the original method,
since the first surgery did not move any clock. In a normalized
representative D₂,s=b_s y_s(a_ss−y_s/2)=b_s y_s²/2≠0.

## An independent fixed forward Radau polynomial on this same staircase

Write H=X[1716X⁶−5544X⁵+6930X⁴−4200X³+1260X²−168X+7].
For every real candidate H(c) belongs to the forward pure F₇;
its value is allowed to be the zero vector. Indeed E₇=P₆(c)⊕F₇
in the prior staircase. Subtract the P₆ part of c⁷ to obtain a
monic degree-seven G with G(c)∈F₇. The true first row yields
G(0)=0. Pairing against Q∈P₅ gives ∫ G Q=0, at grade budget
7+5=12. Thus G/X is the unique monic degree-six orthogonal
polynomial for X dX. The six exact moments below identify
G=H/1716. This individual rank consequence does NOT assert every
active numerical clock is a root of H: H(c) is a vector in F₇,
not necessarily zero. If a separate hypothesis makes it vanish
on a coordinate then that numerical clock is a root.

The stock Lean check replays the six scalar moment numerators.
