# The five-stage residual proof at every order

The order-five residual proof extends to show that an explicit method
of order \(p\ge5\) has at least \(p+1\) stages. This is a short proof
of an established bound. It applies to the factorial-cleared
rooted order conditions over any nonzero commutative unital ring.

The proof applies the order-five argument to the functional
\(\mathbf v\mapsto\mathbf b^{\mathsf T}\!A^{p-5}\mathbf v\). For an
explicit tableau of width \(p\), this functional sees only the first five
stages. The additional unary roots replace ordinary integration by a
Beta-weighted integral. The [earlier contradiction proof](https://github.com/dzhang314/RKResearch/blob/a61c350d370562986d2a4e025bb1bebfb3050ef9/ai-generated/lower-bounds/erk-weighted-five-stage-barrier.md#L8-L92)
is preserved at its original revision. The direct version below separates
the retained conditions from the final obstruction.

## Linear test problems suffice

For \(p\ge5\), the \(p+1\) stage lower bound needs only the order
conditions for words in \(A,C\) applied to \(\mathbf1\). These are
the conditions detected by the same
[time-dependent linear systems](../research/DIRK-LINEAR-WORD-BOUND.md#which-odes-detect-the-conditions)
as in the DIRK lower bounds. No nonlinear tree condition is needed,
including over a nonzero commutative unital ring. The
[Lean proof](../lean/RKCert/ReviewedNative/ACWordERKSpine.lean) reuses the
existing sparse spine obstruction.

In the [direct proof](../research/erk-stage-barriers-and-accuracy-writeup/rk-stage-barriers-and-accuracy.tex#L261-L336),
the tall condition forces \(s\ge p\). To exclude equality, the
functional \(L(\mathbf v)=\mathbf b^{\mathsf T}\!A^{p-5}\mathbf v\)
uses only the first five coordinates. After identifying \(A\mathbf1\)
with \(C\mathbf1\), the eight words of length at most three cost at most
order \(p-1\). The remaining
moment pairings and annihilations use the four order-\(p\) weights
of \(A^4\mathbf1,A^2C^2\mathbf1,ACA^2\mathbf1,AC^3\mathbf1\)
under \(L\). The final identity shows that the two further order-\(p\)
weights \(L(C^4\mathbf1)\) and \(L(C^2A^2\mathbf1)\) cannot both
equal their exact values \(24/p!\) and \(12/p!\).

The weighted moment identities themselves need no triangularity.
Explicitness and \(s=p\) supply the restriction to five coordinates
and the unit subdiagonal product from the tall condition. At
\(p=5\) the two held-back values are \(1/5\) and \(1/10\).

## The twelve retained conditions are attainable at every order

For $p\ge5$, every nonzero commutative unital ring in which $p!$
is invertible admits an explicit $p$-stage tableau satisfying all
twelve retained weighted conditions of the direct proof. Thus its
intermediate conclusions do not rely on a set of conditions that is
already inconsistent. This witness is not a method of order $p$.

It suffices to build the first five stages. Fix their row sums by
$$
 x\coloneqq 1/p,\qquad y\coloneqq 2/p,\qquad z\coloneqq 3/p,\qquad
 C_*\coloneqq\operatorname{diag}(0,x,y,1,z).
 \tag{1}
$$
Choose the two rows $\mathbf u^{\mathsf T},\mathbf v^{\mathsf T}$
by quadrature of cubics at the indicated nodes:
$$
 \begin{aligned}
 u_2&=0,&
 \mathbf u^{\mathsf T}\!C_*^j\mathbf1&=\frac{j!\,p!}{(p-4+j)!},\\
 v_5&=0,&
 \mathbf v^{\mathsf T}\!C_*^j\mathbf1
 &=\frac{j!\,p!}{(p-3+j)!}
 \qquad(0\le j\le3).
 \end{aligned}
 \tag{2}
$$
The unconstrained coordinates in each row solve a Vandermonde
system with unit node differences. In particular,
$u_5=2p^3(p-4)/(3(p-3))$ is a unit.

Build the strictly lower triangular five-stage block $B$ with
$B_{21}=x,\ B_{32}=y,\ B_{31}=0$, and choose the second and
third entries of row four to be $-p(p-3)/2$ and $p(p-2)/4$.
Set its first entry by the row sum 1. Now choose entries 4, 3, 2
of row five in that order so that
$\mathbf u^{\mathsf T}\!B=\mathbf v^{\mathsf T}$ in those columns;
each new entry has the same unit coefficient $u_5$.
Set the first entry of row five by the row sum $z$.
The remaining first-column identity then follows from
$\mathbf u^{\mathsf T}\!C_*\mathbf1=\mathbf v^{\mathsf T}\!\mathbf1$.

For $p=5$, use the output row $\mathbf u^{\mathsf T}/p!$.
For $p>5$, use that row as the first five entries of stage six,
followed by single subdiagonal entries equal to 1 in all later rows.
Use the output weight row $\mathbf e_p^{\mathsf T}$. In either case
$p!L=\mathbf u^{\mathsf T}$ on the first five coordinates and
vanishes on all later ones.

For verification, the quadratures and
$\mathbf u^{\mathsf T}\!B=\mathbf v^{\mathsf T}$ pay for all
conditions involving only clock powers or a leading $B$ followed
by a clock power. The other five checks, with $p!L$ in place of
$L$, are
$$
 \begin{aligned}
 \mathbf u^{\mathsf T}\!C_*BC_*\mathbf1&=3p,&
 \mathbf v^{\mathsf T}\!BC_*\mathbf1&=p,&
 \mathbf v^{\mathsf T}\!C_*BC_*\mathbf1&=3,\\
 \mathbf v^{\mathsf T}\!BC_*^2\mathbf1&=2,&
 \mathbf v^{\mathsf T}\!B^2C_*\mathbf1&=1 .
 \end{aligned}
 \tag{3}
$$
The third and fourth entries of $BC_*\mathbf1$ are $2/p^2$ and $1/2$.
The fifth is $z^2/2$: the identity
$\mathbf u^{\mathsf T}\!BC_*\mathbf1=\mathbf v^{\mathsf T}\!C_*\mathbf1$
and (2) give this because $u_2=0$ and $u_5$ is a unit. Thus
$$
 2BC_*\mathbf1-C_*^2\mathbf1=-p^{-2}\mathbf e_2.
 \tag{4}
$$
Since $u_2=v_2=0$, the first three identities in (3) follow
directly from the clock moments. The quadrature also gives
$v_3=p^3(p-3)/(2(p-2))$ and $v_4=2p/(p-2)$. Substitution
shows that column 2 of $\mathbf v^{\mathsf T}\!B$ is zero and
column 3 is $p^2/2$, giving the last two identities by (4).

The two omitted weighted residuals are
$2(p-4)(p-3)/(p\,p!)$ and $(p-4)(p-3)/(p\,p!)$, respectively.
For the first, evaluate the quartic clock moment by reducing
$t^4$ modulo the polynomial with roots at the four nodes of
$\mathbf u^{\mathsf T}$. The second is half the first by (4).
Both are units.

## One rank argument for orders five and seven

The linear word conditions through odd order \\(2m+1\\), for
\\(m\\ge2\\), require at least \\(3m\\) explicit stages. Thus six and
nine are the lower bounds at orders five and seven. The same
proof counts \\(m+1\\) clock columns, \\(m-1\\) defect directions at
each end, and one extra dimension from a reverse row or the
last live coordinate. The tall word makes \\((2m+1)!\\) a unit,
so over a nonzero commutative ring we may count ranks in a
maximal residue field.

The forward defect and the two reverse rows are
\\begin{equation}
 \\begin{aligned}
 \\mathbf q&\\coloneqq 2AC\\mathbf1-C^2\\mathbf1,\\\\
 \\mathbf r_1^{\\mathsf T}&\\coloneqq\\mathbf b^{\\mathsf T}(A-(I-C)),\\\\
 \\mathbf r_2^{\\mathsf T}&\\coloneqq
      2\\mathbf b^{\\mathsf T}\\!(I-C)A-\\mathbf b^{\\mathsf T}\\!(I-C)^2.
 \\end{aligned}
\\end{equation}
Start the forward space at zero and the backward space at
\\(\\operatorname{span}(\\mathbf r_1^{\\mathsf T})\\). At each step
adjoin the \\(A,C\\) advances and \\(\\mathbf q\\) in the forward
space, and the right \\(A,I-C\\) advances and \\(\\mathbf r_2^{\\mathsf T}\\)
in the backward space. Stop after \\(m-1\\) steps.
In the word model \\(C\\) multiplies by \\(x\\) and \\(A\\) integrates
from zero, so \\(\\mathbf q\\) has scalar model zero.
The two reverse rows have zero scalar pairings by integration by
parts with weights \\(1\\) and \\(1-x\\). Each space uses words of
length at most \\(m\\). Thus the backward space annihilates the
forward space and all clock columns through degree \\(m\\);
likewise \\(\\mathbf b^{\\mathsf T}\\!C^i\\) annihilates the forward
space for \\(0\\le i\\le m\\). All these pairings cost at most
\\(2m+1\\).

**Both ends gain rank.** If a space invariant under a strictly
triangular \\(N\\) and diagonal \\(H\\) contains \\((2N-H)H\\mathbf v\\),
then it contains \\(H\\mathbf v\\). Indeed \\(H(H-2N)\\) is invertible
on the coordinate subspace where \\(H\\) is nonzero. It preserves
the intersection of that subspace with the invariant space, so
its inverse preserves the intersection too. A forward stall
would therefore put \\(C\\mathbf1\\) in the forward space, against
its ordinary read \\(1/2\\). Apply the same argument to the
transposed backward space: a stall would put
\\(\\mathbf b^{\\mathsf T}\\!(I-C)\\) there, again with read \\(1/2\\).
Each end gains at least \\(m-1\\) dimensions.

**The last dimension.** The literal first coordinate separates
the constant clock column from the positive powers and forward
defects. If \\(\\mathbf r_1^{\\mathsf T}=0\\), let \\(t\\) be the
last index with \\(b_t\\ne0\\). Strictness gives \\(c_t=1\\); all
backward rows then vanish at \\(t\\), so we may also adjoin
\\(\\mathbf e_t\\) to the columns. In either case, probing a relation
among these columns modulo the forward space with
\\(\\mathbf b^{\\mathsf T}\\!C^i\\), \\(i=0,\\ldots,m\\), gives
\\(\\sum_{j=1}^m a_j/(i+j+1)\\) constant. Clearing denominators
after subtracting the constant gives a polynomial of degree at
most \\(m\\) with \\(m+1\\) roots. Evaluating it at the denominator
roots gives every \\(a_j=0\\). In the endpoint case the constant
is the coefficient of \\(\\mathbf e_t\\) times \\(b_t\\ne0\\).
The annihilating rows and columns therefore use at least
\\((m+1)+(m-1)+(m-1)+1=3m\\) dimensions.

This is the same reverse mechanism as the five-stage proof:
\\(\\mathbf b^{\\mathsf T}\\! A(I-C)-2\\mathbf b^{\\mathsf T}A^2
=-\\mathbf r_2^{\\mathsf T}+\\mathbf r_1^{\\mathsf T}(I-C)
 -2\\mathbf r_1^{\\mathsf T}\\!A\\).
Order seven buys one more rank step at each end. No nonlinear
test or positivity assumption enters this exact argument.
See the
[Lean rank budget](../lean/RKCert/ReviewedNative/Chronological/WordRankBudget.lean)
and the [nine-stage witness](../research/erk-seven-factorial/README.md).
The real near-order estimate on \\(\\delta M^2\\) is different:
it uses positivity of the limiting moment matrix and a square
moment after the leading stages collapse.
