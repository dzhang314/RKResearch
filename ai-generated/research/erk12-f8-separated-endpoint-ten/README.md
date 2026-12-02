# A rational real 20-stage order-ten tableau with a separate silent endpoint

This is a strictly explicit rational 20-stage Runge–Kutta method
with ordinary order **ten, not eleven**. Its literal dense-five
forward bank is clean through rooted size five at its last clock,
but that row is not the truthful primitive of every size-five
input. The reverse scalar endpoint at the same primal clock is
a separate physical stage. The new geometry gives a true
three-dimensional size-six span that does **not** vanish at
primal one. This does not improve the overall real order-eleven
or order-twelve stage bound.

## Genuine forward input and nonliteral final row

Use the first seven literal rows of the
[four-dirty F8 opening](../erk-dense-five-four-dirty-contact),
with rational RK4 seed clocks \(a_F=1/4,\ b_F=3/7\).
Use unscaled first clean clock 1, clean/dirty repeat
\(y=3/2\), and final clean clock \(\theta=2\).
The actual prior clocks and quadratic defects are \(c,d\);
let \(J=L(C^2d)\) and \(R=Lc^4-c^5/5\).
The true prefix alias is
\[
 P(c)+\eta(C-1)(C-y)d=0,\qquad
 P=X(X-1)(X-y)(X-\tfrac12),\qquad
 \eta=(2a_F-1)/a_F .
\]
Set \(\mu=R_1/J_1=38/5\), where the subscript \(1\) here
means the actual first clean receiver at clock 1.
A literal strict eighth row \(w\) is specified by its true
readings on \(1,c,c^2,c^3,d,Cd,C^2d\):
it pays the exact pure primitives through degree three,
annihilates \(d,Cd\), and reads
\[
                  wC^2d=-I_\theta P/(\eta+\mu).
\]
These seven real predecessor columns have full rank.
The monic prefix alias puts the fourth pure power in
this feature span. It therefore contains the cubic
pure powers and all three actual features
\(C^j(Q(c)-d)\) for \(0\le j\le2\), which vanish on
all dirty slots. A cubic is determined by the four
previous dirty labels, and the last three features
have an invertible weighted Vandermonde on the three
actual clean labels \(0,1,y\), where \(Q\) is nonzero.
The displayed prefix alias makes \(R_\theta=\mu J_\theta\).
In contrast to the literal terminal case, \(J_\theta/J_1=-28\)
is nonzero. This is the actual size-six defect of the new row,
not an assumed relaxed polynomial coefficient.

Scale the forward primitive by \(\theta\). The actual
eight-column basis \(1,c,\ldots,c^4,d,Cd,C^2d\)
defines the pure low decoder by exact inversion.
All 17 genuine rooted derivatives through size five
are checked; evaluation at the physical primal 0 and 1
is the corresponding clean coordinate. However \(I_1D_F\)
is not the last full forward row.
On the 20 true size-six deviations \(h\), the exact
two-contact identities are
\[
       h(3/4)=\tfrac{27}{8}\,h(1/2),\qquad
       h(1)=-28\,h(1/2).
\]
Their rank is three, and some \(h(1)\ne0\). The cumulative
ranks on these inputs and the actual \((28,47,83,142)\)
next-size inputs with every immediate child of size at
most five are \(3,5,7,8,9\). Neither rank at size seven
nor the two contact relations are asserted from a preferred
nominal basis; they are checked on every original eligible tree.

## Actual scalar mesh and signed reverse chronology

There are eleven distinct scalar abscissae including 0 and 1 in
the physical reverse clock \(T\). Use the same rational mesh
formula as in the
[three-old lower control](../erk12-f8-three-old-distinct-rational-ten),
but only two actual signed old pairs, with local \(Y=T/a\) and
\(a=1/3\). The repeated physical primal endpoint is unrelated
to a scalar-label repetition. The scalar cardinal rule pays
all \(T^0,\ldots,T^{11}\) exactly, all its weights are nonzero,
and all nine nonendpoints are interior.

The raw old histories are origin and a genuine Euler donor
at local clock 1, copied with opposite weights. Original
negative columns are silent. The scalar \(T=0\) has literal
zero reverse receiving row and silent column; the scalar
\(T=1\) reads only the earlier old origin and is also silent
as a column. The last nonendpoint scalar is the actual
match of the old Euler clock, but need not match its reverse
receiving history. Its column is silent. All scalar
nonendpoints are quadratically honest in the original reverse
primitive, so \(d_R=\mathcal LY-Y^2/2\) is supported only on
the readable old Euler. Write \(f_R=\mathcal Ld_R\),
\(e_R=\mathcal LY^2-Y^3/3\). The first two physical
nonendpoint rows are chosen by the original equations
\(d_R=0,\ e_R=\ell f_R\), where \(\ell\) is forced by the
first row. The two actual values of \(f_R\) determine its
degree-one cofactor after dividing by \(Y/\gamma_i\).
The resulting three original lower reads pay the next two
rows. These first four actual responses specify the true
quartic cofactors of \(\mathcal LY^3-Y^4/4\) and
\(\mathcal L f_R\). An invertible actual five-feature
donor frame then pays every later nonendpoint. An
independent original-input census checks all 31 true
reverse words through four, including the constant.

Use the literal signed transpose
\(T_{ij}=a\lambda_j\mathcal L_{ji}/\lambda_i\) and physical
forward attachment \((I-TE)D_F\).
The scalar primal origin merges into the actual forward
origin. The two actual negative-old columns merge into
their matching silent scalar rows (primal 1 and the last
nonendpoint). Their receiving primal rows are literally
equal on all physical predecessors after earlier merges.
Every outgoing coefficient and full output mass is combined.
The scalar primal-one row is not the forward primal-one
row, and the original true fold count is exactly
\[
                         8+4+11-3=20.
\]
The replay checks all three full receiving row identities,
all actual row sums, strict chronological lower
triangularity, and distinctness of the twenty retained rows.

## Exact elementary weights

The independent leaf-graft/vector and child-partition/
stage-scalar recursions each verify all **1,205** actual
order conditions through ten over the rationals. They agree
on the nonzero exact order-eleven residual of
`[[][][][][[][][][][]]]`, which is between
\(-1.3\cdot10^{-6}\) and \(-1.2\cdot10^{-6}\).
The full exact reduced rational residual is in the
transcript. No floating tolerance is used.

`python3 -B verify.py | cmp - verify.log`;
`sha256sum -c MANIFEST.sha256`.
Requires Python 3 and python-flint. If copied to scratch,
set `RK_RESEARCH_DIR` to the canonical `ai-generated/research`
directory for the pinned prior seven-row exact builder.
