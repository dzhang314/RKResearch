# Parallel tails cannot promote a minimal fifth- or sixth-order ERK prefix

Fix the stage matrix of a six-stage order-five or seven-stage order-six explicit method. **No purely parallel terminal extension can raise the order by one**, even if every output weight is changed and the new stages have arbitrary clocks. Some six-stage prefixes require at least three new stages even when sequential coupling is allowed. These are fixed-prefix results, not unconditional stage lower bounds.

**Every rational six-stage explicit order-five prefix extends to order
at least six in at most nine total stages with rational coefficients.**
If it has an alias through order four, nine is the minimum and the
extension has exact order six. The original stage rows are retained;
the output weights may change. The [alias-free bound](#consolidated-rational-bound)
and the [aliased classification](#four-and-inexact-five-clocks-at-a-full-rank-aliased-head)
give the two constructions. The [endpoint construction](#breaking-the-polynomial-ambiguity-with-one-exact-endpoint)
still gives a single short proof with one additional stage over
\(\mathbb Q\), and applies to prefixes of arbitrary width.

First use the span and null tests to decide whether a [square-zero suffix](#exactly-which-fifth-order-prefixes-admit-two-parallel-layers) is possible. Then ask when it can be built with [only two physical rows](#two-physical-rows-can-suffice-an-eight-stage-extension-of-the-same-head). The [alias-free](#a-signed-moment-criterion-for-three-appended-rows) and [aliased](#a-signed-moment-criterion-for-an-aliased-head) signed-moment criteria distinguish two different constructions of three rational rows. For a full-rank aliased head, the [affine test](#an-affine-test-for-three-added-rows-at-an-aliased-head) reduces the search to a signed three-node quadrature.

## The span test at a closed prefix

Write \(E_j\) for the span of the prefix's Butcher weight vectors through tree order \(j+1\). Associate to each such vector the polynomial \(X^{|t|-1}|t|/t!\), retaining both components when taking linear combinations. Unary extension applies the actual stage matrix to the vector and \(JP(X)=\int_0^X P\) to its polynomial. Rooted sum multiplies the two components on their respective sides. In particular clock marks are multiplication by \(C\) and \(X\). The exact target after \(k\) extensions is the weighted integral
\begin{equation}
 \ell_k(P)\coloneqq \frac{1}{k!}\int_0^1 (1-X)^kP(X)\,dX.
\end{equation}

Suppose the prefix \(H\) has ordinary order \(p\), with output \(\mathbf b^{\mathsf T}\). A strict extension writes its stage matrix in blocks \(\left(\begin{smallmatrix}H&0\\S&D\end{smallmatrix}\right)\), with \(D\) the strict suffix block. If \(D^k=0\), the output row after \(k\) unary extensions is supported on the prefix. To reach order \(p+1\) its evaluation must equal \(\ell_k\) on the models of child trees through order \(p+1-k\). The old row \(\mathbf b^{\mathsf T}\! H^k\) already gives those evaluations through child order \(p-k\). Therefore, **if \(E_{p-k-1}\) spans the prefix, these two rows must coincide**. Any next unpaid \(k\)-fold unary condition of the old tableau then rules out the extension. This test needs neither fixed output nor agreement of the abscissae. The case \(k=1\) is the obstruction for a parallel tail; it specializes the [general nilpotent-suffix observation](../erk-six-ring-minimum/SEQUENTIAL-SUFFIX.md).

## Why the span is forced if the parallel extension exists

Work over a field where \((p+1)!\ne0\). Suppose an ordinary order-\(p\) prefix has \(p+1\) stages, \(p\ge5\), and admits an ordinary order-\((p+1)\) parallel extension. Thus on the prefix there are outputs for **both** \(\ell_0\) and \(\ell_1\), each through tree order \(p\). The latter is the full extension's output after one extension, restricted to the prefix.

Take \(j=p-2\) and let \(F_j\) be the stage vectors paired with the zero polynomial at grade \(\le j\). Let \(Z_j\) be the polynomials paired with the zero stage vector at that grade. The polynomial coordinates surject onto the polynomials of degree at most \(j\) (from bushes). Taking the two quotient maps on the paired space gives
\[
 \dim E_j=\dim F_j+(j+1)-\dim Z_j.
\]
For \(P\in Z_j\), the first stage gives \(P(0)=0\). The tests \(\ell_0(P),\ell_0(XP),\ell_1(XP)\) all vanish: the tree combinations multiplied by the clock are covered through grade \(j+1=p-1\). By \(\ell_1(XP)=\ell_0(XP)-\ell_0(X^2P)\), these give three vanishing ordinary moments. On \(X,X^2,X^3\) those three moments have determinant \(1/43200\), a field unit. Hence \(Z_j\) has dimension at most \(j-3\), and at least four polynomial dimensions survive.

To count dimensions in the defect flag, it suffices to rule out a plateau. Over the field, any subspace invariant under both \(H\) and \(C\) and containing \(H\mathbf c-\mathbf c^{\odot2}/2\) also contains \(\mathbf c\). Indeed, let \(C^\dagger\) invert the nonzero clocks and send zero clocks to zero. It is a polynomial in \(C\), so modulo the invariant subspace the defect gives \(\mathbf c=2C^\dagger H\mathbf c\). The operator \(C^\dagger H\) is strictly lower triangular and nilpotent, so iteration gives \(\mathbf c=0\) in the quotient.

The order-three conditions give \(\mathbf b^{\mathsf T}\mathbf c=1/2\) and zero output on the quadratic defect. So if the nonzero defect spans a line invariant under \(C\), its image under \(H\) is independent of it. Otherwise the line would contain \(\mathbf c\) but be annihilated by the output.

The quadratic defect lies in \(F_2\). If \(F_2=0\) or \(F_i=F_{i+1}\) for \(2\le i<j\), the zero space or the plateau is invariant under \(H,C\), contains the defect and is annihilated by the old output. Hence the flag contributes at least \(j-1\) dimensions, without assuming separation of the polynomial coordinates. Thus
\[
 \dim E_{p-2}\ \ge\ 4+(p-3)=p+1.
\]
It is the whole prefix. The proposed \(\ell_1\) row must therefore equal the old \(\mathbf b^{\mathsf T}\! H\). This old row is supported on the first \(p\) stages. But the [weighted stage inequality, equation (1)](../../lower-bounds/paid-beta/01-PAID-GRADE-FIVE-SURPLUS.md) gives at least \(\lceil3p/2\rceil-2\ge p+1\) stages for \(\ell_1\) order \(p\) when \(p\ge5\); its use costs only \((p+1)!\). Contradiction. In particular this applies at the attained ordinary minima \(p=5,6\). For a nonzero unital commutative ring, the tall condition of the hypothetical extension makes \((p+1)!\) a unit; reduce to any maximal-ideal quotient.

## A prefix-null test that forces a longer sequential suffix

A stronger obstruction can be present even when \(E_3\) does not span. Suppose an ordinary order-five prefix has an actual zero combination of tree profiles of order at most four with nonzero model polynomial \(P\). Its first stage gives \(P(0)=0\), and its two ordinary moments \(\ell_0(P),\ell_0(XP)\) are zero. The \(2\times2\) anchored Hilbert determinant is \(1/72\), so \(P\) is a nonzero multiple of
\[
 R(X)\coloneqq \tfrac56 X^3-X^2+\tfrac14 X,\qquad
 \ell_k(R)=\frac{k(k-1)}{4(k+4)!}.                                  \tag{1}
\]
The formula is just the three monomial Beta moments. In any extension preserving the prefix, the same actual combination still vanishes on its head. Each unary extension propagates that zero-head vector by \(D\) alone. In an order-\(q\) extension, \(q\ge6\), take \(k=q-4\) extensions. The required scalar is the nonzero multiple of the unit \(\ell_k(R)\); hence \(D^k\ne0\). Strictness requires at least \(k+1=q-3\) new stages. The proof of this test works directly over any nonzero commutative unital ring with \(q!\) invertible, even if the nonzero multiplier of \(R\) is not a unit.

There are two different concrete six-stage applications, both giving **at least \(q+3\) total stages** and in particular **at least nine at order six**.

* For the [portable Hairer–Nørsett–Wanner specialization](../erk-five-ring-witness/README.md), use \(\mathbf d=H\mathbf c\), \(\mathbf e=H\mathbf c^{\odot2}\), and \(\mathbf f=H\mathbf d\). The literal prefix has the zero column
  \[
  16\mathbf f-4\mathbf e+2\mathbf d-18\mathbf c^{\odot3}
                                  +19\mathbf c^{\odot2}-5\mathbf c.
  \]
  Its model is \(-20R(X)\), not zero. Independently, \(E_3\) is full: the columns \((\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf c^{\odot3},\mathbf d,\mathbf e)\) have determinant \(-25/31104\), a unit in the same coefficient ring. Thus even the simple span test rules out a parallel suffix (the unpaid tall-six difference is \(1/960-1/720=-1/2880\)); the prefix-null test additionally rules out a two-stage sequential suffix.
* For **every** [six-stage completion of the classical RK4 prefix](README.md), its relation \(\mathbf e-\mathbf d/2+P(\mathbf c)/2=0\), with \(P(X)=X(X-\tfrac12)(X-1)\), has model \(R(X)\). Over a field \(E_3\) has rank exactly five: the published relations express it using the four pure powers through degree three and the single defect supported on the two unequal traces at clock \(1/2\). Thus the head-span test alone does not force a row, whereas (1) still proves the same sequential lower bound. The [exact endpoint construction](#breaking-the-polynomial-ambiguity-with-one-exact-endpoint) below attains the lower bound over the reals for both prefixes.

The [short rational replay](verify-minimal-prefix-beta.py) checks the new HNW determinant and null identity, and checks the Beta sign and rank-incomplete classical example without a floating approximation.

The [matrix lemmas in Lean](../../lean/RKCert/ReviewedNative/CausalSuffix.lean)
prove the exact suffix read and the stage floor from a nonzero read
over any semiring. They passed strict compilation and independent
kernel replay on Lean 4.34.1 and 4.36.0. The tree-model and literal
tableau applications above remain written and exactly replayed.

## Exactly which fifth-order prefixes admit two parallel layers

Here “two layers” means that the **strict suffix block has square zero**, not that there are only two new physical rows. For any explicit order-five prefix over a field with \(6!\ne0\), these are equivalent:

1. There is an exact order-six extension with \(D^2=0\).
2. Every zero combination of actual head profiles of tree order at most four has zero polynomial model.

For a six-stage prefix satisfying condition 2, the construction below uses at most **ten physical stages** over any such field and **nine** if the field contains \(\sqrt5\). It preserves all old stages but can replace their output weights. These bounds are for a fixed prefix, not for the unrestricted minimum.

Necessity is the [prefix-null test above](#a-prefix-null-test-that-forces-a-longer-sequential-suffix): a nonzero model at tree order at most four is a nonzero multiple of \(R\), and its two successive extensions have nonzero sixth-order target \(\ell_2(R)=1/1440\). A square-zero suffix cannot produce that target.

### Sufficiency: use one endpoint row to impose the adjoint

The construction works at any target order \(q\ge3\). Assume that the
integers through \(q\) are units and that the prefix has a linear
decoder taking each weight vector of tree order at most \(q-2\) to
its polynomial model. Over a field, absence of a model alias gives
such a decoder on the span, and it extends to the ambient stage
space. Over a ring we assume that an ambient decoder is given.

Choose a quadrature exact through degree \(q-1\), with nodes including
\(0\) and \(1\) and a unit weight \(w\) at \(1\). Use the old first stage
at \(0\) and append a row for each other node, placing \(1\) last.
The interior rows depend only on the old stages: for a clock \(x\)
apply \(P\mapsto\int_0^x P\) to the decoded model. On these rows
every Butcher weight vector through tree order \(q-1\) takes its
exact value at its clock, by the product of the child primitives.

Give the quadrature weights to their corresponding stages, zero
elsewhere, and denote the resulting output vector by \(\boldsymbol\beta\).
The final row \(\mathbf a^{\mathsf T}\) is chosen to impose the adjoint:
\begin{equation}
 w\mathbf a^{\mathsf T}\coloneqq
 \boldsymbol\beta^{\mathsf T}(I-C)
   -\sum_{i<\mathrm{end}}\beta_i\mathbf a_i^{\mathsf T}.
\end{equation}
For this definition \(C\) uses the proposed clock \(1\) at the final
row. Its last coefficient is therefore zero. For any child model
\(P\) of degree at most \(q-3\), quadrature gives
\[
 \sum_i\beta_i\int_0^{c_i}P(X)\,dX
   =\int_0^1(1-X)P(X)\,dX
   =\sum_i\beta_i(1-c_i)P(c_i).
\]
Hence the final row also gives the exact primitive through child tree
order \(q-2\). In particular \(P=1\) verifies its clock. All the
output stages now give exact weight-vector values through tree order
\(q-1\). For an order-\(q\) tree with at least two children, every
child has order at most \(q-2\), so quadrature suffices. For an
order-\(q\) tree with one child, the adjoint evaluates the child's
model against \(1-X\), again within the quadrature degree. Only the
last new row can read any other new row, so \(D^2=0\).

For \(q=6\), the Lobatto nodes \(0,(1-1/\sqrt5)/2,(1+1/\sqrt5)/2,1\)
and weights \((1,5,5,1)/12\) use **three new rows**. Without a square
root, use \(0,1/5,1/2,4/5,1\) with weights
\((1/16,125/432,8/27,125/432,1/16)\), using **four new rows** and
only inverses of \(2,3,5\). In the coordinate \(2X-1\), symmetry pays
all odd moments through degree five and the even moments are
\(1,1/3,1/5\). The cleared seventh-order bush defects are
\(1/300\) and \(1/1000\), respectively, so both extensions have exact
order six. The earlier
[full degree-four model reconstruction](https://github.com/dzhang314/RKResearch/blob/fb8724f92ff3405008b6ec2ca4eb1388957c86af/ai-generated/research/erk-classical-four-to-five/SUFFIX-OBSTRUCTIONS.md#exactly-which-fifth-order-prefixes-admit-two-parallel-layers)
is retained at its original revision; the endpoint adjoint makes
that reconstruction unnecessary here.

Four rational nodes including \(0\) cannot give a degree-five
quadrature, even without requiring the node \(1\). If the three
nonzero nodes have elementary symmetric sums \(S,T,U\), integration
of their nodal polynomial \(X^4-SX^3+TX^2-UX\) and its product with
\(X\) gives \(5T=6(S-1)\) and \(10U=3S-4\).
Let \(a\le b\le c\) be the nodes' 2-adic valuations. If \(a<0\),
the first equation implies \(v_2(T)\ge a+1\). When exactly two nodes
have valuation \(a\), the unique lowest-valuation pair gives
\(v_2(T)=2a\), a contradiction. When only one has valuation \(a\),
the second equation gives \(b+c=-1\); hence \(b<0\le c\) and the
unique lowest-valuation pair gives \(v_2(T)=a+b\), again impossible.
When all three have valuation \(a\), their sum has valuation \(a\)
and the second equation gives \(3a=a-1\), also impossible.
Thus all nodes are 2-integral. The equations make \(S,T\) even.
Exactly two odd nodes would make \(T\) odd, so all three are even.
Then \(T\) is divisible by four, contradicting \(5T=6(S-1)\).
This is a restriction on the quadrature construction, not on
arbitrary rational continuations.

### An actual minimal fifth-order head with no alias

Use the previously checked [Dormand–Prince family literal](../erk-five-six-stage-stability-polynomial-realization/README.md) at \(u=3/10,\ v=4/5\), with six physical stages and clocks \((0,1/5,3/10,4/5,1/2,1)\). This is that specific family member, not the commonly tabulated embedded RK45 coefficients. Its output weights are \((7/72,0,25/63,25/72,1/9,1/21)\). The exact replay lists every strict entry. Through order four, the actual and augmented vector/polynomial ranks are both six, so there is no grade-three alias. Through order five those ranks are six and nine. With first-layer clocks \(1,1/3,2/3\) and three new Boole stages, the [standalone rational replay](verify-two-layer-six.py) checks all 37 order conditions on the actual twelve rows and the unpaid \(1/384\) bush defect. Its check is independent of the decoder proof and uses no approximation.

## Two physical rows can suffice: an eight-stage extension of the same head

The six-stage Dormand–Prince family member above has an order-six continuation with **only two new physical stages**. The first new stage does not evaluate every degree-three model at its abscissa. Its role is determined by the order conditions for trees whose root has one child.

### The two-stage necessity and the divided-difference construction

Write \(L_1=\mathbf b^{\mathsf T}\!H\) on the six-stage order-five head. In an order-six extension by two rows, let \(x=c_7\) and \(\rho=\beta_8 a_{87}\). The new output after one extension is supported on the first seven stages, and its seventh coefficient is \(\rho\ne0\): if that coefficient were zero, the head would admit a first Beta output through order five, which the preceding parallel obstruction rules out. Write this shifted output on the first seven stages as
\[
 L_1+\rho\bigl(\mathbf e_7^{\mathsf T}-\sigma_x\bigr),
\]
with head rows padded by zeros. Since \(L_1\) already satisfies the first Beta conditions through size four, \(\sigma_x\) represents the actual seventh-stage evaluation on all those head profiles. Moreover for **any** linear combination of trees through size five with head vector \(\mathbf v\) and polynomial \(P\), the actual value \(v_x\) at that stage must satisfy
\[
 \rho\bigl(v_x-\sigma_x\mathbf v\bigr)=\ell_1(P)-L_1\mathbf v.       \tag{2}
\]
In particular on the head's degree-four model-alias space (\(\mathbf v=0\)), its evaluation is the scaled first Beta functional. This is not pointwise polynomial evaluation at \(x\).

Conversely, the two lifts are forced by any such continuation. Start with the actual stage-eight row and replace its tap \(a_{87}\mathbf e_7^{\mathsf T}\) by \(a_{87}\sigma_x\). The resulting virtual stage at clock \(y\) has the same profiles through order five: its children have order at most four. Since \(\beta_8a_{87}\ne0\), the ordinary conditions through order four determine its unique evaluation row \(\sigma_y\) via
\[
 \widehat{\mathbf b}^{\mathsf T}+\beta_7\sigma_x+\beta_8\sigma_y=\mathbf b^{\mathsf T},
\]
where \(\widehat{\mathbf b}\) denotes the reweighted head. For a tree \(t\) of order five let \(\delta_z(t)\) be its extra-stage profile minus \(\sigma_z\mathbf v_t\), with \(\mathbf v_t\) its profile on the head. The ordinary weights give \(\beta_7\delta_x(t)+\beta_8\delta_y(t)=0\). The same conditions on clock marks of trees through order four give the row identity
\[
 \beta_7(x\sigma_x-\sigma_x C)+\beta_8(y\sigma_y-\sigma_y C)=0.
\]
Apply this identity to \(\mathbf v_t\) and compare the clock mark of \(t\). By (2) and \(\mathbf b^{\mathsf T}H=\mathbf b^{\mathsf T}(I-C)\) it gives
\(\beta_7(x-y)\delta_x(t)=-\rho\delta_x(t)\).
Some \(\delta_x(t)\) is nonzero, since otherwise the head row \(L_1\), supported on only five stages, would itself satisfy the first-Beta conditions through order five. Thus \(x\ne y\), \(\rho_x=\rho\), \(\rho_y=-\beta_8(y-x)\), and the ordinary cancellation gives \(\rho_y\delta_y=\rho_x\delta_x\). The virtual stage at \(y\) is the second lift. Restoring its tap recovers the actual last row.

To construct a continuation, start with two such lifts at distinct clocks. The old adjoint equality \(L_1=\mathbf b^{\mathsf T}(I-C)\) follows from order five: both rows agree on the spanning profiles through order four by the first Beta identity.

Apply (2) to the unary extension and the clock mark of every tree through size four. The actual new-stage values are \(s_z\mathbf v\) and \(z\sigma_z\mathbf v\); the corresponding head vectors are \(H\mathbf v\) and \(C\mathbf v\). Spanning gives the two covector identities
\[
 \rho_z(s_z-\sigma_zH)\quad\text{and}\quad
 \rho_z(z\sigma_z-\sigma_z C)\quad\text{are independent of }z.       \tag{3}
\]
Give the new stages weights
\[
 \beta_7\coloneqq\frac{\rho_x}{y-x},\qquad
 \beta_8\coloneqq-\frac{\rho_y}{y-x}.
\]
Change the old weights to \(\mathbf b^{\mathsf T}-\beta_7\sigma_x-\beta_8\sigma_y\). Use incoming row \(s_x\) at stage seven and at stage eight use \(s_y\) plus \((\rho_x/\beta_8)(\mathbf e_7^{\mathsf T}-\sigma_x)\). This coupling changes no read on a child through size four, by the defining property of \(\sigma_x\). In particular it preserves the clock and causes no change to a nonunary profile through size six.

For every tree through size five, the final ordinary output is unchanged from the old head: the two corrections from (2) cancel because \(\beta_7/\rho_x+\beta_8/\rho_y=0\). After one unary graft the output row is literally the \(x\)-lift: the uncoupled head terms cancel by the first identity in (3), and the coupling adds \(\rho_x(\mathbf e_7^{\mathsf T}-\sigma_x)\). This proves every unary condition through order six.

For a clock mark on a tree through size five, the second identity in (3) cancels the two commutator terms. The remaining change from the old head's clock-marked read is **minus** \(\ell_1(P)-L_1\mathbf v\), since \(\beta_7 x/\rho_x+\beta_8 y/\rho_y=-1\). With the old adjoint, the resulting scalar is \(\mathbf b^{\mathsf T}\mathbf v-\ell_1(P)=\ell_0(XP)\).

Every rooted tree of size six having a leaf child is a clock mark of a size-five tree. There are only two further nonunary shapes, with children of sizes two and three. On the augmented tableau define the stage defects
\[
 \mathbf g\coloneqq A\mathbf c-\mathbf c^{\odot2}/2,\qquad
 \mathbf h\coloneqq A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3,\qquad
 \mathbf k\coloneqq A\mathbf g .
\]
In each missing tree, replacing its size-two child by two leaves with factor \(1/2\) gives an already paid tree. The difference has factor \(\mathbf g\); its other factor is \(A\mathbf c^{\odot2}\) or \(A^2\mathbf c\). The pure cubic part drops out since \(\boldsymbol\beta^{\mathsf T}C^3\mathbf g=0\), itself the difference of two already paid rooted conditions. Thus the remaining necessary and sufficient tests are
\[
 \boldsymbol\beta^{\mathsf T}(\mathbf g\odot\mathbf h)=0,\qquad
 \boldsymbol\beta^{\mathsf T}(\mathbf g\odot\mathbf k)=0. \tag{4}
\]
Here \(\boldsymbol\beta\) denotes all eight final weights. Together with the forced two-lift representation this is an exact criterion for attainment of order at least six.

For a lift at \(z\) and \(\mathbf d=\mathbf h,\mathbf k\), put
\(Q_z(\mathbf d)=\rho_z[g_zd_z-\sigma_z(\mathbf g_H\odot\mathbf d_H)]\),
where subscript \(H\) restricts to the head. The factors are unchanged by the final coupling. Substitution into (4) gives
\[
 Q_y(\mathbf d)-Q_x(\mathbf d)=(y-x)\mathbf b^{\mathsf T}(\mathbf g_H\odot\mathbf d_H).
\]
In particular the two lift quantities must agree if the original weights are supported where \(\mathbf g_H=0\). No pointwise stage-order-two hypothesis is needed for the criterion itself. An exact-order assertion still needs an unpaid higher-order condition.

### A rational witness

For the same Dormand–Prince head put \(\mathbf g\coloneqq H\mathbf c-\mathbf c^{\odot2}/2\) and \(\mathbf k\coloneqq H\mathbf g\). Its six columns \((\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf c^{\odot3},\mathbf g,\mathbf k)\) are a basis. Define the row \(\sigma_z\) by its values on this basis:
\begin{equation}
 \sigma_z(\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf c^{\odot3},\mathbf g,\mathbf k)
 \coloneqq(1,z,z^2,z^3,0,j_z).
\end{equation} Let \(L_2\) be the unique second Beta output through size four on this basis; define
\[
 s_z\coloneqq \sigma_z H+(L_2-L_1H)/\rho_z .
\]
Use the following rational data:
\[
 (x,\rho_x,j_x)=(1/4,304/675,83/7296),\qquad
 (y,\rho_y,j_y)=(2/3,567/4400,-106/1701).
\]
The [exact replay](verify-two-layer-six.py) checks all seventeen rooted conditions of **each** first Beta lift, and verifies the size-four evaluation and support hypotheses. In particular \(j_x,j_y\) are nonzero, so these are not exact polynomial stage evaluations. The construction gives
\(\beta=(13/225,0,-695/693,5/12,53/75,79/1575,1216/1125,-1701/5500)\).
The same replay constructs the two literal rows, verifies all 37 ordinary conditions, and finds a cleared seventh-order bush defect \(-41/120000\). Thus the method has exactly order six. The preceding no-parallel result makes two the minimum number of new stages for this specific prefix. This is a fixed-prefix result, not a new unrestricted sixth-order upper bound or a claim of novelty.

### A broad rational subfamily from one small solve


Suppose also that the head has no model alias through tree order four and that its nonzero \(\mathbf g_H\) is supported on just one physical stage \(i\) with \(b_i=0\). Its grade-three defect space is the two-dimensional kernel of the decoder from the six-dimensional head to the four-dimensional cubic space. The single-coordinate support makes \(C\mathbf g_H\) proportional to \(\mathbf g_H\), so the [invariant-subspace argument](#why-the-span-is-forced-if-the-parallel-extension-exists) gives independence of \(\mathbf g_H,\mathbf k_H\). They form a defect basis, and \(\mathbf h_H\) is a linear combination of them.

Use the head basis \((\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf c^{\odot3},\mathbf g_H,\mathbf k_H)\). Let \(\lambda_z\) read \((1,z,z^2,z^3,0,0)\) on it, let \(\kappa\) select the last component, and let \(L_2\) be the second Beta output through order four supplied by the decoder. For scalar \(J_z\) use
\[
 \sigma_z=\lambda_z+J_z\kappa,\qquad
 s_z=\sigma_zH+(L_2-L_1H)/\rho_z .
\]
The correction kills profiles through order three; the resulting stage has \(g_z=0\), \(k_z=J_z\), and agrees with \(\sigma_z\) on profiles through order four. Its proposed shifted output already pays the unary size-five conditions since its row after a unary graft is \(L_2\). The five nonunary size-five conditions reduce to the bush and the first clock mark of \(\mathbf k_H\): \(\mathbf h_H\) lies in the two-dimensional defect span, and \(\mathbf c^{\odot2}\odot\mathbf g_H\) and \(\mathbf g_H^{\odot2}\) are multiples of \(\mathbf g_H\). Thus it suffices to solve
\[
 \begin{pmatrix}
 z^4-\lambda_z(\mathbf c^{\odot4})&-\kappa(\mathbf c^{\odot4})\\
 -\lambda_z(C\mathbf k_H)&z-\kappa(C\mathbf k_H)
 \end{pmatrix}
 \binom{\rho_z}{\rho_z J_z}
 =
 \binom{a}{d},\qquad
 a\coloneqq\ell_1(X^4)-L_1\mathbf c^{\odot4},\quad
 d\coloneqq-L_1 C\mathbf k_H .                                      \tag{5}
\]
The determinant is monic of degree five in \(z\); the first Cramer numerator is \(a(z-\kappa(C\mathbf k_H))+\kappa(\mathbf c^{\odot4})d\). If it is not identically zero, all but finitely many clocks give lifts. In particular \(a\ne0\) suffices; \(a\) is the old sixth-order bush defect by the old adjoint. Both quadratic reads are zero for these lifts because \(g_z=0\), and \(\sigma_z\) kills the sole dirty coordinate. Thus any two distinct regular clocks construct an eight-stage extension. Rational head coefficients allow infinitely many rational choices.

In the published [Dormand–Prince family](../erk-five-six-stage-stability-polynomial-realization/README.md), its defining row formulas put \(\mathbf g_H\) and \(\mathbf h_H\) on stage two alone. The basis determinant at \(u=3/10,v=4/5\) is \(63/10^6\) by exact rational elimination, hence not identically zero in \(u,v\). The polynomial model then factors through the basis (the two defect basis vectors model zero). The old bush defect is \(-(u+v-1)/120\). So, away from explicit poles and rank losses, this supplies a nonempty open rational family in the two head parameters and the two new clocks, not just the single frozen example. Exact order six holds at least on the nonempty open subset where the new seventh-order bush defect remains nonzero, as at the rational sample.

### A single rank test for the two quadratic conditions

For a six-stage order-five head with full \(E_3\), suppose the two first-Beta lifts exist over a field with \(6!\ne0\). Applying either shifted output to one unary extension gives a second Beta output through tree order four, supported on the head. Thus there is no head model alias through order four: by the preceding prefix-null test any nonzero alias model is a nonzero multiple of \(R\), whose second Beta value is \(1/1440\). The polynomial decoder on \(E_3\) consequently has four-dimensional image. Its kernel \(F_3\) has **dimension exactly two**. The eight tree profiles through order four show directly that
\[
 F_3=\operatorname{span}(\mathbf g_H,C\mathbf g_H,\mathbf h_H,\mathbf k_H).
\]
Here the pure cubic terms come by subtracting the appropriate powers of \(\mathbf c\) from \(C H\mathbf c\), \(H\mathbf c^{\odot2}\), and \(H^2\mathbf c\). Also \(\mathbf g_H\ne0\): otherwise \(H\mathbf c=\mathbf c^{\odot2}/2\), impossible at the first nonzero clock by strictness. Such a clock exists because \(\mathbf b^{\mathsf T}\mathbf c=1/2\).

Both new rows agree with their evaluation covectors through order four. Thus on these profiles, including all four defects, the extension acts by the map
\[
 T\mathbf v\coloneqq(\mathbf v,\sigma_x\mathbf v,\sigma_y\mathbf v),\qquad
 B(\mathbf u,\mathbf v)\coloneqq
       \boldsymbol\beta^{\mathsf T}\bigl(T\mathbf u\odot T\mathbf v\bigr)
            \quad(\mathbf u,\mathbf v\in F_3).
\]
The already paid order-five fork gives \(B(\mathbf g_H,\mathbf g_H)=0\). Its already paid order-six clock mark gives \(B(\mathbf g_H,C\mathbf g_H)=0\): for the augmented \(\mathbf d=A\mathbf c\), expand \(C\mathbf g^{\odot2}=C\mathbf d^{\odot2}-C^3\mathbf d+\mathbf c^{\odot5}/4\), three paid profiles. Thus the two remaining tests are equivalent to \(\mathbf g_H\) lying in the radical of \(B\). In any basis \((\mathbf g_H,\mathbf w)\) of \(F_3\), the Gram matrix has the form
\[
                  \begin{pmatrix}0&q\\q&r\end{pmatrix}.
\]
Over a field its determinant \(-q^2\) vanishes exactly when \(q=0\). **The combined tableau has order at least six if and only if this two-dimensional Gram matrix has rank at most one.** It can have rank zero or one on success; the test does not assert that the defect space drops dimension. No active-support stage-order assumption is used. The determinant test is not asserted over rings with square-zero elements.

If \(C\mathbf g_H\) is independent of \(\mathbf g_H\), the clock-marked fork already gives the missing off-diagonal zero. Otherwise the [invariant-subspace argument](#why-the-span-is-forced-if-the-parallel-extension-exists) gives independence of \(\mathbf g_H,\mathbf k_H\). The single test is then \(B(\mathbf g_H,\mathbf k_H)=0\), and it is not automatic.

### Two exact controls: automatic and genuinely necessary

**Independent clock defects.** Take the six-stage head with clock list \((0,1/3,2/3,1/4,7/10,1)\), output \((1/14,0,0,32/81,250/567,5/54)\), and these nonempty strict rows:
\[
\begin{array}{c|rrrrr}
2&1/3\\
3&1&-1/3\\
4&17/128&9/64&-3/128\\
5&-1757/4000&-5733/2000&1911/4000&441/125\\
6&643/280&261/20&-87/40&-68/5&10/7
\end{array}
\]
Here \(\mathbf g_H=(0,-1/18,-1/3,0,0,0)\), and \(\mathbf h_H=(0,-1/81,-11/81,0,0,0)\), \(\mathbf k_H=(0,0,1/54,0,0,0)\). The matrix with columns \((\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf c^{\odot3},\mathbf g_H,C\mathbf g_H)\) has determinant \(7/64000\); the last two columns span all defects, so there is no model alias. For the lifts at \(z=1/2,4/5\), let \(\sigma_z\) read \((1,z,z^2,z^3,0,0)\) on this basis, and use \(\rho_z=1/30,-25/528\), respectively. The incoming row is \(s_z=\sigma_zH+(L_2-L_1H)/\rho_z\), where \(L_2\) reads the second Beta functional on the same basis. Both first-Beta lifts pass all seventeen conditions, and combining them passes all 37 ordinary order-six conditions. The ordinary output puts zero weight on both dirty coordinates; the lifted defect pairing has rank zero. The cleared seventh-order bush defect \(59/24000\) makes the order exactly six. This example is outside the single-dirty-stage family, not a new unrestricted stage bound.

**Proportional clock defect.** In the Dormand–Prince family choose \(u=1/3,v=19/24\), so the dirty clock is \(2/9\) and \(g_2=-2/81\). On the basis \((\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf c^{\odot3},\mathbf g_H,\mathbf k_H)\) let \(\sigma_z\) read \((1,z,z^2,z^3,G_z,J_z)\). The exact virtual lifts are
\[
 (x,\rho_x,G_x,J_x)=(3/5,-2125/6624,0,231/850),\qquad
 (y,\rho_y,G_y,J_y)=(2/9,1,-2/81,1/56),
\]
with the same incoming-row formula. Both pass all seventeen first-Beta conditions. After combination, however, the lifted Gram matrix on \((\mathbf g_H,\mathbf k_H)\) is
\[
            \begin{pmatrix}
              0&-5/4284\\
              -5/4284&-65969/27528984
            \end{pmatrix}.
\]
Its nonzero determinant gives the one failed order-six condition: the root with size-two and tall size-three children has residual \(-5/4284\). This is a failed **pair of lifts**, not an obstruction to choosing another pair for the same head. The [exact independent replay](verify-two-row-gram.js) checks the literal rooted conditions of both controls and the example below.


### A genuine counterexample to continuation by two physical rows

The distinction is not just that some lift pairs fail. The following rational order-five head admits **no** order-six continuation on two new physical rows, although it admits a wider two-layer continuation. Its clocks are \((0,1/3,1/3,1/4,7/10,1)\), its output is \((1/14,0,0,32/81,250/567,5/54)\), and its nonempty strict rows are
\[
\begin{array}{c|rrrrr}
2&1/3\\
3&1/4&1/12\\
4&5/32&3/16&-3/32\\
5&217/1000&-2121/1000&903/250&-126/125\\
6&-13/14&93/10&-84/5&8&10/7 .
\end{array}
\]
Set \(a\coloneqq1/3\), and write \(x=1/4,\ y=7/10\) for the two interior clocks of the four nonzero output weights. Put \(K(X)\coloneqq-3R(X)/5\). Direct row evaluation gives
\[
 \mathbf g_H=(0,-1/18,-1/36,0,0,0),\quad
 C\mathbf g_H=a\mathbf g_H,\quad
 \mathbf h_H=(2/9)\mathbf g_H-(2/3)\mathbf k_H .
\]
On the four regular coordinates \(1,4,5,6\), \(\mathbf k_H=K(\mathbf c)\). The head's four nonzero weights integrate degree four at \(0,x,y,1\), and \(H\) satisfies the literal adjoint \(\mathbf b^{\mathsf T}\!H=\mathbf b^{\mathsf T}(I-C)\). To see the latter without checking six full equations, its difference is supported on the first four columns (the last clock is one, and \(b_6A_{65}=b_5(1-y)\)). The difference kills \(\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf g_H\), using quadrature and \(\ell_0(K)=0\). These vectors span the first four coordinates: their two equal clocks there have unequal defect, and the three distinct clocks give the three polynomial columns. Thus the difference vanishes. The adjoint pays the unary conditions through five, since the defects through size four are generated by \(\mathbf g_H,\mathbf k_H\) and \(\ell_0(K)=\ell_0(XK)=0\). The nonunary conditions follow from quadrature and these same zero moments: on the active coordinates \(H\mathbf c=\mathbf c^{\odot2}/2\); the size-three primitive defects are multiples of \(K(\mathbf c)\) and occur at most with one other leaf through order five.

The determinant on \((\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf c^{\odot3},\mathbf g_H,\mathbf k_H)\) is \(7/1920000\). The order-four profiles decompose into these four polynomial coordinates and two actual zero-model defects, so the joint numerical/model rank is six as well. The head is alias-free through tree order four.

Consider any first-Beta lift at a new clock \(z\), with weight \(\rho\ne0\) and evaluation row \(\sigma_z\) on the head. If its quadratic stage defect is zero, then \(\sigma_z\mathbf g_H=0\). The first-Beta condition for \(\mathbf g^{\odot2}\), a zero-model combination through size five, gives \(\sigma_z\mathbf g_H^{\odot2}=0\) too: the head row \(L_1=\mathbf b^{\mathsf T}(I-C)\) kills that column and the new stage has zero squared defect. Since the two nonzero dirty values are different, these two equations force \(\sigma_z\) to ignore both dirty coordinates. Its reads of the four pure powers through degree three force it to be polynomial evaluation on the four regular coordinates.

Write \(P_4(X)\coloneqq X(X-x)(X-y)(X-1)\). The discrepancy between the new stage and \(\sigma_z\) on \(\mathbf c^{\odot4}\) is \(P_4(z)\). On \(C\mathbf k_H\) it is \(-P_4(z)/2\): the new read is \(z K(z)\) (the true \(\mathbf k\) value is \(\sigma_z\mathbf k_H=K(z)\)), and interpolating \(XK(X)\) on the four regular nodes discards its leading term times the nodal polynomial. The two paid first-Beta targets would therefore satisfy
\[
 \rho P_4(z)=\ell_1(X^4)-L_1\mathbf c^{\odot4}=\tfrac1{2400},
 \qquad
 -\rho P_4(z)/2=-L_1 C\mathbf k_H=-\tfrac1{960}.
\]
Their mismatch is \(-1/1200\); there is no division by \(P_4(z)\), so this also excludes defect-free lifts at the regular clocks themselves. One way to see the mismatch is that the leading coefficient of \(K\) is \(-1/2\) and \(\ell_0(X^2K)=-1/1200\). Dividing \(X^2K\) by \(P_4\), the constant quotient term integrates to zero and the remaining quotient term accounts for exactly the \(-1/2\) multiple of the bush residual.

Every possible first-Beta lift is therefore defective. Since \(\sigma_z\) gives true reads through order four, it takes the head identity \(C\mathbf g_H=a\mathbf g_H\) to \(z g_z=a g_z\) at the new stage. Nonzero \(g_z\) forces **every** such lift to use the same clock \(a\). The two-row criterion requires distinct clocks, so this six-stage prefix needs at least three new physical stages to reach order six. This is a fixed-prefix lower bound, not an unrestricted one.

More generally, for a real six-stage order-five head with full
\(E_3\) and no model alias, the fixed-prefix minimum is **eight or
nine**: eight exactly when a compatible two-lift pair passes the Gram
test, and nine otherwise. The parallel obstruction rules out seven,
and the endpoint construction always supplies nine.

The endpoint construction attains nine real stages for this head and
ten rational stages. The next construction attains nine rational
stages without requiring all new output stages to have exact profiles.

### The same head reaches order six in nine rational stages

The nine-stage minimum for the repeated-clock head also holds over \(\mathbb Q\). Instead of replacing the entire head output by weights on exact stage profiles, retain the old stages at \(x=1/4\) and \(y=7/10\) in the quadrature. At each of these stages \((A\mathbf c)_i=c_i^2/2\), but the order-four defects are nonzero. Two new rows balance those defects before a final endpoint row enforces the adjoint identity.

Use the quadrature on the six distinct rational clocks \(0,x,y,1/3,2/3,1\), which integrates degree five by interpolation. The head supplies \(0,x,y\); the new rows supply \(1/3,2/3,1\). In this section \(A,\mathbf b\) denote the extended tableau. In physical stage order the quadrature weights are
\[
 \mathbf b^{\mathsf T}\coloneqq
 (23/280,0,0,512/2025,5000/6237,0,81/440,-81/200,91/1080).
 \tag{R1}
\]
In particular the old endpoint is not used in the output. As above, let \(\mathbf g=A\mathbf c-\mathbf c^{\odot2}/2\), \(\mathbf h=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\), and \(\mathbf k=A\mathbf g\), and put
\[
                   \mathbf f\coloneqq A\mathbf c^{\odot3}-\mathbf c^{\odot4}/4.
                   \tag{R2}
\]
The head satisfies \(C\mathbf g=\mathbf g/3\) and \(\mathbf h=(2/9)\mathbf g-(2/3)\mathbf k\).

**Choose the two new rows before the endpoint.** They use only head stages. At each of their clocks set \(g_i=0\) and \(h_i=-2k_i/3\). Choose their values of \(k_i\) so that
\[
 \mathbf b^{\mathsf T}(I-C)\mathbf k=\mathbf b^{\mathsf T}C(I-C)\mathbf k=0.
 \tag{R3}
\]
The last stage does not enter (R3), since its clock is \(1\). The coefficient matrix on the two unknown \(k_i\) is invertible: the clocks are distinct and their weights \(b_i(1-c_i)\) are nonzero. It gives \(k_7=1/54,\ k_8=1/27\). The remaining two values we can prescribe in each row are \(f_i\) and \((A\mathbf k)_i\). Set both to zero at stage 8; set them to \(59/1620\) and \(1/60\) at stage 7. These are the values that give
\[
 \mathbf b^{\mathsf T}(I-C)\mathbf f=\mathbf b^{\mathsf T}(I-C)A\mathbf k=0.
 \tag{R4}
\]
These choices determine genuine incoming rows because the six head columns \((\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf c^{\odot3},\mathbf g,\mathbf k)\) form a basis. For example, at clock \(z\) the row must take these columns to \((z,z^2/2,z^3/3-2k_i/3,z^4/4+f_i,k_i,(A\mathbf k)_i)\).

**Choose the endpoint and verify the order.** Set the last row by the endpoint adjoint formula above. Its clock is \(1\), it is strictly lower triangular, and \(\mathbf b^{\mathsf T}\!A=\mathbf b^{\mathsf T}(I-C)\). Thus \(\mathbf b^{\mathsf T}\mathbf g=\mathbf b^{\mathsf T}\mathbf h=0\) by quadrature. Before the endpoint, \(g_i=0\) at every stage with \(b_i\ne0\), so \(g_9=0\) as well. It follows that \(\mathbf b^{\mathsf T}\mathbf k=0\) by the adjoint identity. The earlier relation \(\mathbf h=(2/9)\mathbf g-(2/3)\mathbf k\) therefore extends to the endpoint, and \(C\mathbf g=\mathbf g/3\) holds on all nine stages.

The adjoint identity gives \(\mathbf b^{\mathsf T}\mathbf f=0\). From (R3) and (R4) we now get
\[
 \mathbf b^{\mathsf T} C^j\mathbf k=0\ (j=0,1,2),\qquad
 \mathbf b^{\mathsf T}C^j\mathbf f=\mathbf b^{\mathsf T}C^jA\mathbf k=0\ (j=0,1).
\]
These identities give the exact elementary weights for trees of size five and for their rooted sums with \([\bullet]\). In detail, the deviations from the polynomial terms through size four are combinations of \(\mathbf g,\mathbf k\). The size-five unary trees therefore have deviations in the span of \(\mathbf f,\mathbf k,A\mathbf k\). The other size-five trees either have a leaf child at the root or combine two size-two children. The latter have the exact stage value on the output support, where \(\mathbf g=0\). For size six, the adjoint identity handles unary trees and the clock marks handle trees with a leaf child at the root. The only other shapes have one size-two child and one size-three child. Their deviations on the output support are multiples of \(C^2\mathbf k\), whose weighted sum is zero.

The [same exact replay](verify-two-row-gram.js) constructs the three rows by these linear equations and checks all 37 rooted conditions, with cleared order-seven bush residual \(1/300\). The two-row obstruction already proved above makes **nine** the minimum for this fixed head over both \(\mathbb Q\) and \(\mathbb R\). There is still only one new row with taps into other new stages. The rational four-node quadrature obstruction is unchanged: this construction uses six quadrature nodes by retaining two earlier stages whose order-four defects cancel in the output.

### Exactly when three rational rows suffice with stage order two on the output support

A rational order-five head with six-dimensional, alias-free \(E_3\) admits a rational three-row continuation of order six with \(g_i=0\) at every nonzero output weight **if and only if** some old stage has \(g_i=0\) and \(c_i\ne0\). The old clock may be \(1\). The necessity requires no restriction on how the new rows are coupled: otherwise the output clocks are confined to the old origin and at most three new rational nodes, and cannot integrate degree five by the four-node obstruction above.

For sufficiency retain the origin and such an old stage at \(x\). If \(x\ne1\), use quadrature at \(0,x,u,v,1\). With \(M_j=\int_0^1 X^j X(X-x)(X-1)\,dX\), choose
\[
 v=\frac{u M_1-M_2}{u M_0-M_1},\qquad
 M_0M_2-M_1^2=\frac{5x^2-5x+1}{3600}\ne0 \quad (x\in\mathbb Q).
\]
Distinct rational nodes exist because this fractional-linear map is nonconstant. The choice annihilates the degree-five nodal polynomial, so interpolation weights integrate degree five. Requiring its product with \(X\) to integrate to zero would fix both \(u+v\) and \(uv\), by the same nonzero determinant. Avoiding these finitely many choices makes the order-seven bush fail. All three new weights are nonzero by the four-node obstruction. If \(x=1\), instead retain both endpoints and use the \(1/5,1/2,4/5\) rule above. Let \(z\) be the clock of the final new row. Replace the endpoint adjoint formula by the strict row enforcing
\[
 \mathbf b^{\mathsf T}\!A
   =\mathbf b^{\mathsf T}(zI-C)+(1-z)\mathbf b_H^{\mathsf T},
 \tag{S1}
\]
where the old weights \(\mathbf b_H\) are extended by three zeros. At the final coordinate the right side is zero, and the row sum gives the prescribed clock \(z\). In the unary conditions the head term supplies \((1-z)\int P_t\).

To prescribe the two earlier new rows, use the two-dimensional defect space \(F_3=\operatorname{span}(\mathbf g,C\mathbf g,\mathbf h,\mathbf k)\) on the head. As in the [Gram test](#a-single-rank-test-for-the-two-quadratic-conditions), choose \(\mathbf w=C\mathbf g\) if it is independent of \(\mathbf g\), and otherwise \(\mathbf w=\mathbf k=A\mathbf g\). This basis choice uses only the head: the [invariant-subspace argument](#why-the-span-is-forced-if-the-parallel-extension-exists) does not require lifts. Thus in the proportional-clock branch \(\mathbf h\in\operatorname{span}(\mathbf g,\mathbf k)\).

Set \(g_i=0\) on both earlier new rows and preserve the head relations in \(F_3\). If \(\mathbf w=C\mathbf g\), then \(w_i=0\) at these rows and at the retained stages. If \(\mathbf w=\mathbf k\), set its two new values to annihilate \((zI-C)\mathbf w\) and \(C(zI-C)\mathbf w\) in the output. This is the invertible two-by-two system from (R3) with \(1\) replaced by \(z\). In both cases prescribe the two unused primitive values \(f_i\) and \((A\mathbf w)_i\) so their \((zI-C)\)-weighted sums vanish. These prescriptions are possible because \((\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf c^{\odot3},\mathbf g,\mathbf w)\) is independent on the head.

Equation (S1) first gives \(\mathbf b^{\mathsf T}\mathbf g=\mathbf b^{\mathsf T}\mathbf h=0\), then \(g_{\rm end}=0\) and \(\mathbf b^{\mathsf T}\mathbf k=0\). Thus the prescribed defect relations extend to the final row. Consequently it gives all the moments used in the preceding proof with \(\mathbf w\) in place of \(\mathbf k\): \(\mathbf b^{\mathsf T}C^j\mathbf w=0\) for \(j\le2\) and the zeroth and first clock moments of \(\mathbf f,A\mathbf w\) vanish. The same tree split proves order six. Only the final new row taps the other two.

Every proportional-clock head satisfies the criterion: if \(C\mathbf g=a\mathbf g\) and all clean clocks are \(0\) or \(1\), the degree-four polynomial \(X(1-X)(X-a)^2\) vanishes at all the head clocks but integrates positively. The independent-clock branch genuinely differs. For example, take clocks \((0,1/4,1/2,1/4,3/4,1)\), weights \((7/90,48/121,2/15,-224/5445,16/45,7/90)\), and nonempty rows
\[
\begin{array}{c|rrrrr}
2&1/4\\
3&1&-1/2\\
4&133/48&-121/42&121/336\\
5&-1/16&415/968&11/16&-147/484\\
6&-5/21&3046/2541&-44/21&120/121&8/7 .
\end{array}
\]
Its six-column determinant is \(-27225/25690112\), and exact replay verifies all seventeen conditions through order five and the polynomial decoder through size four. Here \(\mathbf g=(0,-1/32,-1/4,-4/7,3/32,-1/7)\). No rational three-row continuation can have stage order two at every output-supported stage for this head. This does not rule out a continuation with signed cancellation of stage defects. A second check retains the old endpoint of a four-defect head with no clean nonendpoint clock, and checks all 37 conditions of its rational nine-stage continuation by (S1), with cleared seventh-order bush defect \(1/1000\).

### A fixed head with different rational and real continuation minima

For the no-clean rational head in the previous section, the minimum total stage count for order six is **eight over a characteristic-zero field containing \(\sqrt{690}\), and nine over any other characteristic-zero field**. In particular, it is eight over \(\mathbb R\) and nine over \(\mathbb Q\). The six original stage rows stay fixed; the output weights may change.

**Nine rational stages.** Append clocks \(1/2,3/4,1\), with \(g_i=8/21,4/21,0\) at the new stages. Keep the total Boole weights on \(0,1/4,1/2,3/4,1\). Within each nonzero clock, split its two weights so that their weighted \(g_i\) sum is zero. The resulting physical weights are
\[
 \mathbf b^{\mathsf T}\coloneqq
 (7/90,\ 2048/5445,\ 64/795,\ -112/5445,\ 2048/2925,\ 0,\
   14/265,\ -112/325,\ 7/90).
 \tag{N1}
\]
The weighted squared-defect sums at the four nonzero clocks, in increasing order, are \((-2,4,-2,0)/315\). Their sum and their first clock moment vanish. Thus \(\mathbf b^{\mathsf T}C^j\mathbf g=0\) for every \(j\ge0\), and \(\mathbf b^{\mathsf T}C^j(\mathbf g^{\odot2})=0\) for \(j=0,1\). This cancellation uses signed weights at stages with nonzero defects.

The first two new rows tap only the head. At clock \(t\), with its assigned defect \(G\), prescribe their values on the head basis \((\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf c^{\odot3},\mathbf g,C\mathbf g)\) as
\[
 \left(t,\ t^2/2+G,\ t^3/3+(1/6+(t-1/4)/2)G,\
       t^4/4+f_i,\ -(t-1/4)G/4,\ (AC\mathbf g)_i\right).
 \tag{N2}
\]
Here \(\mathbf f\) is as in (R2). Take \(f_7=-4427/349440,\ (AC\mathbf g)_7=74707/262080\), and both values zero for stage 8. These two choices make the \((I-C)\)-weighted sums of \(\mathbf f\) and \(AC\mathbf g\) vanish; the last clock \(1\) does not contribute. Finish with the endpoint adjoint row. The six independent head columns make (N2) a literal specification of both incoming rows.

The clock-group sums above are exactly (M1) in the [signed-moment criterion](#a-signed-moment-criterion-for-three-appended-rows). The first two new rows realize (M2) with the head's affine defect coefficients as in (N2), and the endpoint row is (M3) at \(z=1\). The criterion gives order at least six with only the last new row tapping earlier new rows. The [independent literal replay](verify-two-row-gram.js) checks all 37 rooted conditions and the cleared order-seven bush defect \(1/384\).

**Why two rows force a quadratic irrational clock.** The earlier two-row characterization applies to this head by its six-dimensional alias-free \(E_3\). Let \(t\) be the clock of one of its first-Beta lifts, \(G\) the actual new value of \(\mathbf g\), and \(\sigma\) its evaluation covector on the six head columns. Its values there are \((1,t,t^2,t^3,G,tG)\). The first-Beta residual of the fourth power of the clock is zero, since the original quadrature is already Boole. The exact head identity
\[
 \mathbf c^{\odot4}=\tfrac{31}{200}\mathbf c-\tfrac{51}{50}\mathbf c^{\odot2}
       +\tfrac{37}{20}\mathbf c^{\odot3}-\tfrac7{50}(C-\tfrac14 I)\mathbf g
\]
therefore gives \(G=(-31t+80t^2-50t^3)/7\) if \(t\ne1/4\). At \(t=1/4\), a covector with the prescribed six values is an affine combination of the two old stage evaluations there. Its discrepancy on \(C^2\mathbf g\) is zero, contrary to the nonzero first-Beta target \(-1/960\). Thus this exceptional clock is excluded without dividing by \(t-1/4\).

For the other clocks, let \(D_1,D_2\) be the actual new value minus the covector value on \(C^2\mathbf g\) and \(\mathbf g^{\odot2}\), respectively. Writing \(N(t)=t(t-1/2)(t-3/4)(t-1)\), the exact identities are
\[
 D_1(t)=N(t)\left(\tfrac{25}{14}-\tfrac{50}{7}t\right),\qquad
 D_2(t)=N(t)\left(\tfrac{2015}{196}-\tfrac{2375}{49}t+\tfrac{2500}{49}t^2\right).
 \tag{N3}
\]
The targets from the old first-Beta covector are \(\rho D_1=-1/960\) and \(\rho D_2=13/2688\). In particular \(N(t)\ne0\). Eliminate \(\rho\) and \(N(t)\) to obtain \(250t^2-400t+91=0\). Its two roots are \((40\pm\sqrt{690})/50\); no rational root exists.

**Both roots work.** At either root, take \(\sigma\) as above and \(\rho=-1/(960D_1)\). The first-Beta row is \(\sigma H+(L_2-L_1H)/\rho\), as in the earlier lift construction. It gives the prescribed reads through size four. Its unary size-five conditions follow from \(L_2\); the remaining size-five conditions are the clock-marked profiles and the fork with two size-two children. They reduce to the three paid discrepancies on \(\mathbf c^{\odot4},C^2\mathbf g,\mathbf g^{\odot2}\). Since \(\mathbf g,C\mathbf g\) are independent, the combined lifts automatically pass the Gram condition. Exact replay in \(\mathbb Q(\sqrt{690})\) checks both sets of 17 first-Beta identities and all 37 rooted conditions for the eight-stage combination, with cleared seventh-order bush defect \(19/12000\). A shorter continuation cannot avoid the two-row characterization: padding it with an unused zero-weight row would give an eight-stage continuation with a zero new weight, which that characterization excludes.

### The same fixed prefix over coefficient rings

Use the [same fixed six-stage head](#a-fixed-head-with-different-rational-and-real-continuation-minima) and (N1)–(N3), with output weights free to change. Here order six means attainment of at least order six.

#### Claim

Write \(S_0=\mathbb Z[1/(2\cdot3\cdot5\cdot7\cdot11)]\) and \(S=S_0[1/(13\cdot23\cdot31\cdot53\cdot59\cdot547)]\). In a nonzero commutative \(S_0\)-algebra, an eight-stage continuation requires that these six extra primes be units and that \(690\) have a square root in the ring itself. These conditions also suffice. Over any nonzero commutative \(S\)-algebra the minimum is therefore eight if the square root exists, nine otherwise. The nine-stage continuation already works over \(S_0[1/(13\cdot53)]\); no general nine-stage claim is made outside that localization.

#### Necessity: derive the polynomial inside the ring

The head basis in (N2) has determinant \(-3^2 5^2 11^2/(2^{19}7^2)\); the old adjoint identity \(L_1=\mathbf b_H^{\mathsf T}\!H=\mathbf b_H^{\mathsf T}(I-C)\) and the exact head identities therefore apply over \(S_0\). In any eight-stage continuation, write \(x,y\) for the two new clocks and \(\beta_7,\beta_8\) for their output weights. The output row after one extension has form \((\gamma,\rho_x,0)\), where \(\rho_x=\beta_8 a_{87}\). At each new stage \(z\), let \(\sigma_z\) take the actual stage values on the six head basis vectors; these are \((1,z,z^2,z^3,G_z,zG_z)\), with \(G_z\) the quadratic stage defect. This definition divides only by the head basis determinant. For any combination through tree order five, write \(\mathbf v\) for its head vector, \(P\) for its polynomial model, and \(\delta_z\) for its actual value minus \(\sigma_z\mathbf v\). The first-Beta conditions on the six basis vectors give \(\gamma=L_1-\rho_x\sigma_x\). Thus (2) gives \(\rho_x\delta_x=\ell_1(P)-L_1\mathbf v\), with no division by \(\rho_x\). For \(\mathbf v=C^2\mathbf g\) it gives \(\rho_x\delta_x=-1/960\), so \(\rho_x,\delta_x,\beta_8,a_{87}\) are units. Padding a shorter continuation by unused rows would give \(\rho_x=0\).

Ordinary conditions give \(\beta_7\delta_x+\beta_8\delta_y=0\). Clock-marked conditions on the basis give the covector identity
\[
 \beta_7(x\sigma_x-\sigma_x C)+\beta_8(y\sigma_y-\sigma_y C)=0.
\]
Using it for the clock mark of \(C^2\mathbf g\), then using the old adjoint identity, gives \(\beta_7(x-y)\delta_x=-\rho_x\delta_x\). Since this \(\delta_x\) is a unit, \(\beta_7(y-x)=\rho_x\), hence \(\beta_7,y-x\) are units. Taking \(\rho_y=-\beta_8(y-x)\), ordinary cancellation gives \(\rho_y\delta_y=\rho_x\delta_x\) for every combination through order five. This obtains the paid discrepancies at both clocks without a field-rank or second-row pivot argument.

Indeed the head coordinates of \(C^2\mathbf g\) in (N2) are \((0,-1/20,21/80,-1/4,-13/80,9/10)\). Thus at either clock \(t\), with quadratic defect \(G\), its discrepancy before simplifying \(G\) is
\[
 (t-\tfrac14)\left((t-\tfrac{13}{20})G+\tfrac14t(t-\tfrac45)\right).
\]
Since it is a unit, so is \(t-\tfrac14\). The zero first-Beta discrepancy of \(\mathbf c^{\odot4}\), with the head identity just above (N3), now gives \(G=(-31t+80t^2-50t^3)/7\). The two polynomial identities (N3) apply with the same \(N(t)\), so \(N(t)\) is a unit. Denote the two factors multiplying \(N(t)\) in (N3) by \(l(t)\) and \(r(t)\). The paid targets imply
\[
 4704\left(-\frac{r(t)}{960}-\frac{13\,l(t)}{2688}\right)
    =-\left(250t^2-400t+91\right)=0.
\]
Here \(960=2^6\cdot3\cdot5\), \(2688=2^7\cdot3\cdot7\), and \(4704=2^5\cdot3\cdot7^2\); we never divide by \(13\). In particular for \(Q(T)=250T^2-400T+91\),
\((50t-40)^2-690=10Q(t)\). The square-root identity holds in the ring, not just in its residue fields.

Since \(y-x\) is a unit, \(Q(x)=Q(y)=0\) gives \(x+y=8/5\) and \(Q(T)=250(T-x)(T-y)\). Hence \(50x-40=25(x-y)\) is a unit, so \(690=2\cdot3\cdot5\cdot23\) forces \(23\) to be a unit. The unit factors \(N(t)\) and \(t-\tfrac14\) imply that \(Q(a)\) is a unit at each old clock \(a\). For the reduced fractions \(a=u/v=0,1/4,1/2,3/4,1\), the values \(v^2Q(a)\) are respectively \(7\cdot13,2\cdot53,-2\cdot3\cdot31,-2\cdot547,-59\). This forces the five other added primes to be units. For instance \(\mathbb F_{23}\) has the square root zero, but cannot have an eight-stage continuation. No inference from vanishing in maximal-ideal quotients is used.

#### Sufficiency: specialize the existing exact tableaux

The nine-stage recipe (N1)–(N2) solves against the same unit determinant, then divides by the terminal weight \(7/90\). Its weights and donor entries add just \(13,53\) to the denominator support of \(S_0\); specifically \(349440=2^8\cdot3\cdot5\cdot7\cdot13\) and \(262080=2^6\cdot3^2\cdot5\cdot7\cdot13\). The literal rational tableau and its 37 order identities already lie in \(S_0[1/(13\cdot53)]\).

For eight stages work first in \(U=S[s]/(s^2-690)\). The clocks \(x=(40-s)/50,\ y=(40+s)/50\) satisfy \(Q(x)=Q(y)=0\); \(y-x=s/25\) is a unit. For each old clock \(a\), the unit \(Q(a)/250=(x-a)(y-a)\) makes both differences units. Hence \(D_1(t)=-(50/7)(t-1/4)N(t)\) and \(\rho_t=-1/(960D_1(t))\) are units at \(t=x,y\). The existing construction then solves against the paid head basis, divides by \(\rho_t\), uses \(y-x\) to assign new weights, and divides by \(\beta_8=-\rho_y/(y-x)\) to get the causal tap; all these divisions stay in \(U\). The monic quotient has \(S\)-basis \(1,s\) and injects into \(\mathbb Q(\sqrt{690})\). Thus the existing exact 37 rooted identities for those entries are identities in \(U\) and specialize at any chosen square root in \(R\). This argument does not transfer the field-only Gram-rank inference and does not require \(R\) reduced. The nine-stage and eight-stage checks here are exact algebraic certificates, not Lean proofs.

#### Local contrast and independent checks

Over \(\mathbb Z_{(29)}\subset\mathbb Q\), there is no root (the prime \(23\) has odd valuation in \(690\)), so the minimum is nine. But \(690\equiv9^2\bmod29\) and \(2\cdot9\) is a unit there. Starting at \(9\), the elementary lifting step chooses the unique digit \(j\bmod29\) making \((s+29^n j)^2=690\bmod29^{n+1}\). This gives a root over every \(\mathbb Z/29^n\mathbb Z\) and the inverse limit \(\mathbb Z_{29}\), so the minimum in all those rings is eight. In particular, existence in the residue fields is not enough to infer existence in the original ring. For a good prime \(\ell\) and \(\mathbb F_{\ell^d}\), the criterion is that \(690\) be square mod \(\ell\) or \(d\) be even.

Audit: independent exact arithmetic used cofactor inverse, symbolic polynomial coefficients for (N3), and rooted shapes built by all leaf additions, not the canonical verifier’s multiset generator. It checked the 17 old conditions and eight decoder reads, 17 first-Beta conditions at each root and all 37 eight-stage conditions in pair arithmetic with \(s^2=690\), and 37 nine-stage rational conditions. Reducing the resulting eight-stage coefficients mod \(29^n\), \(1\le n\le4\), with respective roots \(9,183,18685,701577\), passed all 37 each; the ninth-stage construction passed all 37 mod \(17\), where \(690\) has no square root. At \(29\), the new rows and output matched the earlier independent residue check exactly. The literal eight-stage denominator support is the full guarded list; the literal nine-stage support is \(\{2,3,5,7,11,13,53\}\). The old verifier SHA-256 is fe288790439afbf7033f6f3e34929cdf289b435f38bbef66724b29f7a3513cd7; no change or duplicate fixture is needed.

### A quadratic bound for regular lift clocks

For a full-\(E_3\), alias-free six-stage head with \(\mathbf g,C\mathbf g\) independent, the regular first-Beta lift clocks satisfy **one polynomial of degree at most two**. The polynomial can be zero, and the statement does not bound the number of clocks on a singular determinant chart. No precision-five hypothesis on the old clock quadrature is needed.

Every head vector can be written uniquely as \(p(\mathbf c)+\alpha\mathbf g+\beta C\mathbf g\), with \(\deg p\le3\). For the three vectors \(\mathbf c^{\odot4},C^2\mathbf g,\mathbf g^{\odot2}\), denote these data by \(p_j,\alpha_j,\beta_j\) in that order, and write \(m_j(t)\coloneqq\alpha_j+\beta_j t\). Let \(R_j\) be the three first-Beta residuals against the old covector. In a lift at clock \(t\), let \(G\) be its value of \(\mathbf g\) and \(u=1/\rho\), where \(\rho\ne0\) is its shifted weight. Its covector has values \((1,t,t^2,t^3,G,tG)\) on the head basis. The first two residuals therefore give
\[
 \begin{pmatrix}m_0(t)&R_0\\ t^2-m_1(t)&-R_1\end{pmatrix}
 \binom{G}{u}
 =\binom{t^4-p_0(t)}{p_1(t)}.
 \tag{Q1}
\]
Let \(\Delta,N_G,N_u\) be the determinant and the two Cramer numerators in (Q1). Their degrees are at most \(2,4,6\). The third residual \(G^2-m_2(t)G-p_2(t)=R_2u\) becomes
\[
 F(t)\coloneqq
 N_G(t)^2-m_2(t)N_G(t)\Delta(t)-p_2(t)\Delta(t)^2
             -R_2 N_u(t)\Delta(t)=0 .
 \tag{Q2}
\]
The degree is at most eight.

At any old stage clock \(c_i\), put \(G=g_i\) and \(u=0\). The resulting covector is the actual \(i\)-th coordinate functional, so all three discrepancies are zero. It follows that \(F(c_i)=0\), including when \(\Delta(c_i)=0\). At a repeated clock the two old values of \(g_i\) differ: otherwise two rows of the six-column basis would coincide. There cannot be three stages at one clock, since their basis evaluations lie in a two-dimensional space. At a double clock, the two distinct values of \(G\) solve (Q1) with \(u=0\). Thus both entries of the first column and both right-hand entries of (Q1) vanish there. The determinant and both numerators vanish, and \(F\) has a double zero. Consequently
\[
             \prod_{i=1}^6(t-c_i)\ \mid\ F(t),
 \tag{Q3}
\]
with multiplicities. A regular lift must satisfy the quotient equation.

When \(\Delta(t)\ne0\), the quotient condition and \(u\ne0\) give the lift by the earlier row formula: the unary size-five conditions follow from \(L_2\), all new clock-marked conditions reduce to the first two discrepancies, and the sole remaining fork is handled by the third. A compatible pair of different such clocks passes the Gram condition because \(\mathbf g,C\mathbf g\) are independent. If the quotient is identically zero, it gives no finite list. If \(\Delta=0\) at a clock, the original equations must be used there instead.

### Degenerate clock equations

The coefficient of \(t^2\) in the reduced equation \(F/\prod_i(t-c_i)\) is \(R_1^2-R_0R_2\). In (Q2), \(N_G\) has leading degree-four coefficient \(-R_1\), \(N_u\) has leading degree-six coefficient \(-1\), and \(\Delta\) has leading degree-two coefficient \(-R_0\); the other terms have degree at most seven. Thus a nonzero \(R_1^2-R_0R_2\) forces a genuinely quadratic quotient.

**An identically singular determinant.** Regardless of the residuals, the reciprocal-weight numerator is
\[
 N_u(t)=m_0(t)p_1(t)-(t^2-m_1(t))(t^4-p_0(t)).
\]
The product of the two monic factors supplies its degree-six coefficient \(-1\); the first term has degree at most four. The same old-stage argument as in (Q3) shows that \(N_u\) vanishes at each old clock, with a double zero at each repeated clock. Hence \(N_u(t)=-\prod_i(t-c_i)\) exactly. If \(\Delta\) vanishes identically, any lift must have \(N_u(t)=0\), so **only old clocks can lift**. This is necessary, not sufficient: (Q1), the squared-defect equation and \(u\ne0\) still have to hold there.

For rational heads, \(\Delta\equiv0\) is equivalent to \(R_0=R_1=0\). Indeed, its quadratic coefficient first forces \(R_0=0\). The old quadrature then integrates degree five, so the four-node obstruction gives at least five distinct old clocks and \(m_0\not\equiv0\). In this case a singleton clock fixes \(G=g_i\): if both linear coefficients of \(G\) vanished there, both right-hand entries would vanish as well, making that clock a double root of \(N_u\). Thus if \(R_2\ne0\), a singleton would force \(u=0\), and only the possible repeated clock can lift. If \(R_2=0\), each old clock instead admits its actual coordinate value \(G=g_i\) and any nonzero reciprocal weight. These conclusions are conditional on the identically singular chart.

**A genuinely zero quotient.** The earlier independent-\(C\mathbf g\) control already supplies a counterexample to nonvanishing. Only stages 2 and 3 have nonzero \(g_i\), at clocks \(a=1/3\) and \(d=2/3\), and both their old output weights vanish. Consequently \(p_1=p_2=0\), \(R_1=R_2=0\), and
\[
 R_0=\tfrac1{30}-\mathbf b_H^{\mathsf T}(I-C)\mathbf c^{\odot4}
     =\mathbf b_H^{\mathsf T}\mathbf c^{\odot5}-\tfrac16
     =\tfrac1{2400}.
\]
Here \(m_1(t)=t-2/9\) and \(m_2(t)=2/9-(5/6)t\). Thus \(\Delta=-R_0(t-a)(t-d)\) is not identically zero, but \(N_G=0\) and \(F\equiv0\). On the regular chart \(G=0\); the first equation gives
\[
 u=\frac{t(t-1/4)(t-7/10)(t-1)}{R_0}.
\]
The numerator comes from interpolating \(t^4\) at the four clean clocks, where \(p_0(t)=t^4\). This gives a genuine lift at every regular clock except those four, where \(u=0\).

At either singular clock \(a,d\), the squared-defect equation is \(G(G-g_i)=0\) for its dirty stage \(i\). The root \(G=g_i\) is the old evaluation and forces \(u=0\). The root \(G=0\) instead gives the same nonzero reciprocal weight as above. In particular the genuine singular lifts have \(\rho=27/440\) at \(a\) and \(\rho=27/200\) at \(d\). The existing exact evaluator checks all seventeen shifted conditions for both choices. Thus the zero quotient represents infinitely many regular lifts, and neither determinant-zero clock is lost.

### A negative discriminant for another rational head

Take the following rational head with clocks \((0,1/3,1/2,1/3,2/3,1)\), weights \((11/120,4725/7022,-8/15,297/140440,27/40,11/120)\), and nonempty rows
\[
\begin{array}{c|rrrrr}
2&1/3\\
3&3/4&-1/4\\
4&3673/486&-17555/1782&7022/2673\\
5&106/243&35216/284391&32/243&-88/3511\\
6&-31/66&212771/77242&-130/33&702/3511&27/11 .
\end{array}
\]
Its six-column determinant is \(-87775/514434888\). Exact replay proves order five, with the cleared sixth-order tall defect \(-1/9\), and verifies the polynomial decoder through size four. Its values of \(\mathbf g\) are \((0,-1/18,-5/24,-1805/891,-10/81,5/33)\). In particular, every nonzero old clock has a nonzero stage defect.

Here \(R_0=0,\ R_1=1/648,\ R_2=125/128304\). Let \(P(t)=t(t-1/2)(t-2/3)(t-1)\). For \(t\ne1/3\) the first equation fixes \(G=(-45t+75t^2-25t^3)/33\). The actual-minus-covector discrepancies on \(C^2\mathbf g\) and \(\mathbf g^{\odot2}\), divided by \(P\), are respectively
\[
 -\tfrac{25}{33}(t-\tfrac13),\qquad
 \tfrac{510725}{19602}-\tfrac{14375}{6534}t+\tfrac{625}{1089}t^2 .
\]
At the repeated clock \(1/3\), the covector is an affine combination of its two old stage evaluations and the first of these discrepancies is zero, incompatible with \(R_1\ne0\). The four other old clocks are also excluded by that same nonzero target. Eliminating the shifted weight at all other clocks gives
\[
                      25t^2-75t+1128=0 .
                      \tag{Q4}
\]
Its discriminant is \(-25\cdot4287<0\).

Both roots \((15\pm\sqrt{-4287})/10\) give valid lifts over \(\mathbb Q(\sqrt{-4287})\). Exact replay checks both sets of 17 first-Beta equations, and all 37 rooted conditions of the eight-stage combination; its cleared seventh-order bush defect is \(17/900\). A nine-stage rational continuation is obtained by appending clocks \(1/2,2/3,1\), assigning their stage defects \(-361/264,-361/396,0\), and balancing the old clock groups as in the signed construction above. The squared-defect sums at \(1/3,1/2,2/3,1\) are \((-361,722,-361,0)/4752\). The two donor primitive adjustments are \(f_7=3972161/266967360,\ (AC\mathbf g)_7=68029/53393472\), and zero at stage 8. The replay checks the 37 order conditions and the cleared seventh-order bush defect \(1/216\).

Fewer than eight stages are impossible by the two-row characterization, padding with a zero-weight stage if needed. Thus the minimum total stage count for this fixed head is eight over a characteristic-zero field containing \(\sqrt{-4287}\), and nine otherwise. In particular it has minimum **nine even over \(\mathbb R\)**, unlike the preceding head requiring \(\sqrt{690}\). These are fixed-prefix minima; the six original stage rows do not change.

### A signed-moment criterion for three appended rows

Let \(H,\mathbf b_H\) be a rational explicit order-five tableau with six-dimensional, alias-free \(E_3\), and suppose \(\mathbf g,C\mathbf g\) are independent. Then
\(\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf c^{\odot3},\mathbf g,C\mathbf g\) are independent head columns, and \(\mathbf h=p(C)\mathbf g,\ \mathbf k=q(C)\mathbf g\) for affine polynomials \(p,q\), by the two-dimensional defect space. No stage-order assumption is imposed on the head or on the output support.

Prescribe three rational new clocks and their intended stage defects. Write \(c_i,G_i\) for the clocks and defects of the combined stages, using the actual old values on the head. Take rational output weights \(b_i\), not necessarily the old output weights. The conditions are
\[
 \sum_i b_i c_i^j=\frac1{j+1}\quad(0\le j\le5),\qquad
 \sum_i b_i c_i^jG_i=0\quad(0\le j\le3),\qquad
 \sum_i b_i c_i^jG_i^2=0\quad(j=0,1).
 \tag{M1}
\]
If two new nonzero-weight stages have distinct clocks, these data suffice for an explicit continuation of order at least six, with only the last new row tapping other new stages. Every equality in (M1) is individually necessary for **any** order-six continuation with its actual stage defects: they are the bushy conditions, the clock marks of the order-three defect, and the square of that defect with zero or one clock mark. Only the nonzero-weight/distinct-clock requirement is an additional sufficiency hypothesis.

**Build the new rows.** Use one of the two distinct, nonzero-weight stages last, at clock \(z\). The two earlier new rows tap only the head. At clock \(t\) and assigned defect \(G\), prescribe their action on the six independent head columns to be
\[
 (t,\ t^2/2+G,\ t^3/3+p(t)G,\ t^4/4+f_i,\ q(t)G,\ v_i),\qquad
 \mathbf f\coloneqq A\mathbf c^{\odot3}-\mathbf c^{\odot4}/4,\quad
 \mathbf v\coloneqq AC\mathbf g .
 \tag{M2}
\]
Choose the free values \(f_i,v_i\) so \(\mathbf b^{\mathsf T}(zI-C)\mathbf f=\mathbf b^{\mathsf T}(zI-C)\mathbf v=0\). The last row contributes nothing, and one earlier new row has \(b_i(z-c_i)\ne0\), so both choices are possible. Set the last incoming row by
\[
 b_{\rm end}\mathbf a_{\rm end}^{\mathsf T}\coloneqq
 \mathbf b^{\mathsf T}(zI-C)+(1-z)\mathbf b_H^{\mathsf T}
              -\sum_{i<{\rm end}} b_i\mathbf a_i^{\mathsf T},
 \tag{M3}
\]
extending the head output by zeros. The last coefficient is zero; its row sum is \(z\) by constant and linear quadrature.

The adjoint identity (M3) gives \(\mathbf b^{\mathsf T}\mathbf g=\mathbf b^{\mathsf T}\mathbf h=0\). Since the first defect moment of the prescribed data is zero, the actual defect at the last stage equals its prescribed value. It follows that \(\mathbf b^{\mathsf T}\mathbf k=0\) as well, so the two affine relations for \(\mathbf h,\mathbf k\), imposed on earlier rows, extend to the last row. The same identity gives \(\mathbf b^{\mathsf T}\mathbf f=\mathbf b^{\mathsf T}\mathbf v=0\), hence their first clock moments also vanish by the choices in (M2).

To verify the rooted order, through size four the stage defects are combinations of \(\mathbf g,C\mathbf g\). The size-five unary trees also use \(\mathbf f,\mathbf v\); the other size-five trees either have a leaf child or consist of two size-two children, whose weight is \(\mathbf c^{\odot4}/4+C^2\mathbf g+\mathbf g^{\odot2}\). Thus ordinary and clock-marked output values through size five are exact. At size six, the unary trees follow from (M3) using the old size-five accuracy, and the trees with a leaf child are the clock marks just paid. The two other shapes pair a size-two child with a size-three child. Their deviations are a polynomial in \(C\) of degree at most three applied to \(\mathbf g\), plus a polynomial of degree at most one applied to \(\mathbf g^{\odot2}\). These vanish by (M1).

#### Nodal sums and square corrections

For \(n\) distinct clocks with monic nodal polynomial \(N\), Lagrange interpolation gives
\[
 \sum_s\frac{P(s)}{N'(s)}=[X^{n-1}](P\bmod N),\qquad
 \sum_s\frac{1}{(s-\zeta)N'(s)}=-\frac{1}{N(\zeta)}\quad(N(\zeta)\ne0).
 \tag{M4}
\]
Take the top coefficient of the interpolant, or interpolate \(1\) at \(\zeta\). For masses \(m_s=P(s)/N'(s)\) with \(\deg P<n\), moments through \(j\) vanish exactly when \(\deg P<n-j-1\), by removing successive top coefficients. If \(j\ge n-1\), this means \(P=0\).

At a singleton of defect \(g\), append \(Y\ne g\). For target weight \(W\) and first moment \(M\), the new weight and group square moment are
\[
 b_{\rm new}=\frac{M-gW}{Y-g},\qquad S=gM+(M-gW)Y.
 \tag{M5}
\]
For weight and first-moment changes \(\delta,\delta f\), subtract the baseline square change \(\delta f^2\). The remainder is \((M-gW)(Y-f)\) at a singleton, or \(-\delta(f-g^-)(f-g^+)\) in a split over two old defects, where \(S=(g^-+g^+)M-g^-g^+W\). At fixed \(W,M\), a third defect \(Y\) of weight \(b_{\rm new}\) adds \(b_{\rm new}(Y-g^-)(Y-g^+)\) to \(S\), by summing \((X-g^-)(X-g^+)\) over the group.

### Five distinct old clocks and precision five

If such a six-stage head has exactly five distinct old clocks and its original quadrature integrates degree five, it always has a rational continuation in at most three new rows. Keep the total quadrature weight at each old clock. For each clock, choose the weighted first and second moments of the defects at that clock; the required aggregate conditions are the last two sets of (M1). If there is already a clean nonzero clock, the earlier clean-support criterion applies. Otherwise every old nonzero clock has a nonzero defect. The total old weight at a nonzero clock is nonzero, by the four-node rational quadrature obstruction. At the repeated clock the two old defect values are distinct, by independence of the six head columns.

* **A nonzero clock is repeated.** Set every clock's first defect moment to zero. Split the old weights at the repeated clock and append one stage at each of the three other nonzero clocks. In the [single-clock formula (M5)](#nodal-sums-and-square-corrections), \(M=0\) and both the old defect and total weight are nonzero, so all three square moments are freely adjustable with nonzero slopes. Their zeroth and first clock equations leave one rational parameter. Choose it so no new defect equals the old defect at its clock; the kernel on the three distinct clocks has no zero coordinate. Then apply (M1)–(M3).
* **The origin is repeated and \(R_1\ne0\).** For the five distinct clocks, write \(P(X)\) for their nodal polynomial. The old first-defect moments times \(P'(c_i)\) form an affine function with slope \(R_1=\mathbf b_H^{\mathsf T}C^3\mathbf g\), by (M4) and the three vanishing lower moments. Choose the new moments times \(P'(c_i)\) to be constant, agreeing with the old value at one untouched nonzero clock. This pays all four first moment equations. Split the two old origin weights to realize its moment. Append at the other three nonzero clocks, where each desired first moment differs from the old one. Equation (M5) again gives freely adjustable square moments and nonzero new weights.
* **The origin is repeated and \(R_1=0\).** Keep the old first moments. The old squared moments sum to zero and have first clock moment \(R_2=\mathbf b_H^{\mathsf T}C\mathbf g^{\odot2}\). If \(R_2\ne0\), choose a nonzero clock \(s\) and change its second defect moment by \(-R_2/s\), and the origin's by \(R_2/s\). Use the third-defect correction at the repeated origin, with nonzero new weight since \(R_2/s\ne0\). Add two defects distinct from each other and from the old one at \(s\) and solve the three moment equations by a Vandermonde system. Both new weights must be nonzero: by (M5), a lone added weight cannot change only the square moment. Choose one of the rows at \(s\) last. If \(R_2=0\), all the old moments already meet (M1); split weights between equal-defect copies at two distinct clocks with nonzero old weights and use (M3).

### Six distinct old clocks: the boundary for recycling clocks

Suppose all six old clocks are distinct and new stages are restricted to those clocks. Let \(N(X)=\prod_i(X-c_i)\), let \(W_i\) be the unique degree-five quadrature weights on those clocks, and define \(D_i\coloneqq W_i g_i N'(c_i)\). By (M4), the four vanishing first-defect moments require \(L(c_i)/N'(c_i)\) at each clock for an affine polynomial \(L\). Each untouched clock forces \(L(c_i)=D_i\). Hence **three appended rows require three collinear old points \((c_i,D_i)\)**, irrespective of the continuation's lower-profile relations.

If a line contains exactly three of the points, this condition suffices: append at the other three clocks, where the desired first moments differ from \(W_i g_i\). Then (M5) gives three freely adjustable square moments and the signed construction applies. With more than three points on the line the square moments require a separate check.

In particular, if the old quadrature is already exact through degree five and \(R_1\ne0\), no recycling-only three-row continuation is possible. On the five nonzero clocks apply (M4) to the old first moments: the numerator is affine with slope \(R_1\). Multiplying by \(c_i\), including the zero clock where \(g_i=0\), shows that \(D_i\) is a nondegenerate quadratic in \(c_i\). A line cannot meet it at three distinct clocks. More generally, shifting the old weights to degree-five quadrature replaces this quadratic by its values minus \(R_0 g_i\), since \(W_i-b_{H,i}=-R_0/N'(c_i)\). This obstruction includes the possibility of appending at the old origin. It gives no obstruction to using fresh clocks.

### One fresh clock suffices for the six-distinct precision-five case

Let \(H,\mathbf b_H\) be a rational six-stage explicit order-five head with six distinct clocks, full alias-free \(E_3\), and independent \(\mathbf g,C\mathbf g\). Suppose its old clock quadrature integrates degree five and \(R_1=\mathbf b_H^{\mathsf T}C^3\mathbf g\ne0\). Then it admits a rational continuation of order at least six by **one fresh clock and two recycled clocks**. For a suitable fixed choice of the two recycled clocks, all but finitely many rational choices of the fresh clock work. The result concerns at most nine total stages, not exclusion of an eight-stage continuation.

Let \(N(X)\) be the monic old nodal polynomial and \(\Sigma\) the sum of the six old clocks. The [recycled-clock calculation](#six-distinct-old-clocks-the-boundary-for-recycling-clocks) gives
\[
 N'(c_i)b_{H,i}g_i=D(c_i),\qquad D(X)\coloneqq X(\lambda+R_1 X)
 \tag{F1}
\]
for some \(\lambda\).

**Choose four untouched clocks.** Write \(G_6\) for the interpolant of the six old defects, with coefficients \(\alpha,\beta\) of degrees five and four. At least one is nonzero: otherwise \(\mathbf g\) would equal a nonzero polynomial in \(\mathbf c\) of degree at most three, contradicting the model decoder. For a four-clock set \(U\), let \(G_U\) be its cubic interpolant, and \(Q_U\) its monic nodal polynomial. Polynomial division gives
\[
 G_6-G_U=Q_U\left(\alpha X+\beta+\alpha\sum_{c_i\in U}c_i\right).
\]
If \(j,k\) are the omitted clocks, the affine factor at \(c_j\) is \(\beta+\alpha(\Sigma-c_k)\), and conversely. Thus both omitted values differ from \(G_U\) provided neither omitted clock equals \(\Sigma+\beta/\alpha\) when \(\alpha\ne0\); if \(\alpha=0\) there is no restriction. Choose \(U\) containing this one clock if it is old, with nonzero cubic coefficient \(\gamma\) in \(G_U\). Such a choice exists: if every four-clock interpolant containing a fixed anchor were quadratic, fix three clocks including the anchor and adjoin each remaining clock. Then the same quadratic would interpolate all six defects.

**Give the new quadrature and first moments.** For a fresh rational clock \(t\), define
\[
 N_t(X)\coloneqq (X-t)N(X),\qquad
 \tau\coloneqq -R_1/\gamma,\qquad
 P_t(X)\coloneqq (X-t)D(X)+\tau G_U(X).
 \tag{F2}
\]
The cubic terms in \(P_t\) cancel. At each of the seven clocks \(s\), prescribe total weight and first defect moment
\[
 W_s\coloneqq b_{H,s}+\tau/N_t'(s),\qquad M_s\coloneqq P_t(s)/N_t'(s),
 \tag{F3}
\]
using \(b_{H,t}=0\). By (M4), these degrees preserve precision five and make the first defect moments vanish through degree three. At each untouched node (F1) gives \(M_s=W_s g_s\). The fresh stage has weight \(\tau/N(t)\ne0\) and defect \(G_U(t)\).

At each recycled clock \(c_i\), for \(i=j,k\), put
\[
 d_i\coloneqq M_{c_i}-W_{c_i}g_i
      =\frac{\tau\bigl(G_U(c_i)-g_i\bigr)}{(c_i-t)N'(c_i)}\ne0.
 \tag{F4}
\]
For an assigned new defect \(Y_i\ne g_i\), the new stage weight is \(d_i/(Y_i-g_i)\), and the old weight is the remainder of \(W_{c_i}\).

**Balance the two square moments.** Relative to the original squared-defect weights, the baseline correction on all seven clocks is \(\tau G_U(s)^2/N_t'(s)\). At a recycled clock the additional correction is \(s_i\coloneqq d_i(Y_i-G_U(c_i))\) by (M5). Let \(\gamma_2\) be the quadratic coefficient of \(G_U\), and let \(R_2=\mathbf b_H^{\mathsf T}C\mathbf g^{\odot2}\). The old square sums are \(0,R_2\). The contributions of the baseline use the degree-six coefficients of \(G_U^2\) and the remainder of \(XG_U^2\) modulo \(N_t\), respectively. Thus the two required corrections are determined by
\[
 s_j+s_k=-\tau\gamma^2,\qquad
 c_j s_j+c_k s_k=-R_2-\tau\bigl(2\gamma\gamma_2+\gamma^2(\Sigma+t)\bigr).
 \tag{F5}
\]
This system is invertible, and both \(s_i\) are affine in \(t\) with nonzero linear coefficient. Set \(Y_i=G_U(c_i)+s_i/d_i\). By (F4), the reciprocal of \(d_i\) is a nonconstant affine function of \(t\). Hence \(Y_i-g_i\) is genuinely quadratic, excluding at most two rational clocks for each recycled stage. Choose \(t\) away from those collisions and the six old clocks. All three new weights are nonzero and their clocks are distinct. The signed-moment criterion then supplies the three physical rows with only the final new row tapping the earlier two.

In this class a fresh clock is necessary when using three added rows: the recycled-only obstruction already rules out all three clocks old. The construction adds exactly one fresh clock and makes no assumption about factorization in an arbitrary continuation.

### The blind first moment: one or two fresh clocks

Keep the six distinct rational clocks, full alias-free \(E_3\), independent \(\mathbf g,C\mathbf g\), and the old quadrature exact through degree five. Suppose now that \(R_1=0\). If \(R_2=0\) also, the old data already satisfy all the signed moment equations: split the weights at two distinct old clocks with nonzero weights between the old stages and new stages with their same clock and defect. The signed-moment construction then uses two appended rows: a zero-weight placeholder has zero final-row coefficient in (M3) and can be omitted. In what follows \(R_2\ne0\).

Let \(N(X)=X N_5(X)\) be the old nodal polynomial, with \(N_5\) on the nonzero old clocks. Equation (F1) becomes \(N'(c_i)b_{H,i}g_i=\lambda c_i\). Here \(\lambda\ne0\), since otherwise \(R_2=0\). All five nonzero-clock weights are therefore nonzero. On these five nodes, \(\mathbf g\) is orthogonal to the four-dimensional cubic space under the old diagonal weights, and has squared pairing zero. Its orthogonal complement is one-dimensional, so this cubic space is also \(\mathbf g^\perp\). Hence the restriction of \(\mathbf g\) is itself a cubic polynomial \(p\). The full interpolant is
\[
 G_6=p+\mu N_5,\qquad \gamma\coloneqq [X^3]p,\qquad \mu\gamma\ne0.
 \tag{B1}
\]
Indeed, \(\mu=0\) contradicts alias-freeness, while \(\gamma=0\) would make \(C\mathbf g\) the evaluation of \(Xp\) of degree at most three.

**Exactly one fresh clock value.** With a fresh clock \(t\), put \(N_t=(X-t)N\). Degree-five quadrature and the first defect moments force the same forms as (F3): a quadrature correction \(\tau/N_t'\) and a first moment numerator \(P_t\) of degree at most two. At each untouched old clock,
\(P_t(c_i)-(c_i-t)\lambda c_i=\tau g_i\).
If \(\tau=0\), four or more untouched clocks force the first moments to remain unchanged. The fresh group then has zero total weight and first defect moment; with one or two new stages its squared moment is also zero. With three at that clock its squared moment must vanish by the zeroth square equation. By (M5), one added stage cannot change an old group's square moment when total weight and first moment stay fixed. Thus only two recycled stages at the same clock could change a square moment, and the zeroth equation forbids that single change. Thus \(\tau=0\) cannot work. If \(\tau\ne0\), the untouched defects must fit a quadratic. Five untouched clocks cannot do so by (B1), so exactly one stage is fresh and the other two recycle distinct old clocks \(a,b\).

Four untouched values fit a quadratic exactly when \(a,b\ne0\) and
\[
                             ab=-\gamma/\mu.
 \tag{B2}
\]
If the origin is omitted, the four values lie on \(p\) with cubic coefficient \(\gamma\ne0\). Otherwise write \(Q_3\) for the nodal polynomial of the three nonzero untouched clocks. Their interpolant together with the origin is \(G_U=p+\mu abQ_3\); its cubic coefficient is \(\gamma+\mu ab\). In the quadratic case its extrapolation differs from the old defect at both omitted clocks: \(G_6-G_U=\mu(X-a-b)XQ_3\).

For such a pair, choose any \(\tau\ne0\) and set \(P_t=(X-t)\lambda X+\tau G_U\). The fresh defect is \(G_U(t)\), and at each recycled clock \(c_i\) the first-moment mismatch is \(d_i=\tau(G_U(c_i)-g_i)/N_t'(c_i)\ne0\). By (M4), the baseline \(\tau G_U^2/N_t'\) contributes zero to both square moments. Choose \(s_a+s_b=0,\ as_a+bs_b=-R_2\), and set the new recycled defects to \(G_U(c_i)+s_i/d_i\). Both \(s_i\) are nonzero. Each collision with \(g_i\) excludes at most one fresh clock \(t\), because \(1/d_i\) is nonconstant affine in \(t\). All three new weights are nonzero away from these exclusions and the old clocks. Thus (B2) is necessary and sufficient for the one-fresh-clock construction, with necessity following from actual moment equations even if several added stages share the fresh clock.

**Two fresh clocks when there is no such pair.** Choose a nonzero recycled clock \(a\) with \(a^2\ne-\gamma/\mu\), and write \(Q_U=N/(X-a)\) for the five untouched nodes. Set
\[
 \begin{split}
 \alpha&\coloneqq-\mu a,\qquad \zeta\coloneqq-\gamma/(\mu a),\qquad
 G_U\coloneqq p-\mu a\,Q_U/X,\\
 K&\coloneqq (X-\zeta)G_U-\alpha Q_U
             =(X-\zeta)p-\gamma Q_U/X .
 \end{split}
 \tag{B3}
\]
The last expression has degree at most three. The reciprocal involution \(a\mapsto\zeta\) exchanges old clocks exactly when (B2) holds. Our choice therefore makes \(\zeta\) distinct from every old node. Put \(f=K/(X-\zeta)\); it equals the actual defect at all five untouched nodes.

For distinct rational fresh clocks \(x,y\) avoiding the old nodes and \(\zeta\), let \(Q=Q_U(X)(X-x)(X-y)\) and \(N_8=(X-a)Q\). Add \(T(s)/N_8'(s)\) to the old quadrature weights, using old weight zero at a fresh node, and prescribe first moments \(P(s)/N_8'(s)\), with
\[
 T(X)\coloneqq\tau(X-\zeta),\qquad
 P(X)\coloneqq (X-x)(X-y)\lambda X+\tau K(X).
\]
The degrees pay the zeroth through fifth clock moments and the zeroth through third first-defect moments. At untouched and fresh clocks use the defect \(f(s)\). At \(a\) the first-moment mismatch is
\[
 d=-\frac{\tau k}{(a-x)(a-y)},\qquad k\coloneqq\gamma/a\ne0,
\]
since \(K(a)-(a-\zeta)g_a=-kQ_U(a)\).

The baseline square correction is \(\tau K(s)^2/((s-\zeta)N_8'(s))\). Its zeroth and first moments are \(-\tau\zeta^j K(\zeta)^2/N_8(\zeta)\) for \(j=0,1\) by (M4): the polynomial quotients have degree at most six. Set
\[
 \tau\coloneqq\frac{R_2(\zeta-x)(\zeta-y)}{\alpha^2 Q_U(\zeta)},\qquad
 Y_a\coloneqq f(a)-\frac{R_2}{(a-\zeta)d}.
\]
Because \(K(\zeta)=-\alpha Q_U(\zeta)\), the baseline makes the first square moment equal to \(a\) times the zeroth; the change \(d(Y_a-f(a))\) at \(a\) then zeros both. A collision \(Y_a=g_a\) occurs only on
\[
 k^2 Q_U(a)(\zeta-x)(\zeta-y)
       -\alpha^2 Q_U(\zeta)(a-x)(a-y)=0 .
\]
This polynomial is not identically zero, as is seen by setting \(x=\zeta\) formally. Avoid it. Both fresh weights \(T(s)/N_8'(s)\) and the recycled weight \(d/(Y_a-g_a)\) are nonzero. The signed-moment criterion now completes the three physical rows.

With \(R_2\ne0\), all-old clocks cannot work: the first moments are already the required affine barycentric data, and with at most three added rows at most one old clock can change its square moment (it needs two added stages). The zeroth square equation precludes that single change. Thus among continuations with at most three new stages the minimum number of distinct fresh clocks is **one if (B2) holds and two otherwise**. The necessity uses only actual moments, not a hypothesis on the unknown rows. With only two appended rows the only remaining case would be two distinct fresh clocks and no recycled row. At all six old nodes the first moment equations would give \(P(X)-(X-x)(X-y)\lambda X=T(X)\mathbf g\) at the level of stage values. The left side is cubic and the right is a combination of \(\mathbf g,C\mathbf g\), so independence forces \(T=0\). Then the fresh weights vanish and the old squared moment \(R_2\) remains. Thus the blind case has minimum total count nine.

### One fresh clock when the old quadrature is not exact through degree five

Let \(H,\mathbf b_H\) be a rational six-stage explicit order-five head with six distinct clocks, full alias-free \(E_3\), and independent \(\mathbf g,C\mathbf g\). Suppose \(R_0=\mathbf b_H^{\mathsf T}\mathbf c^{\odot5}-1/6\ne0\). Then a rational continuation of order at least six exists with **one fresh clock and two recycled clocks**. For the choice of recycled clocks below, only finitely many rational fresh clocks are excluded.

**Choose the recycled clocks.** Form the six-by-four matrix with columns \(\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf g\), and append the column \(R_1\mathbf c^{\odot3}-R_0C\mathbf g\). The augmented matrix has rank five by the full six-column basis and \(R_0\ne0\). A nonzero left null vector \(\ell\) has support of size at least four, since it annihilates the first three powers on distinct clocks.

Choose omitted indices \(i,j\) in that support so that the cubic interpolant \(G_U\) of the old defects on the other four clocks \(U\) has nonzero cubic coefficient \(\gamma\). This choice is always possible. For fixed \(i\), if removing either of two different other nodes left a quadratic interpolant, those two polynomials would agree at their three common nodes. One quadratic \(p\) would then fit all five nodes other than \(i\). But \((C-c_iI)\mathbf g=(C-c_iI)p(\mathbf c)\) would contradict independence of the six head columns. Thus at most one choice of \(j\) is excluded. On \(U\) the four-column matrix is now invertible. Fit the appended column using those four columns on \(U\). The two omitted residuals are nonzero: each is, up to sign and the nonzero four-by-four determinant, the five-by-five minor omitting the *other* node, and both relevant cofactors of \(\ell\) are nonzero.

**Choose quadrature and first moments.** Let \(N\) be the monic old nodal polynomial, \(D(X)=X(\lambda+R_1 X)\) the old first-moment numerator from (F1), and \(Q_U\) the monic nodal polynomial on \(U\). With \(\gamma_2=[X^2]G_U\), set
\[
 \zeta\coloneqq\sum_{s\in U}s+(\gamma_2-R_1/R_0)/\gamma,\qquad
 K\coloneqq(X-\zeta)G_U-\gamma Q_U,\qquad
 \Phi\coloneqq-R_0(X-\zeta).
 \tag{I1}
\]
The polynomial \(K\) has degree at most three and cubic coefficient \(\kappa=R_1/R_0\). For a fresh clock \(t\) put \(N_t=(X-t)N\), and at each of its seven nodes \(s\) set
\[
 W_s\coloneqq b_{H,s}+\frac{\Phi(s)}{N_t'(s)},\qquad
 M_s\coloneqq\frac{(s-t)D(s)-R_0K(s)}{N_t'(s)},
 \tag{I2}
\]
where \(b_{H,t}=0\). By (M4), the linear correction numerator preserves quadrature through degree four and supplies \(-R_0\) at degree five; the quadratic first-moment numerator pays the first four defect moments. At untouched nodes \(M_s=W_sg_s\). At the fresh node the weight is nonzero if \(t\ne\zeta\), and its defect is \(f(t)=K(t)/(t-\zeta)\).

For each recycled clock \(c_l\), write \(\delta_l=-R_0K(c_l)-\Phi(c_l)g_l\) and \(d_l=\delta_l/N_t'(c_l)\). These are nonzero: the polynomial \(-R_0K+R_1X^3\) has degree at most two, and \(\delta_l\) is precisely the omitted residual of its fit together with \(-R_0\zeta\mathbf g\) in the four-column matrix above. By (M5), it remains to choose two defects \(Y_l\ne g_l\) to pay the square moments.

**Square moments when \(\zeta\) is not a recycled clock.** The baseline correction on each node is \(-R_0K(s)^2/((s-\zeta)N_t'(s))\), with any cancelled factor evaluated polynomially. At a recycled clock the additional correction is \(s_l=d_l(Y_l-f(c_l))\). When \(\zeta\) is outside the old clocks, the zeroth and first baseline sums are
\[
 A_t,\quad \zeta A_t-R_0\kappa^2,
 \qquad A_t\coloneqq R_0K(\zeta)^2/N_t(\zeta).
\]
Apply (M4) after division by \(X-\zeta\): the quotient contributes only to the first moment, with coefficient \(-R_0\kappa^2\) at \(X^6\). Solve
\[
 s_i+s_j=-A_t,\qquad c_i s_i+c_j s_j=-R_2+R_0\kappa^2-\zeta A_t .
 \tag{I3}
\]
Here \(K(\zeta)=-\gamma Q_U(\zeta)\ne0\), and both \(s_l\) have a nonzero simple pole as \(t\) approaches \(\zeta\), since both recycled clocks differ from \(\zeta\). Consequently \(Y_l=f(c_l)+s_l/d_l\) also has a pole there and cannot identically equal \(g_l\).

If \(\zeta\in U\), then \(K(\zeta)=0\), the baseline is polynomial, and the same equations hold with \(A_t=0\). Each \(s_l\) is constant. If it is nonzero, \(Y_l-g_l\) is nonconstant affine in \(t\); if it is zero, \(Y_l=f(c_l)\ne g_l\) by \(\delta_l\ne0\). Thus each collision excludes only finitely many clocks in either chart.

**Square moments when \(\zeta\) is a recycled clock.** Call that clock \(a\), the other \(b\), and put \(Q_t=N_t/(X-a)\). Now \(K(a)\ne0\). On the other six nodes the baseline is \(-R_0K(s)^2/((s-a)^2Q_t'(s))\). Its zeroth sum \(B_0\) and its first sum centered at \(a\), \(B_a\), are
\[
 B_0=\frac{2R_0K(a)K'(a)}{Q_t(a)}
       -\frac{R_0K(a)^2Q_t'(a)}{Q_t(a)^2},
 \qquad
 B_a=-R_0\kappa^2+\frac{R_0K(a)^2}{Q_t(a)}.
\]
These follow by division and (M4), differentiating the pole identity with \(Q_t\) fixed for \(B_0\). Choose
\[
 s_b=\frac{-R_2-B_a}{b-a},\qquad
 Y_b=f(b)+s_b/d_b,\qquad
 Y_a=-g_a-(B_0+s_b)/d_a,\qquad d_a=-R_0K(a)/Q_t(a).
\]
This zeros both sums: at \(a\), where \(\Phi(a)=0\), the change in the squared moment is \(d_a(g_a+Y_a)\). The collision at \(b\) is not an identity because \(s_b/d_b\) has a nonzero pole as \(t\) approaches \(a\). At \(a\), \(s_b/d_a\) is affine in \(t\), whereas \(B_0/d_a=-2K'(a)+K(a)Q_t'(a)/Q_t(a)\) has a nonzero pole there, from \(1/(a-t)\). Thus neither collision is identically true.

In all three charts choose rational \(t\) away from the old clocks, \(\zeta\), and the finitely many collision roots. The fresh weight \(\Phi(t)/N(t)\) and the two recycled weights \(d_l/(Y_l-g_l)\) are nonzero at three distinct clocks. The signed-moment criterion then completes the three physical rows.

Together with the precision-five cases, this proves the nine-stage upper bound for **every six-distinct rational head with full alias-free \(E_3\) and independent \(\mathbf g,C\mathbf g\)**. This is an upper bound, not an exclusion of eight-stage continuations.

### Five distinct clocks without old precision-five quadrature

Let \(H,\mathbf b_H\) be a rational explicit six-stage order-five head with five distinct clocks, full alias-free \(E_3\), and independent \(\mathbf g,C\mathbf g\). Suppose \(R_0=\mathbf b_H^{\mathsf T}\mathbf c^{\odot5}-1/6\ne0\). Then there is a rational continuation of order at least six using **one fresh clock and two recycled clocks**. The proof is the same whether the repeated clock is the origin or not.

Let \(a\) be the repeated clock, with distinct old defects \(g_a^-,g_a^+\). At each old clock \(s\), write \(w_s,m_s\) for the old total weight and the weighted first defect moment. The first three vanishing moments give, by (M4) on the old nodal polynomial \(N_5\),
\[
                 m_sN_5'(s)=\lambda+R_1s ,
 \qquad R_1=\mathbf b_H^{\mathsf T}C^3\mathbf g.
\]

**Select the two recycled singletons.** Put \(r=R_1/R_0\) and consider the four points \((c_i,g_i-r c_i^2)\) at the singleton clocks. They are not all collinear. Otherwise a quadratic \(G\) would agree with \(\mathbf g\) on all four singletons, so \((C-aI)\mathbf g=(C-aI)G(\mathbf c)\) would be both a zero-model defect and a pure clock polynomial of degree at most three, contradicting alias-freeness and independence. A noncollinear set of four points has a line through exactly two of them: if three are collinear, join the fourth to one of those three; if not, use any pair. Leave those two clocks untouched. Use their line plus \(rX^2\) as the quadratic \(G(X)\), and recycle the two remaining singleton clocks \(c_i,c_j\). Thus \(G(c_l)\ne g_l\) at both recycled clocks.

**Pay quadrature and first moments.** For a fresh rational clock \(t\), put \(N_t=(X-t)N_5\). Prescribe aggregate weights and first defect moments on the six distinct clocks by
\[
 W_s\coloneqq w_s-\frac{R_0}{N_t'(s)},\qquad
 M_s\coloneqq \frac{P_t(s)}{N_t'(s)},\qquad
 P_t(X)\coloneqq (X-t)(\lambda+R_1X)-R_0G(X),
\]
using \(w_t=0\). By (M4), the constant correction numerator corrects only degree five among the required quadrature moments. The quadratic terms cancel in \(P_t\), paying the four first-defect moments. At each untouched singleton \(M_s=W_sg_s\). At the old repeated clock, the two distinct defects let us split \(W_a\) to realize \(M_a\), without adding a row. The fresh stage has weight \(-R_0/N_5(t)\ne0\) and defect \(G(t)\).

For each recycled singleton let
\[
 d_l\coloneqq M_{c_l}-W_{c_l}g_l
       =-\frac{R_0(G(c_l)-g_l)}{N_t'(c_l)}\ne0.
\]
**Pay the squared moments.** By (M4), the baseline \(-R_0G(s)^2/N_t'(s)\) changes the zeroth and first square moments by \(0,-R_1^2/R_0\). The two-defect split at \(a\) adds
\[
 B(t)\coloneqq\frac{R_0(G(a)-g_a^-)(G(a)-g_a^+)}{N_t'(a)}.
\]
At each recycled singleton (M5) adds \(s_l\coloneqq d_l(Y_l-G(c_l))\). Thus choose
\[
 s_i+s_j=-B(t),\qquad c_i s_i+c_j s_j=-R_2+R_1^2/R_0-aB(t),
\]
where \(R_2=\mathbf b_H^{\mathsf T}C\mathbf g^{\odot2}\).

These equations give admissible choices \(Y_l=G(c_l)+s_l/d_l\) for all but finitely many rational fresh clocks. If \(B\) is nonzero, it has a simple pole at \(t=a\). Both \(s_l\) have a nonzero coefficient of that pole because both recycled clocks differ from \(a\), and neither reciprocal \(1/d_l\) vanishes there. Thus neither \(Y_l\) is identically \(g_l\). If \(B=0\), each \(s_l\) is constant; a nonzero one gives a nonconstant affine \(Y_l\), and a zero one gives \(Y_l=G(c_l)\ne g_l\). Choosing \(t\) away from the old clocks and the collision roots gives three nonzero weights at distinct new-stage clocks. The signed-moment criterion constructs the actual three rows.

A fresh clock is necessary in this class: on just the five old nodes the degree-four quadrature weights are unique, so no recycled-only continuation could correct \(R_0\ne0\). Together with the precision-five case, this covers all five-distinct rational heads under the stated independent-defect hypotheses. It does not decide the minimum number of added rows.

### Four distinct clocks: two fresh clocks suffice

A full alias-free \(E_3\) six-stage explicit order-five head has \(\mathbf g\ne0\): at the first nonzero clock the earlier clocks vanish, so \(g_i=-c_i^2/2\); a nonzero clock exists by \(\mathbf b_H^{\mathsf T}\mathbf c=1/2\). The original head has \(c_1=0,c_6=1\). For the latter, full \(E_3\) gives \(\mathbf b_H^{\mathsf T}H=\mathbf b_H^{\mathsf T}(I-C)\) by the order-five unary and clock-marked conditions. Its last weight is nonzero, since otherwise a five-stage order-five head would result by deleting the last stage. There must be at least four distinct clocks: with only \(0,1\) and at most one other clock \(r\), the polynomial \(X(1-X)(X-r)^2\) would vanish at all the clocks but have positive integral.

Suppose there are four distinct clocks and \(\mathbf g,C\mathbf g\) are independent. At one clock the old stage-coordinate functionals on the six-column basis span at most two dimensions, so precisely two clocks \(a,b\) are duplicated, with unequal defects in each pair. Call the singleton clocks \(u,v\). This case occurs in the already checked control at clocks \((0,1/4,7/10,1/4,7/10,1)\), with basis determinant \(-4597803/32768000000\).

Let \(N_4\) be the old monic nodal polynomial. Here \(R_0\ne0\) by the rational four-node quadrature obstruction. In fact any order-six continuation must use **at least two distinct fresh clock values**, regardless of its rows or weights: \(\int N_4=0\), but \(\int XN_4=-R_0\ne0\). Thus \((X-t)N_4\) rules out a quadrature on the old clocks plus just one \(t\), even with repeated stages at \(t\).

**Moment construction.** Write \(w_s,m_s\) for the old group weight and first defect moment; the latter satisfies \(m_sN_4'(s)=R_1\) by (M4). Introduce two distinct rational fresh clocks \(x,y\), and put \(N_6=(X-x)(X-y)N_4\), \(r=R_1/R_0\). For a quadratic \(G\) with leading coefficient \(r\), prescribe
\[
 W_s\coloneqq w_s-\frac{R_0}{N_6'(s)},\qquad
 M_s\coloneqq\frac{R_1(s-x)(s-y)-R_0G(s)}{N_6'(s)},
 \tag{4A}
\]
using old weight zero at the fresh clocks. The first values give degree-five quadrature, and the numerator in the second is affine, so the first defect moments through degree three vanish. At each fresh clock use defect \(G(s)\); an untouched singleton requires \(G(s)=g_s\). Each duplicate's old weights can be split to give \(W_s,M_s\).

By (M4), the baseline \(-R_0G(s)^2/N_6'(s)\) changes the zeroth and first square moments by \(0,-R_1^2/R_0\). At a duplicate \(s\in\{a,b\}\), the two-defect split adds
\[
 B_s\coloneqq\frac{R_0\Pi_s}{N_6'(s)},\qquad
 \Pi_s\coloneqq (G(s)-g_s^-)(G(s)-g_s^+).
\]
Set \(E\coloneqq R_2-R_1^2/R_0\), and \(J_s\coloneqq(s-x)(s-y)\). If we recycle clock \(z\), the required condition and the remaining square adjustment are
\[
 E+(a-z)B_a+(b-z)B_b=0,\qquad \sigma=-B_a-B_b.
 \tag{4B}
\]
At a recycled singleton, (M5) gives the new defect \(G(z)+\sigma/d\), with \(d=-R_0(G(z)-g_z)/N_6'(z)\ne0\). It must differ from \(g_z\) for the new weight to exist and be nonzero. At a duplicate only \(\sigma\ne0\) is needed: choose any third distinct defect.

**Solve (4B).**

* If \(E=0\), recycle \(v\). Choose \(G\) through the untouched singleton \(u\) with its prescribed leading coefficient, avoiding \(G(v)=g_v\) and both zeros of each \(\Pi_a,\Pi_b\). These exclude only finitely many slopes. The centered equation has form \(L_a/J_a+L_b/J_b=0\), with both \(L_a,L_b\ne0\). Solving for \(y\) gives the nonconstant fractional-linear map
  \[
       y=\frac{L_a b(b-x)+L_b a(a-x)}{L_a(b-x)+L_b(a-x)} ,
  \]
  which exchanges \(a,b\). Moreover \(\sigma=(a-b)B_a/(b-v)\) has a nonzero pole as \(x\) approaches \(a\), while \(1/d\), proportional to \(J_v\), is nonzero there. Thus the new defect is not identically the old one. Avoid finitely many rational \(x\) to obtain distinct fresh clocks and a nonzero recycled weight.

* If \(E\ne0\), let \(G_0\) be the quadratic with prescribed leading coefficient fitting both singletons. If either \(\Pi_s(G_0)\ne0\), leave that duplicate untouched, say \(b\), and recycle the other duplicate \(a\). Then \(B_b=-E/(b-a)\) fixes \(J_b\) to a nonzero rational constant. Choose \(y=b-J_b/(b-x)\). If \(\Pi_a=0\), the adjustment is \(-B_b\ne0\); otherwise \(B_a\) tends to zero as \(x\) approaches \(b\), so \(\sigma\) is not identically zero.

  If instead both \(\Pi_a(G_0)=\Pi_b(G_0)=0\), denote the nonzero differences from \(G_0\) to the other old defect at each duplicate by \(\Delta_a,\Delta_b\). For an untouched singleton \(w\in\{u,v\}\), the slopes that hit those alternative defects in \(G=G_0+\eta(X-w)\) are \(\Delta_a/(a-w),\Delta_b/(b-w)\). They cannot agree for both \(w=u\) and \(w=v\): cross multiplication would first give \(\Delta_a=\Delta_b\), then \(a=b\). Choose the anchor where they differ, and take one of the two alternative slopes. This kills exactly one duplicate term, say \(B_a\), and changes the defect at the recycled singleton \(z\ne w\). Then \(B_b=-E/(b-z)\) is again nonzero and fixes \(J_b\ne0\). With \(y=b-J_b/(b-x)\), the adjustment \(-B_b\) is constant nonzero, while \(1/d\), proportional to \(J_z\), has a pole as \(x\) approaches \(b\). Hence the recycled defect avoids collision for generic rational \(x\).

In the nonzero-\(E\) cases the map \(x\mapsto y\) is nonconstant and not the identity, so old-clock collisions and \(x=y\) also exclude only finitely many choices. In all cases the two fresh weights \(-R_0/N_6'(x),-R_0/N_6'(y)\) and the recycled weight can be nonzero at three distinct new-stage clocks. The signed-moment criterion gives the physical rows.

For completeness, **two physical rows** would have to use two distinct fresh clocks with no recycling. The first moments then force \(G_0\) through both singletons, and the two square equations are \(B_a+B_b=0,\ E+aB_a+bB_b=0\). For \(E=0\) this is possible exactly when both \(\Pi_a(G_0),\Pi_b(G_0)\) vanish. For \(E\ne0\) both products must be nonzero, and the equations fix \(B_a=-E/(a-b)\), \(B_b=E/(a-b)\), hence \(J_a,J_b\). These determine \(x+y=a+b-(J_a-J_b)/(a-b)\) and \(xy=J_a-a^2+a(x+y)\). Eight rational stages exist exactly when the resulting quadratic has two distinct rational roots outside the old clocks. The sufficiency construction needs only one earlier nonzero-weight donor and therefore also works with two appended rows.

### Consolidated rational bound

Every rational six-stage explicit order-five head without a model alias
has full \(E_3\) and reaches order at least six in at most nine stages.
Indeed \(F_2\) contains the nonzero quadratic defect \(\mathbf g\), and a
plateau \(F_2=F_3\) would be \(A,C\)-invariant and contain \(\mathbf c\)
by the [invariant-space observation](#why-the-span-is-forced-if-the-parallel-extension-exists).
This contradicts the ordinary output. Thus \(\dim F_3\ge2\). In the
absence of an alias the four scalar polynomial directions give
\(\dim E_3=4+\dim F_3\ge6\); in the aliased case the one-dimensional
bound on aliases from [equation (1)](#a-prefix-null-test-that-forces-a-longer-sequential-suffix)
gives \(\dim E_3\ge5\).

For the alias-free construction, the independent-\(C\mathbf g\) branch
has four, five, or six distinct clocks, covered by the constructions
above. If \(C\mathbf g=a\mathbf g\), some nonzero clock has zero defect:
otherwise all clocks lie in \(\{0,1,a\}\), already ruled out. The
clean-support criterion applies.

### Breaking the polynomial ambiguity with one exact endpoint

Every rational \(s\)-stage explicit order-five head has an explicit continuation of exact order six in **\(s+3\) stages over \(\mathbb Q(\sqrt5)\)** and **\(s+4\) stages over \(\mathbb Q\)**. The old stage rows remain fixed, and their output weights may be replaced. In particular every rational six-stage head reaches nine stages over the reals, even when its weight vectors through order four have a polynomial-model alias. This endpoint construction uses ten stages over the rationals for a six-stage prefix; the [separate classification](#four-and-inexact-five-clocks-at-a-full-rank-aliased-head) proves that nine suffice.

Use the same polynomial model \(P_t(X)=|t|X^{|t|-1}/t!\). The [prefix-null test](#a-prefix-null-test-that-forces-a-longer-sequential-suffix) shows that the model of any relation through order four with zero head vector is a multiple of \(R\) from (1).

Append first an endpoint stage with incoming row \(\mathbf b_H^{\mathsf T}\), where \(\mathbf b_H\) is the original order-five output. Its clock is \(1\), and its actual profile for each tree through order six equals \(P_t(1)\): every child has order at most five, so its primitive is supplied by the original output. An actual zero relation in the enlarged head through order four must consequently satisfy \(P(1)=0\). Since \(R(1)=1/12\), the enlarged head has no model alias. It therefore admits a linear decoder from its order-four weight-vector span to the polynomials, extended to the whole ambient stage space.

Now reuse the old origin and this new endpoint in a quadrature rule exact through degree five. Append just its other nodes, placing one interior node \(z\) last. For each earlier interior row, use only taps into the enlarged head: apply \(P\mapsto\int_0^{c_i}P(X)\,dX\) to the decoded model. These rows give the exact stage profiles through tree order five, because every child has order at most four. Denote the assembled quadrature output by \(\boldsymbol\beta\). Set the last row by
\[
 \beta_{\rm end}\,\mathbf a_{\rm end}^{\mathsf T}
 \coloneqq \boldsymbol\beta^{\mathsf T}(zI-C)+(1-z)\mathbf b_H^{\mathsf T}
         -\sum_{i<{\rm end}}\beta_i\mathbf a_i^{\mathsf T},
 \tag{A1}
\]
with the old output padded by zeros and with the proposed clock \(z\) in \(C\). Its last coefficient vanishes, so this row is explicit.

To check the last stage, take a child tree of order at most four with model \(P\). Its contribution at the last coordinate on the right of the adjoint in (A1) is zero. The tested adjoint value is
\[
 \sum_i\beta_i(z-c_i)P(c_i)+(1-z)\int_0^1P(X)\,dX
   =\int_0^1(1-X)P(X)\,dX.
\]
Every earlier supported row, including the appended endpoint, gives its exact primitive. The quadrature sum of all exact primitives is also \(\int_0^1(1-X)P(X)\,dX\). Subtracting the earlier rows proves that the last row gives \(\int_0^zP(X)\,dX\), in particular clock \(z\) when \(P=1\). Thus all supported stages have exact profiles through order five. Quadrature pays the leaf and all branching trees through order six. For a unary tree, (A1) pays the same integral against \(1-X\) of its child model even through order five, using the original order-five output in the term \((1-z)\mathbf b_H^{\mathsf T}\).

The four-node Lobatto rule uses \(0,(1-1/\sqrt5)/2,(1+1/\sqrt5)/2,1\) with weights \((1,5,5,1)/12\). After the endpoint, it appends only two interior rows. The rational rule uses \(0,1/5,1/2,4/5,1\) with weights \((1/16,125/432,8/27,125/432,1/16)\), so it appends three interior rows after the endpoint. Both have precision five; their cleared seventh-order bush defects are \(1/300\) and \(1/1000\), making the resulting order exactly six.

An independent exact replay reused the [two existing aliased heads](#a-prefix-null-test-that-forces-a-longer-sequential-suffix) and the earlier Lobatto evaluator. For the portable Hairer–Nørsett–Wanner head and the classical RK4 completion, respectively, the old numeric/joint ranks through order four are \(6/7\) and \(5/6\); after the endpoint the numeric ranks are \(7\) and \(6\). For both fixed heads, each construction passes all 37 conditions with the stated cleared bush defect. The prefix-null lower bound makes nine the minimum over \(\mathbb Q(\sqrt5)\) and over \(\mathbb R\) for these aliased six-stage heads. The [clean-clock construction](#a-rational-nine-stage-consequence-for-every-aliased-head-with-a-clean-nonzero-clock) below also attains nine over \(\mathbb Q\) for these two heads.

### The possible grade-three ranks of a six-stage order-five head

Over a characteristic-zero field let \(E_3\) be the numeric span of weight vectors through order four, and keep both numeric and polynomial components in the paired space. Let \(F_3\) consist of numeric vectors paired with model zero and let \(Z_3\) consist of models paired with numeric zero. The pure powers through degree three surject onto the model coordinates. The four other possible generators are the exact defects \(\mathbf g,C\mathbf g,\mathbf h,A\mathbf g\). Hence
\[
                    \dim E_3=4+\dim F_3-\dim Z_3.
\]
The [prefix-null test](#a-prefix-null-test-that-forces-a-longer-sequential-suffix) gives \(Z_3\subseteq K R\). The defect \(\mathbf g\) is nonzero at the first nonzero clock, and the [invariant-subspace argument](#why-the-span-is-forced-if-the-parallel-extension-exists) rules out both \(C\mathbf g,A\mathbf g\) lying in its line. Thus \(\dim F_3\ge2\).

Since \(E_3\) fits in six stage coordinates, the only triples \((\dim E_3,\dim F_3,\dim Z_3)\) are
\[
                     (6,2,0),\qquad(5,2,1),\qquad(6,3,1).
\]
Thus absence of a grade-three alias already forces full rank. The [existing exact rational controls](verify-minimal-prefix-beta.py) realize both aliased cases: the classical RK4 completion has rank five and null model \(R\); the portable Hairer–Nørsett–Wanner head has rank six and null model \(-20R\). The coefficient anchors are [the classical literal](README.md#one-rational-example-and-the-field-exception) and [the portable HNW tableau](../erk-five-ring-witness/README.md). The existing replay checks the nonzero minors and both exact null identities; no additional fixture is required.

### What three appended rows must do when an alias is present

Suppose now that \(Z_3\ne0\) and that there is an order-six continuation with exactly three new rows. Normalize a relation through tree order four to the pair \((0,R)\) on the head. On the suffix let its actual vector be \(\mathbf r\), the clocks be \(x,y,z\) in stage order, and write \(Z=\operatorname{diag}(x,y,z)\), \(\boldsymbol\beta\) for the suffix output and
\[
 D=\begin{pmatrix}0&0&0\\ d&0&0\\ e&f&0\end{pmatrix},\qquad
 \delta\coloneqq\ell_2(R)=1/1440 .
\]
Unary extension propagates the zero-head vector using \(D\), and clock marking uses \(Z\). Evaluating the actual paid combinations through order six gives
\[
\begin{gathered}
 \boldsymbol\beta^{\mathsf T}\mathbf r
 =\boldsymbol\beta^{\mathsf T}Z\mathbf r
 =\boldsymbol\beta^{\mathsf T}D\mathbf r=0,\\
 \boldsymbol\beta^{\mathsf T} Z^2\mathbf r=2\delta,\qquad
 \boldsymbol\beta^{\mathsf T} D^2\mathbf r=\delta,\qquad
 \boldsymbol\beta^{\mathsf T} ZD\mathbf r=-\delta,\qquad
 \boldsymbol\beta^{\mathsf T} DZ\mathbf r=-2\delta .
\end{gathered}
\]
The last two signs follow from integrating \(XJR\) and \(J(XR)\), respectively, where \(JP(X)=\int_0^X P\). These are consequences of the order conditions of the actual continuation; no decoder or factorization on the new stages is assumed.

In particular \(\beta_3fd r_1=\delta\). Subtracting \(z\boldsymbol\beta^{\mathsf T}D\mathbf r\) from the \(ZD\) equation gives \(\beta_2(y-z)d r_1=-\delta\). Subtracting \(x\boldsymbol\beta^{\mathsf T}D\mathbf r\) from the \(DZ\) equation gives \(\beta_3f(y-x)r_2=-2\delta\). Thus \(y\ne x,z\); if \(x=z\), the first two clock moments of \(\mathbf r\) contradict the nonzero \(\beta_2r_2\). The three clocks are distinct, and Vandermonde inversion gives, with \(c_1'=x,c_2'=y,c_3'=z\),
\[
       \beta_i r_i=\frac{2\delta}{\prod_{j\ne i}(c_i'-c_j')}.
\]
All three new weights and alias values are nonzero. The same equations give
\[
 \beta_2d=\frac{\beta_1(y-x)(z-x)}{2(z-y)},\qquad
 \beta_3f=\beta_2(z-y),\qquad
 \beta_3e=\beta_1(z-x)-\beta_2d .
\]
In particular \(\boldsymbol\beta^{\mathsf T}D=\boldsymbol\beta^{\mathsf T}(zI-Z)\) and \(D^2\ne0\). The three suffix taps are determined entirely by the new clocks and weights. These identities do not give a rational continuation by themselves; they impose the necessary chain on any putative nine-stage continuation of an aliased six-stage head.

### A signed-moment criterion for an aliased head

Let \(H,\mathbf b_H\) be a rational six-stage order-five head with an alias through tree order four. Its null models are exactly the multiples of \(R\). The criterion below also works over any characteristic-zero field. It uses the three forced suffix taps, rather than a square-zero suffix.

Choose distinct new clocks \(x,y,z\), nonzero new weights, and arbitrary old output weights. Prescribe values of \(\mathbf g,\mathbf h,\mathbf k=A\mathbf g\) at the three new stages, retaining the actual old values. These determine all proposed profiles through order four, using the pure clock powers and \(C\mathbf g\). Require the following paid moments, with \(\boldsymbol\beta\) the combined output:
\[
\begin{gathered}
 \boldsymbol\beta^{\mathsf T}\mathbf c^{\odot j}=1/(j+1)\quad(0\le j\le5),\\
 \boldsymbol\beta^{\mathsf T}C^j\mathbf g=0\quad(0\le j\le3),\qquad
 \boldsymbol\beta^{\mathsf T}C^j\mathbf h
   =\boldsymbol\beta^{\mathsf T}C^j\mathbf k=0\quad(0\le j\le2),\\
 \boldsymbol\beta^{\mathsf T}\mathbf g^{\odot2}
 =\boldsymbol\beta^{\mathsf T}C\mathbf g^{\odot2}
 =\boldsymbol\beta^{\mathsf T}(\mathbf g\odot\mathbf h)
 =\boldsymbol\beta^{\mathsf T}(\mathbf g\odot\mathbf k)=0 .
\end{gathered}                                                        \tag{A2}
\]
Also require that the first new stage's proposed reads \(g_1,xg_1,h_1,k_1\) respect every linear relation among the four head defect columns \(\mathbf g,C\mathbf g,\mathbf h,\mathbf k\). This means precisely that they define a linear functional on \(F_3\).

These conditions are necessary and sufficient for an order-six continuation with the prescribed data. Necessity of (A2) comes from clock marks and products of the homogeneous zero-model defects. To see the first-stage restriction, apply the paid functional \(\boldsymbol\beta^{\mathsf T}(zI-C)A\) to a relation with both numeric head vector and model zero. Only the first new value can contribute, with coefficient \(B=\beta_2(z-y)d\ne0\) from the forced suffix taps. Hence that value must also be zero. This uses actual order conditions and assumes no common factorization of the new stage profiles.

**Constructing the rows.** Set \(d,e,f\) to the forced tap formulas. Let \(\psi_1(v,P)\) be the first new stage's proposed evaluation on the paired space through order four: it reads \(P(x)\) on the pure clock model and is linear on \(F_3\) by the extra requirement. For a head pair \((v,P)\) prescribe the head covector \(L\) by
\[
       L v\coloneqq\int_0^1(z-X)JP(X)\,dX-B\psi_1(v,P).
       \tag{A3}
\]
This depends only on \(v\). Indeed, on the sole null direction \((0,R)\), the integral is \(\delta=1/1440\). By (A2) the three evaluations \(r_i\) of this null pair satisfy \(\sum\beta_i r_i=\sum\beta_i c_i'r_i=0\), \(\sum\beta_i(c_i')^2r_i=2\delta\). Their Vandermonde values give \(B r_1=\delta\) with the forced \(d\). Thus (A3) kills every null pair. Extend \(L\) arbitrarily off \(E_3\).

Choose the first incoming head row \(S_1\) to give the prescribed unary profiles through child order three. This is a linear solve on the independent columns \(\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf g\); independence follows from the paid quadratic Hilbert moments and \(\mathbf g\ne0\). Set the second incoming head row \(S_2\) by
\[
 \beta_2(z-y)S_2=L-\sum_{\rm old}\beta_i(z-c_i)H_{i,:}-\beta_1(z-x)S_1 .
\]
This makes the actual second low profiles agree with their assignments: \(\boldsymbol\beta^{\mathsf T}(zI-C)A\) now has the exact value on each child through order three by (A3), and its value on the prescribed unary extensions agrees by (A2). The old and first new rows already agree, and the second new coefficient is nonzero.

Finish with the generalized adjoint row (A1). Its suffix entries are exactly \(e,f,0\) by the forced tap identities. Its clock and its values of \(\mathbf g,\mathbf h,\mathbf k\) are the proposed ones, by the adjoint, the paid moments (A2), and its nonzero output weight. The output and its clock mark are therefore exact through size four. At size five, branching conditions and their clock marks follow from (A2); the unary conditions use the adjoint and (A3). At size six, the unary conditions again use the adjoint, the trees with a leaf child use the clock marks, and the remaining two forks use the \( \mathbf g\odot\mathbf h,\mathbf g\odot\mathbf k\) moments in (A2). This checks all shapes without any assumption that the whole suffix has a common profile factorization.

### An affine test for three added rows at an aliased head

Let a six-stage explicit order-five head have an alias through order four, over a characteristic-zero field. **In every order-six continuation by three rows, the three new quadratic defects are values of one affine function \(L\) of the clock.** This holds whether \(E_3\) has rank five or six.

**Exact test when \(E_3\) spans the head.** Choose an affine \(L\) and old output weights \(\beta_i\) satisfying
\[
 \beta_i\bigl(g_i-L(c_i)\bigr)=-(b_H)_i L(c_i)\qquad(1\le i\le6).
 \tag{AF1}
\]
Where \(g_i\ne L(c_i)\) this fixes \(\beta_i\). At equality it is impossible if \((b_H)_iL(c_i)\ne0\), and otherwise \(\beta_i\) is free. In particular an origin weight is free if \(L(0)=0\). A continuation with these old weights and new defects \(L(c)\) exists **if and only if**
\[
 m_j\coloneqq\frac1{j+1}-\sum_{i=1}^6\beta_i c_i^j,\qquad 0\le j\le5,
 \tag{AF2}
\]
are the moments of a rule on three distinct clocks with nonzero weights. These clocks need not be fresh.

**The signed three-node Hankel test.** For fixed data in (AF1), form
\[
 M\coloneqq(m_{i+j})_{0\le i,j\le2},\qquad
 Q(X)\coloneqq X^3+q_2X^2+q_1X+q_0 .
 \tag{AF3}
\]
The residual rule exists exactly when \(M\) is invertible and \(Q\), found by solving
\(M(q_0,q_1,q_2)^{\mathsf T}=-(m_3,m_4,m_5)^{\mathsf T}\), splits into three distinct roots in the coefficient field. A rule gives the Vandermonde factorization of \(M\) with its nonzero weights on the diagonal; no positivity condition is used. Conversely, solve the first three moments for weights at the roots. The equations for \(Q\) annihilate its multiples through degree five, so division by \(Q\) pays the other three moments. Invertibility then ensures that all weights are nonzero. Over \(\mathbb Q\), a nonsplit cubic excludes only the chosen \(L\) and free weights.

**Necessity.** The [forced suffix taps](#what-three-appended-rows-must-do-when-an-alias-is-present) give three distinct new clocks. First interpolate their defects by \(L\) of degree at most two. On the old rows let \(\mathbf d^{\mathsf T}\) have entries \(\beta_i(g_i-L(c_i))\). The first-defect moments and quadrature in (A2) give
\[
 \mathbf d^{\mathsf T}C^j\mathbf1=-\int_0^1 X^jL(X)\,dX\quad(0\le j\le3).
\]
The four product conditions in (A2) still vanish if the first \(\mathbf g\) in each product is replaced by \(L(\mathbf c)\): they use the first moments through degree three for \(\mathbf g\) and through degree two for \(\mathbf h,\mathbf k\). Hence \(\mathbf d^{\mathsf T}\) annihilates \(\mathbf g,C\mathbf g,\mathbf h,\mathbf k\), which span \(F_3\). This space contains \(R(\mathbf c)\): subtract the alias \((0,R)\) from the pure clock pair \((R(\mathbf c),R)\). Thus \(\int_0^1 LR=0\). The integrals of \(R,XR,X^2R\) are \(0,0,1/720\), so \(L\) is affine.

The old order-five conditions now show that \(-\mathbf b_H^{\mathsf T}L(C)\) agrees with \(\mathbf d^{\mathsf T}\) on the four pure clock powers and the four defect columns. Those columns span \(E_3\). At rank six the two rows coincide, giving (AF1); at rank five their difference only has to annihilate \(E_3\).

**Sufficiency.** Take the three-node rule in (AF2) and assign \(g=L(c)\) there. Equation (AF1) and the old moments give the first defect moments through degree three. Assign the three new values of each head defect column by solving its zeroth through second weighted moments. This is linear on \(F_3\), and gives the prescribed \(\mathbf g,C\mathbf g\) by uniqueness. It therefore respects the first-row relations and supplies \(\mathbf h,\mathbf k\). For each product in (A2), the part with \(L(\mathbf c)\) in place of the first \(\mathbf g\) vanishes by the first moments. The remainder is the old row \(-\mathbf b_H^{\mathsf T}L(C)\) on a defect column, which the old order-five conditions annihilate. The [aliased moment construction](#a-signed-moment-criterion-for-an-aliased-head) gives the physical rows.

**When recycling cannot work.** Over \(\mathbb Q\), suppose this full-rank aliased head has six distinct old clocks, no clean nonzero clock, and degree-five old quadrature. If all three new clocks were old, uniqueness of the six-node quadrature would fix each combined group weight to its old value. At every untouched clock (AF1) would give \((b_H)_i g_i=0\). The old rule could then use only the origin and at most three touched nonzero clocks, contrary to the [four-node rational obstruction](#sufficiency-use-one-endpoint-row-to-impose-the-adjoint). Thus at least one new clock must be fresh.

**A splitting certificate from old data.** For the full-rank head with six distinct old clocks and degree-five old quadrature, suppose \(R_1\ne0\). Let \(N\) be the old nodal polynomial and \(G\) the interpolant of the old defects of degree at most five. By (M4), the old first-defect numerator is \(R_1X(X-\theta)\) for some \(\theta\) in the coefficient field, rational for rational data. Let \(L\) interpolate \(G\) at \(0,\theta\), using its tangent at zero when \(\theta=0\). If
\[
 H_3(X)\coloneqq\frac{G(X)-L(X)}{X(X-\theta)}
 \tag{AF4}
\]
is cubic and splits into distinct roots away from the old clocks, set \((b_H)_i-\beta_i=R_1/(H_3(c_i)N'(c_i))\). This satisfies (AF1), including at \(0,\theta\) if old, where \(g_i=L(c_i)\) and \((b_H)_i g_i=0\) make the weight free. The new root weights are \(-R_1/(H_3'(r)N(r))\). Their moments satisfy (AF2) because the simple-fraction coefficients of \(R_1X^j/(H_3N)\) sum to zero for \(0\le j\le5\). This is a sufficient certificate, not a claim of splitting for every head.

### Signed degree-five quadrature with two free old weights

Let \(m\) be a linear functional on polynomials of degree at most five over an infinite field. Fix two distinct clocks \(a,b\), whose weights are free, and any finite forbidden set containing them. Define
\[
 \nu_j\coloneqq m\bigl(X^j(X-a)(X-b)\bigr)\quad(0\le j\le3),\qquad
 D(T)\coloneqq(\nu_2-T\nu_1)^2-(\nu_1-T\nu_0)(\nu_3-T\nu_2).
\]
There is a quadrature for \(m\) using \(a,b\) and three distinct clocks outside the forbidden set, all three new weights nonzero, **if and only if** \(D\) is not the zero polynomial. The two old weights are allowed to vanish. In particular the test does not require a positive measure or a chosen cubic that already splits.

First reduce to the functional \(\nu\) on degree at most three. In a rule for \(m\), multiply the new weight at \(s\) by \((s-a)(s-b)\) to obtain a rule for \(\nu\). Conversely divide the three weights of a rule for \(\nu\) by those factors. The residual for \(m\) annihilates every polynomial divisible by \((X-a)(X-b)\), so it is a unique combination of the two free evaluations.

For \(D\ne0\), choose distinct clocks \(x,y\) outside the forbidden set and set
\[
 z\coloneqq\frac{\nu(X(X-x)(X-y))}{\nu((X-x)(X-y))}.
\]
The denominator is not identically zero, since that would make \(\nu_0,\nu_1,\nu_2\) zero. Interpolation pays through degree two; the definition of \(z\) pays the monic cubic nodal polynomial and therefore every degree-three test. The interpolation weight at \(z\) has nonzero numerator \(\nu((X-x)(X-y))\). Multiplying the numerator of the weight at \(x\) by that same denominator gives \(D(y)\); at \(y\) it gives \(D(x)\). Thus each weight is generically nonzero.

A collision \(z=s\) with a fixed forbidden site would be an identity only if \(\nu((X-s)(X-x)(X-y))\) vanished identically in \(x,y\). The coefficients would give \(\nu_{j+1}=s\nu_j\) for \(j=0,1,2\) and hence \(D=0\). An identity \(z=x\) would make \(\nu((X-x)^2(X-y))\) identically zero; its \(x^2\) and constant coefficients force \(\nu_0,\ldots,\nu_3\) to vanish. The same argument handles \(z=y\). All exclusions are therefore finitely many proper polynomial conditions. Choose \(x\) outside the finite set making any of them identically zero in \(y\), then choose \(y\) outside the remaining finite root sets.

Finally if \(D=0\) and \(\nu_0\ne0\), its three coefficients give \(\nu_j=\nu_0(\nu_1/\nu_0)^j\) for \(0\le j\le3\). The nodal cubic of any rule must then contain this point mass's clock, and uniqueness of the weights through degree two makes the other two weights zero. If \(\nu_0=0\), the quadratic and constant coefficients give \(\nu_1=\nu_2=0\), with \(\nu_3\) unrestricted. The first three equations of a rule on three distinct clocks would already force all its weights to be zero.

For the affine continuation criterion, apply the lemma to the residual after the forced old weights when two distinct old clocks have free pole weights. For example, a line through the pure origin and a dormant nonzero stage's defect leaves exactly those two weights free, unless it creates further compatible poles (which may be assigned first). In the clean-clock case take \(L=0\), keep \(a=0,b=d\ne0\) free and set all other old weights to zero. Then \(m=\int_0^1\), and the quadratic coefficient of \(D\) is \(-(10d^2-12d+3)/720\), nonzero for rational \(d\). Thus the clean-clock construction is a special case of the same criterion. No claim is made that a suitable two-pole line exists for every head.

### A rational nine-stage consequence for every aliased head with a clean nonzero clock

If an old stage has \(c_i\ne0\) and \(g_i=0\), retain this stage and the origin as the only old output-supported stages. Use the quadrature step of the [one-clean-clock construction](#exactly-when-three-rational-rows-suffice-with-stage-order-two-on-the-output-support) to choose three further distinct rational clocks. This step does not use a decoder. All three new weights are nonzero. Assign \(g=0\) at each new stage. For each of the old defects \(\mathbf h,\mathbf k\), solve the three-by-three weighted Vandermonde system for its three new values so the zeroth through second clock moments vanish. These solves are linear in the old numeric defect column. They therefore preserve every relation in \(F_3\) at the first new stage, including those involving \(\mathbf g,C\mathbf g\), whose prescribed values are zero. All the remaining defect moments in (A2) already vanish because \(g=0\) on the output support. This proves a rational continuation with three added rows. The alias lower bound makes nine total stages minimal for a six-stage head.

In particular this covers the aliased proportional-clock case: if \(C\mathbf g=a\mathbf g\) and no nonzero clock were clean, all old clocks would lie in \(\{0,a\}\), contradicting degree-four quadrature applied to the square of their nodal polynomial. It also covers every classical RK4 completion above, whose old first endpoint stage is clean.

Both existing alias controls have a clean old clock at \(1\). Use original stages at \(0,1\) with weights \(1/16,1/16\), new clocks \(1/5,1/2,4/5\) with weights \(125/432,8/27,125/432\), and zero weights at the other old stages. Their forced suffix taps are \(d=75/256,\ e=3/10,\ f=192/625\). The specified new \(h,k\) values are:
\[
\begin{array}{c|cc}
 & (h_1,h_2,h_3)&(k_1,k_2,k_3)\\
\text{portable HNW}&(-17/100,17/32,-17/25)&(3/100,-3/32,3/25)\\
\text{classical control}&(1/100,-1/32,1/25)&(-3/200,3/64,-3/50).
\end{array}
\]
The canonical linear solves above were independently evaluated on the existing literal heads with exact arithmetic, verifying all 37 conditions and the cleared seventh-order bush defect \(1/1000\) for each. The [next section](#rational-continuations-for-rank-five-aliased-heads) deals with further rank-five cases without a clean clock.

### Rational continuations for rank-five aliased heads

A rational explicit six-stage order-five head with \(\dim E_3=5\) has rational minimum nine. The alias gives the lower bound. The [clean-clock construction](#a-rational-nine-stage-consequence-for-every-aliased-head-with-a-clean-nonzero-clock) attains nine in the proportional-clock branch. For the independent branch, construct the required moment data by the number of distinct clocks.

In the independent branch \(F_3=\operatorname{span}(\mathbf g,C\mathbf g)\), and the alias gives
\[
 R(\mathbf c)=(\alpha I+\eta C)\mathbf g,\qquad
                \eta R_1=\tfrac1{720}+\tfrac56 R_0 .                 \tag{P1}
\]
The second equation is the weighted evaluation after multiplication by \(C^2\). Every rational nonzero clock has nonzero defect, since \(R\) has no nonzero rational root. Repeated clocks have equal defects except possibly at the origin, where unequal defects require \(\alpha=0\).

Both \(\mathbf h,\mathbf k\) lie in \(\operatorname{span}(\mathbf g,C\mathbf g)\). Thus any of the clock, first and squared moment data in (M1) suffice for the aliased criterion (A2)–(A3): assign \(h,k\) at every new stage using their fixed affine-in-clock multiples of \(g\). Their paid moments are then in (M1), and the first-row defect relation is respected. It remains to find that signed data; no square-zero suffix is assumed.

**At least four rational clocks.** The origin is always a clock; no assumption on the last clock is needed here. On at most two distinct nodes the squared nodal polynomial contradicts degree-four quadrature. If the three clocks were \(0,a,b\), integrating \(X(X-a)(X-b)\) and its product with \(X\) would give \(a+b=6/5\) and \(ab=3/10\). The discriminant \(6/25\) is not a rational square.

**Six distinct clocks.** If \(R_0=0\), (P1) gives \(\eta R_1\ne0\). The six-node interpolant of \(g\) has degree at least four: degree at most three would force \((\alpha+\eta X)G(X)=R(X)\) as a polynomial, hence \(\deg G\le2\). A nonzero quadratic profile \(g\) is impossible by its three vanishing clock moments and degree-four quadrature. The precision-five one-fresh proof therefore applies verbatim from its choice of four untouched nodes onward.

If \(R_0\ne0\), the four-column space \(L=\operatorname{span}(\mathbf1,\mathbf c,\mathbf c^{\odot2},\mathbf g)\) has rank four, again by the three vanishing moments. The column \(R_1\mathbf c^{\odot3}-R_0C\mathbf g\) is independent of \(L\). For \(\eta=0\), \(g=R(c)/\alpha\) is cubic and the column has a nonzero quartic part. For \(\eta\ne0\), \(g\) cannot be cubic by the same polynomial identity as above, and modulo \(L\) the column is \(\mathbf c^{\odot3}/(720\eta)\), by (P1). Use the cofactor selection in the one-fresh inexact-quadrature proof, choosing the first omitted clock \(a\ne0\) in the support of the left null vector. At most one other omission can give a quadratic fit on the four untouched nodes. Otherwise two fits agree on a shared triple and put \(g\) on a quadratic \(P_2\) off \(a\). Then \((C-aI)\mathbf g\) equals the clock polynomial \((X-a)P_2(X)\) in the head. This is a nonzero pure model alias (by independent \(\mathbf g,C\mathbf g\)); hence it is a multiple of \(R\), impossible at rational \(a\ne0\). The same one-fresh proof now gives the moment data.

**Five distinct clocks.** Suppose \(R_0\ne0\) and the repeated clock has unequal defects. The four adjusted singleton points in the [five-clock proof](#five-distinct-clocks-without-old-precision-five-quadrature) cannot be collinear: a quadratic \(G\) of leading coefficient \(R_1/R_0\) fitting all four would give \((\alpha+\eta X)G=R\) as a polynomial. Its cubic coefficient would imply \(\eta R_1=5R_0/6\), contrary to (P1). The ordinary-line construction works because the two distinct old defects at the repeated clock allow its total and first moment to be prescribed separately. Equal defects require the [separate construction below](#the-equal-defect-repeat-with-inexact-quadrature).

For \(R_0=0\) we again have \(\eta R_1\ne0\). An unequal-defect repeat must be at the origin, and the previous precision-five duplicate-origin moment construction applies. Otherwise each of the five clock groups has one defect value, counting an equal-defect repeat as one group. All four nonzero groups have nonzero weights by the rational four-node quadrature obstruction, and their \(g\) values are orthogonal to the three-dimensional quadratic space on those nodes. The vector is isotropic, so these values themselves fit a quadratic \(P_2\). As \((\alpha+\eta X)P_2=R\), a nonzero \(\alpha\) would give \(P_2(0)=0\) and a global quadratic \(g\), impossible. Thus \(\alpha=0\), \(P_2=R/(\eta X)\) and \(P_2(0)\ne0\).

In this last case recycle any nonzero clock \(a\). The global five-node interpolant is \(P_2+\mu N_4\), where \(N_4\) is monic on the nonzero clocks and \(\mu\ne0\) makes the value at the origin zero. The interpolant \(G\) on the other four clocks has cubic coefficient \(\gamma=-\mu a\ne0\) and \(G(a)\ne g_a\). Add fresh clocks \(x,y\), use total-weight corrections \(\tau/N_7'\) with \(\tau=-R_1/\gamma\) and \(N_7\) the seven-node polynomial. Set first moment numerator \( (X-x)(X-y)(\lambda+R_1X)+\tau G(X)\), of degree at most two. The untouched and fresh defects agree with \(G\); at \(a\) the first-moment mismatch is nonzero. If \(\Sigma\) is the sum of the five old clocks, balance the squared moments by choosing
\[
 x+y=a-\Sigma-\frac{2\gamma[X^2]G+R_2/\tau}{\gamma^2}.
\]
The square adjustment at \(a\) is \(-\tau\gamma^2\ne0\). Dividing it by the first-moment mismatch to obtain the recycled defect makes a genuine quadratic in the free \(x\); avoid its finite collision set and the old-clock coincidences. Both fresh weights and the recycled weight are then nonzero.

**Four distinct clocks.** There must be unequal defects among old origin stages: otherwise actual \(E_3\) in this independent-\(C\mathbf g\) branch would have rank at most four. Thus \(\alpha=0\), and the three nonzero clock groups each have the single defect \(P_2=R/(\eta X)\), even if there are multiple stages there. By (M4), the old first moments on the four clocks are \(R_1/N_4'\); \(R_1\ne0\), because otherwise all nonzero clocks would have zero weight and fail quadrature. Let \(p_0=P_2(0)\). For old total origin weight \(w_0\), the paid \(g\) and \(g^2\) moments make its first and second defect moments \(p_0(w_0-1/9)\) and \(p_0^2(w_0-1/9)\), since \(\int P_2=p_0/9\) and \(\int P_2^2=p_0^2/9\). The first is nonzero. If there are exactly two distinct origin defects, they must therefore be \(0,p_0\), even if three physical stages use those two values. If there are three distinct origin defects, their three old weights can instead realize arbitrary total, first and squared moments there by a Vandermonde solve. Both cases below use only the prescribed total and first moments initially.

The centered square residual is
\[
 E=R_2-\frac{R_1^2}{R_0}
 =-\frac1{864\eta^2}-\frac1{518400\eta^2 R_0}\ne0:
\]
the formula uses \(\int X P_2^2=1/(864\eta^2)\), and zero on the right would force \(R_0=-1/600\) and \(R_1=0\) in (P1). Recycle one nonzero clock \(a\), and choose \(G\) with leading coefficient \(R_1/R_0\) that fits \(P_2\) at the other two nonzero clocks. Its leading coefficient differs from that of \(P_2\) by \(1/(720\eta R_0)\), so \(G(a)\ne g_a\). Use the [four-clock moment formulas (4A)](#four-distinct-clocks-two-fresh-clocks-suffice) with two fresh clocks \(x,y\). These formulas concern the aggregate moments only; (A2)–(A3) will give the actual rows.

With two origin defect values, choose the omitted nonzero clock so \(G(0)\) differs from both \(0,p_0\). This is possible: the three choices give distinct values \(G(0)=p_0+(R_1/R_0-5/(6\eta))uv\), where \(u,v\) are the other two nonzero clocks, and none equals \(p_0\). The origin then has a nonzero duplicate-square correction. Fix \(xy\ne0\) so \(E-a B_0=0\); the recycled adjustment is \(-B_0\ne0\). Its collision is not an identity because the reciprocal mismatch is proportional to \((a-x)(a-y)\), which has a pole as \(x\) approaches zero with \(xy\) fixed.

With three origin defect values, prescribe the recycled squared adjustment \(-E/a\ne0\) to fix the first square moment. Then set the arbitrary origin squared moment to cancel the zeroth, without affecting the first. Now use generic rational fresh \(x,y\): the reciprocal mismatch is again proportional to \((a-x)(a-y)\), so the recycled collision is not an identity. Thus the construction covers triple origin as well as two duplicate clock groups.

#### The equal-defect repeat with inexact quadrature

Suppose there are five distinct clocks, \(R_0\ne0\), and the two old stages at the repeated clock have equal defects. Combine their weights for the moment calculation. All four nonzero clocks have nonzero weight: with at most three active there, the first three vanishing defect moments would force every \(w_sg_s=0\) by a Vandermonde matrix. Since \(g_s\ne0\) at those clocks, this contradicts the first quadrature moment.

As in the precision-five case, the quadratic evaluation space on the four nonzero clocks is \(\mathbf g^\perp\) under the old weights. The squared-defect condition puts \(\mathbf g\) in that space, so its values fit a quadratic \(P_2\) with \((\alpha+\eta X)P_2=R\). If \(\alpha\ne0\), then \(P_2(0)=0\), giving a global quadratic defect, which is impossible by the first three defect moments and exact quadrature for \(P_2^2\). Thus \(P_2=R/(\eta X)\), and the equal-defect origin group has \(g_0=0\). On the five old clocks the first-moment numerator in (M4) is therefore \(R_1X\). In particular \(R_1\ne0\), since otherwise every nonzero clock would have zero weight.

The centered residual \(E=R_2-R_1^2/R_0\) has the same value as in the four-clock calculation: the only inputs are \(g_s=P_2(s)\) at nonzero clocks and old quadrature through degree four. It is nonzero because equality would force \(R_1=0\). Use (P1) to set
\[
 \kappa\coloneqq R_1/R_0-[X^2]P_2=\frac{1}{720\eta R_0},
 \qquad
 \Pi\coloneqq\prod_{s\ne0}s .
 \tag{P2}
\]
Let \(N_5\) be the old nodal polynomial. In each construction below \(\Delta w_s,\Delta m_s\) are the total-weight and first-moment corrections, with old moments zero at fresh clocks. At a recycled group all old defects are the same, so (M5) applies without splitting it into unequal defects.

**One fresh clock.** If distinct old nonzero clocks \(a,b\) have \(ab=-\Pi/(180R_0)\), recycle them and choose a fresh clock \(t\). For the two remaining nonzero clocks \(u,v\), put
\[
 \begin{gathered}
 G\coloneqq P_2+\kappa(X-u)(X-v),\qquad N_6\coloneqq (X-t)N_5,\\
 (\Delta w_s,\Delta m_s)\coloneqq -\frac{R_0}{N_6'(s)}(1,G(s)).
 \end{gathered}
 \tag{P3}
\]
Since \(uv=-180R_0\), \(G(0)=0\). Thus \(G\) fits all untouched clocks and differs from the old defect at both recycled clocks. The total first-moment numerator \((X-t)R_1X-R_0G\) is affine. By (M4) the quadrature and first moments are exact, and the square baseline has moments \(0,-R_1^2/R_0\). Add corrections \(S_a+S_b=0,\ aS_a+bS_b=-E\), both nonzero. At each recycled clock set the new defect to \(G(s)+S_s/d_s\), with \(d_s=\Delta m_s-g_s\Delta w_s\ne0\). Since \(1/d_s\) is affine with nonzero slope in \(t\), each collision with \(g_s\) excludes at most one fresh clock. The fresh weight is nonzero.

**Two fresh clocks.** Otherwise choose an old nonzero \(a\) with \(a^2\ne-\Pi/(180R_0)\), which excludes at most two choices, and recycle it. Let \(Q_3\) be the monic nodal polynomial of the other three nonzero clocks. Put
\[
 \begin{gathered}
 Q_U\coloneqq XQ_3,\qquad \mu\coloneqq -P_2(0)/Q_3(0),\qquad
 \zeta\coloneqq -\kappa/\mu=-\Pi/(180R_0a),\\
 K\coloneqq(X-\zeta)P_2-\mu\zeta Q_3,\qquad f\coloneqq K/(X-\zeta).
 \end{gathered} \tag{P4}
\]
The choice of \(a\) and absence of a pair product make \(\zeta\) distinct from all old clocks. Then \(f\) fits the four untouched clocks, including zero, and \([X^3]K=R_1/R_0\). For fresh \(x,y\) different from \(\zeta\), use
\[
 \begin{gathered}
 N_7\coloneqq (X-x)(X-y)N_5,\\
 \Delta w_s\coloneqq-\frac{R_0(s-\zeta)}{N_7'(s)},\qquad
 \Delta m_s\coloneqq-\frac{R_0K(s)}{N_7'(s)} .
 \end{gathered}
 \tag{P5}
\]
The weight corrections pay degree five and preserve lower degrees by (M4). The total first-moment numerator \((X-x)(X-y)R_1X-R_0K\) has degree at most two, and the fresh defects are \(f(x),f(y)\). At \(a\) the mismatch is \(d_a=R_0\mu\zeta/[a(a-x)(a-y)]\ne0\).

Using (M4) on the baseline \(-R_0K(s)^2/((s-\zeta)N_7'(s))\), its square moments satisfy
\[
 B_0=\frac{R_0K(\zeta)^2}{N_7(\zeta)},\qquad B_1-\zeta B_0=-R_1^2/R_0 .
\]
The first is the pole contribution; the second is the degree-six coefficient after canceling \(s-\zeta\). To make \(E+(\zeta-a)B_0=0\), choose
\[
 (\zeta-x)(\zeta-y)=-\frac{R_0K(\zeta)^2}{E Q_U(\zeta)}\ne0 .
\]
This defines \(y\) as a nonconstant fractional-linear function of \(x\). Since \(B_0=E/(a-\zeta)\), the new defect \(Y_a=f(a)-B_0/d_a\) cancels both square moments. The reciprocal mismatch is proportional to \((a-x)(a-y)\), which has a pole at \(x=\zeta\) along this relation, so \(Y_a=g_a\) is not an identity. Excluding the finite collision set and old or coincident fresh clocks leaves three nonzero new weights at distinct clocks.

These two constructions supply (M1) in the last rank-five chart. The affine defect relations then give (A2) and the first-stage condition, and (A3) supplies the rows. This finishes the rank-five minimum. The next argument handles full-rank aliased heads with five distinct old clocks and degree-five old quadrature.

### Five distinct old clocks with exact degree-five quadrature

Every rational six-stage order-five head with full actual span through order four, a model alias there, five distinct old clocks, and old quadrature exact through degree five admits a three-row rational continuation. The alias lower bound makes nine total stages minimal. It suffices to consider no-clean heads, since the clean nonzero-clock criterion already gives a continuation. Full old span forces the last old clock to be \(1\) by the paid adjoint and the nonzero last weight. Each of the four nonzero clock groups is active by the rational four-site degree-five obstruction.

**A rational moment obstruction.** There cannot be a degree-five rule on five distinct rational clocks \(0,1,a,b,c\) with weight \(1/9\) at zero. Indeed the functional \(\int_0^1-\tfrac19\operatorname{ev}_0\) must annihilate \((X-1)(X-a)(X-b)(X-c)\) and its clock mark. If \(S=a+b+c,\ T=ab+ac+bc,\ P=abc\), these equations are
\[
 \tfrac7{18}P+\tfrac1{12}S-\tfrac16T-\tfrac1{20}=0,\qquad
 \tfrac16P+\tfrac1{20}S-\tfrac1{12}T-\tfrac1{30}=0,
\]
so \(T=6S/5-1,\ P=3(S-1)/10\). If exactly one of \(a,b,c\) has negative \(2\)-adic valuation \(v\), then \(P\) has valuation at least \(v\), while \(3(S-1)/10\) has valuation \(v-1\). With two negative valuations the product of those two is the unique lowest term of \(T\), strictly below the possible valuation of \(6S/5-1\). With three negative valuations, \(v_2(P)\le v_2(\text{lowest-valued variable})-2\), whereas \(v_2(3(S-1)/10)\) is at least that lowest valuation minus one. Thus all are \(2\)-integral. Modulo \(2\), the two equations force all three odd. But then \(T=3\bmod 4\), against \(6S/5-1=1\bmod 4\).

Consequently the repeated clock cannot have equal defects. Otherwise the four active nonzero groups give a nonsingular diagonal pairing. Their nonzero defect vector is orthogonal to the three-dimensional quadratic evaluation space and is isotropic. It therefore lies in that quadratic space. Its quadratic \(G\) satisfies \(\int XG=\int X^2G=0\), so \(G\) is a nonzero multiple of \(10X^2-12X+3\). The zeroth defect moment gives origin weight \(\int G/G(0)=1/9\), impossible. The same argument shows that if the two origin groups have different defects, the weight on the dirty origin stage is nonzero: otherwise the nonzero groups would again have isotropic quadratic defects and total origin weight \(1/9\).

**Repeated nonzero clock.** Let \(a\) be the repeated clock, with defects \(g_-,g_+\), total old weight \(W_a\), and old weighted first defect \(m_a\). On the five old nodes, the old weighted first moments multiplied by the nodal derivatives form an affine numerator. It vanishes at the singleton origin and is nonzero at the active dirty singleton clocks, so \(m_a\ne0\). Recycle the other three nonzero clocks, and choose an affine \(L\) with \(L(a)=W_a g_-g_+/m_a\). Then (AF1) gives total \(W_a\) at the untouched pair. If this value of \(L(a)\) equals one of the defects, the corresponding old weight is zero and the free pole weight supplies the same total. At each recycled singleton, varying the slope of \(L\) avoids the pole and gives a nonzero new weight \(b_s g_s/(g_s-L(s))\). At the origin keep the old weight. The old total quadrature is unchanged, so the affine criterion applies.

**Repeated origin.** Keep the old pure origin stage as a free weight, set the old dirty origin weight to zero, and use \(L(X)=\ell X\). Recycle a nonzero clock \(a\) and add two fresh clocks \(x,y\). Write \(U\) for the other three nonzero clocks, \(Q_U(X)=\prod_{s\in U}(X-s)\), and \(S_U,E_U,P_U\) for their elementary symmetric sums. On the five old nodes \(N\), the old aggregate first defect numerator is \(M(X)=\lambda+R_1X\), so \(m_s=M(s)/N'(s)\). The active dirty nonzero stages give \(M(s)\ne0\) there. Also \(\lambda\ne0\), by the nonzero old dirty origin weight just proved.

Let \(G=AX^2+BX+D\) interpolate the three untouched nonzero defects, and put \(Q=(X-x)(X-y)=X^2-SX+P\). On the seven nodes \(NQ\), correct the total quadrature weights by \(\tau/(NQ)'(s)\), where \(\tau\ne0\). The untouched nonzero conditions (AF1) are precisely
\[
 QM-\omega X+\tau G=R_1Q_U,\qquad \omega=\tau\ell .                      \tag{PF1}
\]
At the origin the free pure weight supplies the corrected total. At the recycled nonzero \(a\), the pole is \(\tau g_a-\omega a=0\); away from it the new weight is nonzero exactly when \(R_1Q_U(a)+\tau(g_a-G(a))\ne0\). This follows by multiplying the difference between the corrected total and the (AF1) old weight by \((NQ)'(a)(g_a-\ell a)\).

If \(R_1=0\), choose \(U\) with \(A,D\ne0\). The four nonzero defects cannot lie on a global quadratic, since \(\int XG=\int X^2G=0\) there would make \(G\) a nonzero multiple of \(10X^2-12X+3\), forcing \(R_1\ne0\). Thus at most one triple is collinear. If every quadratic fit vanished at \(0\), any two of those fits would agree at zero and their two common nonzero nodes, making the fit global. For a chosen \(U\) as desired, (PF1) gives \(\tau=-\lambda/A,\ xy=D/A\ne0,\ \omega=\tau B-\lambda(x+y)\). The mismatch at \(a\) is nonzero, and the pole excludes only finitely many rational choices \(y=(D/A)/x\), as do old-clock coincidences and \(x=y\).

If \(R_1\ne0\), put \(\theta=-\lambda/R_1\). Equation (PF1) gives
\[
 S=S_U+\lambda/R_1+(A/R_1)\tau,\qquad P=-R_1P_U/\lambda-(D/\lambda)\tau .
\]
Write \(Q_0,\omega_0\) for the values at \(\tau=0\). Evaluation at \(\theta\), which is nonzero and not old, shows \(\omega_0\ne0\). Thus \(Q_0\) has no old root in \(U\) or at \(0\). Choose \(a\) with \((A,D)\ne(0,0)\) and \(Q_0(a)\ne0\). To see that this is possible, interpolate all four nonzero defects by a polynomial of degree at most three. The quadratic coefficient of the three-point fit changes affinely with the omitted \(a\), with slope the negative cubic coefficient. At most one \(a\) has \(A=D=0\), since a global fit \(g_s=\ell s\) contradicts the first marked defect moment. If \(S_*,P_*\) are the sum and product of all four nonzero clocks, then \(a\theta Q_0(a)=2\theta a^3-\theta(S_*-\theta)a^2+P_*\). If it vanishes at three of the four old nonzero clocks and the fourth \(d\) has \(A=D=0\), Vieta gives \(d=-2\theta\) and the other three have sum \(-3\theta\) and pair sum zero. At those three \(g_s=\ell s\) for nonzero \(\ell\). Comparing the degree-one and degree-two marked first defects gives \(d=3/4\): their correction at \(d\) cancels respectively \(\ell/3\) and \(\ell/4\). Then \(\theta=-3/8\). Among the other three clocks is \(1\), and the remaining pair has sum \(1/8\) and product \(-1/8\), impossible over \(\mathbb Q\) by the discriminant \(33/64\).

For this choice of \(a\), prescribe rational \(x\) and solve \(Q(x)=0\) for \(\tau\); the quadratic numerator and a nonzero affine denominator make \(\tau\) nonconstant. Then \(y=S-x\) is rational. No old clock is a fixed root since \(Q_0\) has none. The discriminant of \(Q\) is not identically zero, since the slopes of \(S,P\) are not both zero. Also the recycled pole and mismatch are not identities, having nonzero constants \(-\omega_0a\) and \(R_1Q_U(a)\). Thus a rational choice outside finitely many exclusions supplies three distinct new clocks and nonzero new weights. The affine criterion constructs the rows in both \(R_1\) branches.

This argument uses old quadrature exact through degree five. The next section treats inexact cases.

### Four and inexact five clocks at a full-rank aliased head

For rational six-stage order-five heads with an alias and full \(E_3\), the minimum is nine in the [clean nonzero-clock case](#a-rational-nine-stage-consequence-for-every-aliased-head-with-a-clean-nonzero-clock). Without a clean nonzero clock, the result holds at **four** distinct old clocks and at **five** if the old rule [integrates degree five](#five-distinct-old-clocks-with-exact-degree-five-quadrature), the repeated clock is nonzero, or its two defects agree. At an [unequal repeated origin](#unequal-defects-at-the-repeated-origin), the cubic and dormant cases use the earlier constructions; the [two-value cubic split](#a-split-from-two-polynomial-values-in-the-quadratic-case) handles the active quadratic case. Thus all five-clock cases in this class have a rational nine-stage continuation. At **six** old clocks, if the old rule integrates degree five, the [conic iteration and the lower-degree cases](SPLITTING-SURFACE.md#rational-continuations-whenever-the-old-quadrature-integrates-degree-five) give a rational exact-order-six continuation in nine stages. Without degree-five precision, the [shared affine construction](SPLITTING-SURFACE.md#rational-continuations-without-degree-five-quadrature) gives the same minimum, possibly reusing old clocks. The [ordered splitting surface](SPLITTING-SURFACE.md) also rules out a dominant rational parametrization of one regular precision-five chart, not individual rational continuations. Fewer than four rational old clocks are impossible by the degree-four obstruction above. In the covered cases the [prefix-null test](#a-prefix-null-test-that-forces-a-longer-sequential-suffix) already gives the lower bound of nine.

#### Common weight correction

For an inexact old rule, write
\[
 R_0\coloneqq \mathbf b_H^{\mathsf T}\mathbf c^{\odot5}-1/6,\qquad
 R_1\coloneqq \mathbf b_H^{\mathsf T}C^3\mathbf g,\qquad
 m_s\coloneqq\sum_{i:c_i=s}(b_H)_i g_i .
 \tag{IC0}
\]
Let \(N\) be the old nodal polynomial, and \(Q\) the monic polynomial of the fresh clocks. On the \(n\) distinct nodes of \(NQ\), correct each old total by \(\Phi(s)/(NQ)'(s)\), taking the old total at a fresh site to be zero. By (M4), the correction pays quadrature through degree five if \(\Phi\) has degree \(n-6\) and leading coefficient \(-R_0\). For \(L(X)=\ell X\), the old pure origin can supply any corrected origin total, with zero weight on dirty origin stages. At an untouched singleton the constraint (AF1) becomes
\[
 \Phi(s)(g_s-L(s))+m_s N'(s)Q(s)=0.                         \tag{IC1}
\]
At a recycled clock the new weight is the correction plus the sum of \((b_H)_i g_i/(g_i-L(s))\) over its old stages. Thus, if the two old defects are nonzero and unequal and both old weights are active, their contribution has two distinct simple poles in \(\ell\). In the constructions below the correction has at most one, so the new weight cannot vanish identically.

#### Four old clocks

Here \(R_0\ne0\) by the four-clock degree-five obstruction. By (M4) the three zero defect moments give \(m_sN'(s)=R_1\). If \(R_1=0\), active nonzero clocks could only be repeated, leaving at most three sites with the origin, impossible. In particular the origin repeats, and the multiplicities are either a triple origin or a double origin and a repeated nonzero clock.

Recycle one nonzero clock, adding two fresh clocks \(x,y\). Set \(r=R_1/R_0\) and \(\Phi=-R_0\), and take \(L(X)=\ell X\). The two untouched nonzero singletons require \(g_s=L(s)+rQ(s)\). Fit them by \(G(X)=rX^2+u_1X+u_0\). If \(u_0\ne0\), choose \(xy=u_0/r\) and \(\ell=u_1+r(x+y)\); then \(G=L+rQ\). The fresh pair varies rationally, and the slope \(\ell\) is nonconstant.

For a triple origin, the three points \((s,g_s-rs^2)\) at the nonzero clocks cannot be collinear. A global fit \(G\) would give \(\int XG=\int X^2G=0\) by the old marked moments and \(\int X^3G=R_1-rR_0=0\) by the quadrature residual. Those three moments annihilate no nonzero quadratic. At most one pair of adjusted points is collinear with the origin, so choose a pair with \(u_0\ne0\); the recycled singleton then differs from \(G\), making its new weight nonzero away from its pole.

For a double origin recycle the repeated nonzero clock \(a\). If \(u_0=0\), the fit \(G=X(rX+u_1)\) agrees with all active defects except possibly in the group at \(a\). In the three marked moments \(j=1,2,3\), the discrepancy between the old sum and \(\int X^jG\) after accounting for \(rR_0\) at \(j=3\) is \(a^j\) times one group discrepancy. Eliminating it gives \(\int X(X-a)G=\int X^2(X-a)G=0\). Their determinant on \(r,u_1\) is \(-(15a^2-20a+6)/3600\), nonzero over \(\mathbb Q\), so \(u_0\ne0\). If the recycled group has two distinct active defects, the pole argument applies. Otherwise an identically zero new weight would force its one effective defect to equal \(L(a)+rQ(a)=G(a)\) by (IC1) applied to that effective singleton. The resulting global fit contradicts the same three marked integral moments. Thus generic rational fresh pairs give all three new weights nonzero, and the affine criterion supplies the rows.

#### Five old clocks with an unequal nonzero repeat

Assume \(R_0\ne0\), let \(a\ne0\) be the repeated clock, and let \(U\) be the other three nonzero clocks. Here \(m_sN'(s)=R_1s\) by (M4), since the origin is a singleton with zero defect. Take \(L(X)=\ell X\) again. If \(R_1=0\), only the origin and the repeated clock could be active. Thus \(R_1\ne0\), every nonzero group has nonzero first defect moment, and every nonzero singleton is active.

Let \(G(X)=u_2X^2+u_1X+u_0\) fit the defects on \(U\), with nodal polynomial \(Q_U\). We have \(u_0\ne0\): a polynomial \(X(u_2X+u_1)\) fitting the active defects outside just one nonzero clock \(a\) would give \(\int(X-a)G=\int X(X-a)G=0\) by eliminating that group's discrepancy from the first three defect moments. The determinant is \(-(10a^2-12a+3)/720\), nonzero over \(\mathbb Q\). This same obstruction applies with any nonzero clock in place of \(a\).

Set \(r=R_1/R_0\), \(K=R_1-R_0u_2\), and \(\zeta=(u_2-r)\prod_{s\in U}s/u_0\). If \(\zeta\notin U\), recycle \(a\), add two fresh clocks, and set \(\Phi(X)=R_0(\zeta-X)\). To satisfy (IC1) on \(U\), impose
\[
 \Phi(G-L)+R_1XQ=KQ_U .                                      \tag{IC2}
\]
When \(\zeta\ne0\), choose the monic quadratic \(Q\) with \(Q(\zeta)=KQ_U(\zeta)/(R_1\zeta)\ne0\); division of (IC2) by \(\Phi\) then gives an affine \(L\) vanishing at zero, by the leading and constant coefficients. When \(\zeta=0\), \(K=0\), so choose \(Q=(G-L)/r\), with \(Q(0)=u_0/r\ne0\). In both cases fixing \((\zeta-x)(\zeta-y)\ne0\) gives infinitely many split fresh pairs; the coefficient of \(X^2\) in (IC2) makes \(\ell\) nonconstant. The fresh weights are nonzero. If only one old weight is active at \(a\), the nonsingular diagonal pairing on the four active nonzero clocks makes the old defect vector a quadratic evaluation: its perpendicular space is the quadratic evaluation space, and the defect vector is isotropic. Hence its value at \(a\) is \(G(a)\). An identically zero recycled weight would now require \(KQ_U(a)=0\) by (IC2). But \(\int XG=\int X^2G=0\) and \(K=\int X^3 G\ne0\) by the old quadrature and first defect moments. This, or the two-pole argument when both old weights are active, rules out identically zero recycled weight.

If \(\zeta=k\in U\), recycle \(a,k\) and add one fresh clock \(t\). The other two clocks of \(U\) have equal values \(\rho=g_s/s-rs\), since \(u_2-r=u_0/(s_1s_2)\) for those two sites; the value at \(k\) differs because \(u_0\ne0\). Use \(\Phi=-R_0\), \(Q=X-t\) and \(\ell=\rho+rt\). This gives (IC1) at the untouched clocks and a nonzero mismatch at \(k\). If only one old weight is active at \(a\), an identically zero recycled weight there would make its active defect equal \(a(ra+\rho)\). All active defects would then agree with \(X(rX+\rho)\) except at \(k\), contradicting the two-moment determinant at \(k\). The two-pole argument covers the other case. Thus in either construction there are rational choices avoiding all poles, zero new weights, and clock collisions. The affine criterion again gives the physical stages.

#### Equal defects at the five-clock repeat

Group the equal old defects and suppose \(R_0\ne0\); the precision-five case is already covered. The four nonzero groups are active, since with at most three the three vanishing defect moments force all their weighted defects to vanish. As above the old defect vector fits a quadratic \(P_2\) on these four groups. Its marked moments give \(\int XP_2=\int X^2P_2=0\), so \(P_2\) is a nonzero multiple of \(10X^2-12X+3\). In particular \(C\mathbf g\) is a nonzero multiple of \(R(\mathbf c)\), and the grouped origin defect is zero. This is exactly the hypothesis used by the [equal-defect moment construction (P2)–(P5)](#the-equal-defect-repeat-with-inexact-quadrature). Its quotient and square corrections use only the grouped data, not the head rank. Apply it to obtain (M1) with three distinct, nonzero-weight added sites.

To lift those data to the physical head, interpolate the three new defects first by a polynomial \(L\) of degree at most two. On the old groups put \(d_s=\beta_s(g_s-L(s))\), with \(\beta_s\) the prescribed combined old weight. The first defect and quadrature moments give \(\sum_s d_s s^j=-\int X^j L\) for \(j\le3\); the square moments give \(\sum_s d_s g_s=\sum_s d_s s g_s=0\). Since \(C\mathbf g\) is proportional to \(R(\mathbf c)\), this forces \(\int LR=0\) and hence \(L\) affine. On five groups the four pure powers through degree three together with \(\mathbf g\) form a basis: a cubic agreeing with \(P_2\) on the four nonzero nodes would be \(P_2\), which misses zero at the origin. Thus the old degree-four rule and paid defect moments give \(d_s=-(b_H)_sL(s)\) on each group.

At a repeated nonzero clock this grouped equation excludes the pole, since the group is active and dirty. Split its weight by (AF1) on the two physical rows. At a repeated origin keep the old split when \(L(0)\ne0\), and split freely otherwise. The affine criterion now gives the higher defect reads and the physical rows; no rank-five relation for \(\mathbf h,\mathbf k\) is needed.

#### Unequal defects at the repeated origin

Assume \(R_0\ne0\). The old origin has defects \(0,u\), with \(u\ne0\); the other four clocks are nonzero singletons. Let \(N=XN_4\), with \(N_4\) the nodal polynomial of those four clocks, and let \(G_4\) be their defect interpolant of degree at most three. Write \(\gamma=[X^3]G_4\). By (M4), \(m_sN'(s)=M(s)\) for \(M(X)=\lambda+R_1X\). The old squared-defect identity gives
\[
 \lambda(G_4(0)-u)=R_1\gamma N_4(0).                            \tag{OC1}
\]
Indeed, at \(s\ne0\) the squared defect contributes \(M(s)G_4(s)/(sN_4'(s))\). Sum its two parts using \(\sum G_4(s)/N_4'(s)=\gamma\) and \(\sum G_4(s)/(sN_4'(s))=-G_4(0)/N_4(0)\); the dirty origin contributes \(\lambda u/N_4(0)\).

If \(\lambda=0\), then \(R_1\ne0\) (otherwise no nonzero stage is active), so \(\gamma=0\). The dirty origin is dormant. The first two marked moments give \(\int XG_4=\int X^2G_4=0\), so \(G_4\) is a nonzero multiple of \(10X^2-12X+3\). Apply the [preceding grouped lift](#equal-defects-at-the-five-clock-repeat) on the effective groups with the pure origin only. Keep the dirty origin's output weight zero, which satisfies (AF1) regardless of \(L(0)\).

Now suppose \(\gamma\ne0\), so (OC1) forces \(\lambda\ne0\). Put \(r=R_1/R_0\), \(\zeta=\sum_{s\ne0}s+([X^2]G_4-r)/\gamma\), and \(\Phi_1(X)=R_0(\zeta-X)\). Two fresh clocks and a recycled origin are governed by
\[
 \Phi_1(G_4-L)+MQ=-R_0\gamma N_4,                              \tag{OC2}
\]
with \(Q\) the fresh monic quadratic. Its quartic and cubic coefficients already agree by the choice of \(\zeta\). The solution for \(L\) is affine if the remaining numerator vanishes at \(\zeta\), namely \(M(\zeta)Q(\zeta)=-R_0\gamma N_4(\zeta)\). This identity imposes (IC1) at all old nonzero clocks.

* If \(M(\zeta)\ne0\) and \(N_4(\zeta)\ne0\), fix the resulting nonzero \(Q(\zeta)\) and choose rational fresh pairs of that product about \(\zeta\). Varying their sum changes \(L(0)\) with slope \(\lambda/R_0\), so avoid the poles \(0,u\). The new origin weight has numerator
  \[
    R_0\zeta(G_4(0)-u)+R_0\gamma N_4(0)
      =R_0\gamma N_4(0)M(\zeta)/\lambda\ne0
  \]
  over \(N_4(0)Q(0)(L(0)-u)\), by (OC1) and the constant term of (OC2). At any dormant nonzero clock, (AF1) lets the compatible pole weight supply the corrected total.
* If \(M(\zeta)=N_4(\zeta)=0\), the divisibility condition is automatic. Take \(Q(0)=u/r\ne0\), which makes \(L(0)=0\) by (OC1)–(OC2). Split the corrected origin total between the old pure and new origin with nonzero new weight; set the old dirty weight to zero. The dormant site \(\zeta\) needs no weight correction. Generic rational fresh pairs of the fixed product give nonzero fresh weights.
* If \(k=\zeta\) is old nonzero and \(M(k)\ne0\), recycle \(k\) and the origin and add one fresh \(t\). The quadratic interpolant \(G\) off \(k\) among the nonzero sites has leading coefficient \(r\), since \(G_4-G=\gamma N_4/(X-k)\). Use \(\Phi=-R_0,\ Q=X-t\) and \(L=G-MQ/R_0\). The recycled \(k\) has \(G_4(k)\ne G(k)\), so its new weight is nonzero away from its pole. At the origin the numerator over \(N_4(0)Q(0)(L(0)-u)\) is \(-R_0(G(0)-u)\), nonzero because \(G(0)-u=\gamma N_4(0)M(k)/(\lambda k)\). Vary \(t\) to avoid the poles and collisions.
* If \(M(\zeta)=0\) but \(\zeta=\theta\) is not old, take three fresh clocks. Now \(M=R_1(X-\theta)\). The polynomial \(F=(X-\theta)G_4-\gamma N_4\) is cubic with leading coefficient \(r\), \(F(\theta)=-\gamma N_4(\theta)\ne0\), and \(F(0)=-\theta u\) by (OC1). Choose split monic cubic \(Q\) with \(Q(\theta)=F(\theta)/r\ne0\), by fixing the product of the three offsets from \(\theta\). Set \(L=(F-rQ)/(X-\theta)\) and \(\Phi=-R_0(X-\theta)^2\). This pays (IC1) at each old nonzero clock, since \(g_s=F(s)/(s-\theta)\). At the origin \(rQ(0)=\theta(L(0)-u)\ne0\), and the correction \(\Phi(0)/(NQ)'(0)=\lambda/(N_4(0)(L(0)-u))\) is exactly the dirty origin's change in (AF1). Leave the pure old origin weight unchanged. All three fresh weights are nonzero.

The affine criterion gives three physical rows in each of the cubic cases.

#### A split from two polynomial values in the quadratic case

It remains to treat an active dirty origin with a quadratic \(G_4\)
and \(R_0\ne0\). Equation (OC1) gives \(G_4(0)=u\) since
\(\lambda\ne0\) and \(\gamma=0\). The marked moments give
\(\int_0^1 XG_4\,dX=\int_0^1 X^2G_4\,dX=0\). With
\(g_2=[X^2]G_4\), put
\begin{equation}
 G_4(X)=g_2\left(X^2-\frac{6X}{5}+\frac3{10}\right),\qquad
 K\coloneqq R_1-R_0g_2=\int_0^1 X^3G_4\,dX=\frac{g_2}{600}\ne0.
 \tag{OC3}
\end{equation}
The integral identity for \(K\) subtracts the sole unpaid degree-five
monomial from the old marked moment \(R_1\).

Take a monic cubic \(Q\) on three fresh clocks, an affine \(L\) with \(L(0)=0\), and a quadratic numerator \(\Phi\) for the quadrature correction on \(NQ\). The correction at each site is \(\Phi(s)/(NQ)'(s)\). Its leading coefficient must be \(-R_0\): barycentric summation annihilates the first five monomial tests and corrects the degree-five moment by \(-R_0\). Give the entire corrected origin total to the old pure origin and set the dirty weight to zero. This satisfies the affine weight relation (AF1) at both origins, with no assumption that the pure weight stays unchanged. At a nonzero old singleton, (AF1) is precisely \(\Phi(s)(G_4(s)-L(s))+M(s)Q(s)=0\). The leading coefficient of that polynomial is \(K\), so the four singleton equations are equivalent to
\[
                        \Phi(G_4-L)+MQ=K N_4.                           \tag{OC4}
\]
Thus it is enough to split \(Q\) rationally with three distinct fresh roots and nonzero new weights.

**Prescribe two values of \(Q\).** Choose a free rational \(a\ne0\), put \(b=3/(10a)\), and set \(L=g_2(a+b-6/5)X\). Then \(G_4-L=g_2(X-a)(X-b)\). Avoid \(a=b\), old sites, and zeros of \(M\) at \(a,b\). Write
\[
 U=K N_4(a)/M(a),\quad V=K N_4(b)/M(b),\quad
 r=U/V,\quad s=(b-a)^3/V .
\]
The three rational numbers
\[
          \frac{r(s+1)}{r-s},\qquad
          \frac{r-s}{r+1},\qquad
          \frac{r+1}{s+1}
\]
have product \(r\); their complements have product \(s\). For each of them, denoted \(w\), use the prospective new clock \(x=(a-bw)/(1-w)\). The corresponding monic cubic satisfies \(Q(b)=(b-a)^3/s=V\) and \(Q(a)=rV=U\).

**Avoid the exceptional parameters.** Put \(\delta=a-b\). The three clock functions, in the order just given, are
\[
 b+\frac{V(U+\delta^3)}{\delta^2(U+V)},\qquad
 b+\frac{\delta(U+V)}{V-\delta^3},\qquad
 b-\frac{\delta(V-\delta^3)}{U+\delta^3}.
\]
As \(a\) tends to infinity, \(V\to K N_4(0)/\lambda\ne0\), and the first function is \(3/(10a)+O(a^{-2})\). If \(R_1\ne0\) and \(\kappa=K/R_1\ne-1\), the other two have leading terms \(-\kappa a\) and \(a/(\kappa+1)\), distinct over \(\mathbb Q\) since \(\kappa^2+\kappa+1\ne0\). If \(\kappa=-1\), \(U+\delta^3\) has degree at most two at infinity and is not identically zero: an identity would be \(a^3N_4(a)=(a-\theta)(a^2-3/10)^3\) with \(\theta=-\lambda/R_1\ne0\), impossible at \(a=0\). Then the last function has pole order at least two, while the second has pole order one. If \(R_1=0\), the second has pole order two and the last tends to \(\lambda/K\ne0\). The last is not constant: its values at \(a=\pm\sqrt{3/10}\) are those two distinct numbers, since \(\delta=0\) and \(U\ne0\) there. This evaluation is only a check of a rational-function identity, not a choice of irrational coefficients.

Consequently \(r-s,r+1,s+1\) are not identically zero, none of the three clock functions is identically a fixed old clock or zero, and they are pairwise unequal as rational functions. Exclude their finitely many rational poles and collisions. With \(Q\) on the resulting fresh roots, \(K N_4-MQ\) vanishes at \(a,b\), so \(\Phi=(K N_4-MQ)/(G_4-L)\) is polynomial of degree two and leading coefficient \((K-R_1)/g_2=-R_0\). The new clocks avoid \(a,b\) because the two prescribed values are nonzero. At each new clock \(x\),
\[
                            \Phi(x)=K N_4(x)/(G_4-L)(x)\ne0.
\]
The old singletons likewise avoid the two zeros of \(G_4-L\), so there is no incompatible old pole. This supplies (OC4), all old weight relations, and nonzero fresh weights. The affine criterion now constructs the three physical rows.

**Exact order.** If \(S_o,S_n\) are the old and new clock sums and \(R_6=b_H^{\mathsf T}\mathbf c^{\odot6}-1/7\), the new degree-six quadrature residual is
\[
            R_6-\frac{R_1}{g_2}S_o-\frac{\lambda}{g_2}
                   +\frac{K}{g_2} S_n-R_0(a+b).
\]
Indeed the correction at degree six is \([X]\Phi-R_0(S_o+S_n)\), and comparison of \(X^3\) in (OC4) gives \([X]\Phi\). This residual is not identically zero. For \(R_1=0\) or \(\kappa=-1\), the new clock sum has pole order at least two at infinity. Otherwise the residual's coefficient of \(a\) is
\[
                     -\frac{K}{g_2}\,\frac{\kappa^3-\kappa+1}{\kappa(\kappa+1)}\ne0,
\]
since the monic cubic in the numerator has no rational root. Excluding its finitely many additional zeros makes the seventh-order bush fail. Thus the continuation has exact order six over \(\mathbb Q\). The alias obstruction excludes two added rows, so nine is minimal for this fixed head. This closes the stated five-clock branch; the six-distinct-clock proof is in [the continuation note](SPLITTING-SURFACE.md). The [exact control](verify-two-point-origin-continuation.py) fixes an actual head with \(R_1=0\), reuses the existing physical row reconstruction, and checks all 17 old and 37 extended rooted equations. Its seventh-order bush fails.
