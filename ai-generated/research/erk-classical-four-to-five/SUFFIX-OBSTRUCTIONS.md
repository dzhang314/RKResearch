# Parallel tails cannot promote a minimal fifth- or sixth-order ERK prefix

Fix the stage matrix of a six-stage order-five or seven-stage order-six explicit method. **No purely parallel terminal extension can raise the order by one**, even if every output weight is changed and the new stages have arbitrary clocks. Two classes of six-stage prefixes have a stronger obstruction: even a sequential suffix needs at least three new stages to attain order six. These are fixed-prefix results, not unconditional stage lower bounds.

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

The defect flag contributes at least \(j-1\) dimensions. Here is the strictness argument without assuming separation of the polynomial coordinates. The quadratic defect \(A\mathbf c-\mathbf c^{\odot2}/2\) is in \(F_2\), with \(A=H\). If \(F_2=0\), or if \(F_i=F_{i+1}\) for \(2\le i<j\), the zero subspace or the plateau is invariant under both \(A\) and \(C\) and contains this defect. Let \(C^\dagger\) invert the nonzero clock entries and send zeros to zero; it is a polynomial in \(C\). Modulo that invariant subspace,
\(\mathbf c=2C^\dagger A\mathbf c\) follows from the quadratic defect. The operator \(C^\dagger A\) is strict and nilpotent, forcing \(\mathbf c\) into the subspace. That contradicts \(\mathbf b^{\mathsf T}\mathbf c=1/2\), since the ordinary order conditions imply that \(\mathbf b^{\mathsf T}\) vanishes on each defect space used. Thus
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
* For **every** [six-stage completion of the classical RK4 prefix](README.md), its relation \(\mathbf e-\mathbf d/2+P(\mathbf c)/2=0\), with \(P(X)=X(X-\tfrac12)(X-1)\), has model \(R(X)\). Over a field \(E_3\) has rank exactly five: the published relations express it using the four pure powers through degree three and the single defect supported on the two unequal traces at clock \(1/2\). Thus the head-span test alone does not force a row, whereas (1) still proves the same sequential lower bound. No minimizer preserving either exact six-stage prefix at order six is claimed.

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

If the prefix has six stages, the construction uses at most **twelve physical stages** over any such field, and at most **eleven** if the field contains \(\sqrt5\). These counts preserve the entire prefix but do not preserve its old output weights. They neither decide extension by exactly two new rows nor improve the unrestricted seven-stage minimum.

Necessity is the [prefix-null test above](#a-prefix-null-test-that-forces-a-longer-sequential-suffix): a nonzero model at tree order at most four is a nonzero multiple of \(R\), and its two successive extensions have nonzero sixth-order target \(\ell_2(R)=1/1440\). A square-zero suffix cannot produce that target.

For sufficiency, the absence of a model alias says precisely that the polynomial model is a well-defined linear image of actual head profiles through order four. For any chosen clock \(x\), compose this decoder with \(P\mapsto\int_0^x P\) to give a new strict incoming row on the head. This stage then gives the exact point value at \(x\) for every tree profile through order five: each child has order at most four and the actual root just multiplies its primitives.

The first layer must supply enough exact point values to determine the polynomial model **through order five**. Let \(Z\) be the polynomial models of actual zero combinations on the original head through that order. Its polynomials have degree at most four and satisfy \(P(0)=\int_0^1P=0\) by the explicit first stage and the order-five output. Hence \(\dim Z\le3\). Choose new point evaluations injective on \(Z\); the extended prefix then has the required order-five decoder. Such points can be chosen successively: a nonzero polynomial of degree at most four cannot vanish on this whole field, which has at least seven elements. In characteristic zero the same argument works using only rational choices.

Include the clock \(1\) in this first layer, giving it the old output row as its incoming row. At this stage, every weight vector through order six takes its exact point value, since the old output is already exact through order five. If evaluation at \(1\) is nonzero on \(Z\), use it as the first separating point. Otherwise \(\dim Z\le2\), since the endpoint condition is independent of the two previous conditions (use \(X(1-X)\)). Allowing this endpoint as an extra point still uses at most three new rows in the first layer.

Now apply the order-five decoder and a primitive to create second-layer stages with exact point values through order six. The original stage at zero and the newly appended stage at one already have the required point values. Use a scalar quadrature of precision five using both, giving zero final output to every row outside the rule. Boole's rule on \((0,1/4,1/2,3/4,1)\), of weights \((7,32,12,32,7)/90\), needs just **three** new second-layer rows. If \(\sqrt5\) is present, the four-point Lobatto rule with interior clocks \((1\pm1/\sqrt5)/2\) and weights \((1,5,5,1)/12\) needs just **two**. The rooted order conditions now follow by quadrature on the actual point values. Only second-layer rows can tap the first layer, so \(D^2=0\). The two rules have cleared seventh-order bush defects \(1/384\) and \(1/300\), respectively; these are units in the stated fields, including characteristic seven. Thus the construction gives **exact** order six.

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


Suppose also that the head has no model alias through tree order four and that its nonzero \(\mathbf g_H\) is supported on just one physical stage \(i\) with \(b_i=0\). Its grade-three defect space has dimension two: it is the kernel of the four-dimensional polynomial decoder on the six-dimensional head space. The two vectors \(\mathbf g_H,\mathbf k_H\) are independent. Otherwise the line spanned by \(\mathbf g_H\) is invariant under \(H\), and under \(C\) because \(\mathbf g_H\) has one physical support coordinate. Apply the polynomial diagonal map \(C^\dagger\), which inverts nonzero clocks and is zero on zero clocks, to \(C\mathbf c-2H\mathbf c=-2\mathbf g_H\). Modulo this invariant line it gives \(\mathbf c=2C^\dagger H\mathbf c\). The operator on the right is strict and nilpotent, so \(\mathbf c\) belongs to the line. This contradicts \(\mathbf b^{\mathsf T}\!\mathbf c=1/2\) and \(\mathbf b^{\mathsf T}\!\mathbf g_H=0\). The two independent defects are thus a basis, and \(\mathbf h_H\) is a linear combination of them.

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
