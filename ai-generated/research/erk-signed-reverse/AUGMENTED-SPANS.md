# Check every rooted-tree order condition without listing the trees

For a rational tableau, it suffices to check at most \(s+1\) vectors
per order, where \(s\) is the number of stages. The vectors come from
exact basis reduction, not from selecting a small sample of trees.

Let \(D\) be the common denominator of \(A\) and \(\mathbf b\).
For a tree \(t\) of order \(n\), define
\[
  \mathbf x_t\coloneqq
  D^{n-1}\left(\frac{t!}{n}\boldsymbol\Phi_t(A),\,1\right).
  \tag{1}
\]
Here \(t!/n\) is the product of the factorials of the root's
branches. The extra coordinate lets us write the normalized order
condition as one homogeneous linear equation:
\[
  n(D\mathbf b)^{\mathsf T}\!\mathbf v = D\alpha,
  \qquad (\mathbf v,\alpha)=\mathbf x_t .
  \tag{2}
\]
The vectors in (1) have integer coordinates. Equation (2) is equivalent
to the usual rooted-tree condition after dividing by \(D^n\) over the
rationals. Once checked, the equality also holds in the localization
\(\mathbb Z[1/D]\), and hence in every commutative ring inverting \(D\).

If \(t\mathbin{\triangleleft}u\) attaches \(u\) as an additional
branch of the root of \(t\), its vector is
\[
  \mathbf x_{t\mathbin{\triangleleft}u}
   =\bigl(\mathbf v\odot(|u|(DA)\mathbf w),\;D\alpha\beta\bigr),
  \qquad
  (\mathbf v,\alpha)=\mathbf x_t,\quad(\mathbf w,\beta)=\mathbf x_u .
  \tag{3}
\]
The stage weight vector of the new tree is the entrywise product of
the old stage weight vector and \(A\boldsymbol\Phi_u(A)\);
the new root's branch factorial product acquires just the factor
\(u!\). This is the same normalized Butcher-product identity used in
the [Lean sufficient-flags proof](../../lean/RKCert/ReviewedNative/SufficientGradedFlags.lean).

Every nontrivial rooted tree is obtained by attaching a branch, so
(3) gives the exact span at order \(n\) from the basis pairs at
orders \(a,b\) with \(a+b=n\). Bilinearity is what allows replacing
trees by bases. Start with the all-ones augmented vector at order
one, and check (2) on each basis. The
[verifier](augmented_span.py) computes the bases over \(\mathbb Q\)
using integer cross-multiplication and removes common factors
along the way. For each order it tries at most \((n-1)(s+1)^2\)
basis pairs. This counts candidate pairs, not bit operations.
Unlike the proof of order, failure of the next order must survive
the intended coefficient changes; the literal verifier checks those
witnesses separately.

Use `verify.py --span` in place of `--all` for an exact
verification without tree enumeration. Both modes independently
pass for the 38-stage order-15 tableau; the span replay also checks
all the order conditions of the [order-16 tableaux](FACTORIAL-ORDER-16.md).
The Python span verifier is not a Lean proof.

## When one weighted representative suffices

Set \(B=DA\), \(W=\operatorname{diag}(D\mathbf b)\), and
\(P_n(v,\eta)=(Wv,nWBv,\eta)\). Against \((u,\xi)\) of size \(a\),
the two ordered graft balances at \(p=a+n\) have stage terms
\(p\,u^{\mathsf T}(nWBv)\) and \(p\,(aBu)^{\mathsf T}Wv\);
both subtract \(D^2\xi\eta\), by (2)–(3).

The [signed reverse feed](CONSTRUCTION.md#every-rooted-order-condition-and-the-exact-next-defect)
is \((I-TE)\Pi\), with virtual weights only on the suffix. Here
\(E\) evaluates at suffix clocks and \(I\) evaluates the primitive
from zero. If \(\Pi\) is exact through tree size \(m\), a child
of size at most \(m\) has suffix primitive \((I-TE)g_t+TEg_t=Ig_t\):
inductively its stage values are \(Eg_t\), and products give the
next root. Thus the virtual normalized column \(N_t=(t!/n)\Phi_t\)
and its marked primitive \(n\widetilde A N_t\) have exact suffix
values \(c_S^{n-1}\) and \(c_S^n\) for \(n=|t|\le m\).

For the literal fold, the copy map \(Q\) preserves ones and
products, so tree columns lift along \(Q\). The owner equations
are \(\widetilde A Q=QA\) and \(\mathbf b=Q^{\mathsf T}\widetilde{\mathbf b}\).
With \(W_0=\operatorname{diag}(\mathbf b)\) and similarly
\(\widetilde W_0\), one has \(Q^{\mathsf T}\widetilde W_0 Q=W_0\) and
\(Q^{\mathsf T}\widetilde W_0\widetilde A Q=W_0 A\). Pushing down the
two weighted identities and multiplying by \(D^n,D^{n+1}\),
respectively, gives, with \(c_D=B\mathbf1=Dc\),
\[
    P_n(\mathbf x_t)=(Wc_D^{n-1},\,Wc_D^n,\,D^{n-1})\qquad (n\le m).
\]
On the rational grade span the profile therefore depends only on
the last coordinate. Cross-multiply in the integers against the
normalized bush, whose last coordinate is \(D^{n-1}\ne0\). One
representative suffices for both balance tests, not for target
membership without a separate reconstruction argument.

The [57-stage order-18 tableau](order-18-factorial-57/README.md#chronology-and-the-order-argument)
and [70-stage order-20 tableau](order-20-factorial-70/README.md#order-via-two-defect-spaces)
have \(m=9\), covering right sizes 1–9, not the \(10+10\) split
at order 20. This is a written reduction, not a Lean check.

### Why Euler and midpoint branches cannot do this

In every grade \(n\ge3\), their weighted profiles span a module
containing a split copy of \(R^2\). Assume only \(2\mathbf b^{\mathsf T}\!\mathbf c=1\)
over a nonzero commutative ring \(R\) with \(6\) and the mesh denominators
invertible. Take any disjoint union of
[signed Euler and midpoint branches](../MIDPOINT-CENTERED-PRIMITIVE.md),
with arbitrary output weights. Literal folds as above are allowed:
\(Q\) has one 1 per row, zeros elsewhere, hits every physical stage,
and \(\widetilde A Q=QA\). Thus any preimage of a stage gives the
same values of rooted columns there. Use \(D=1\) in the profile
(rescaling its blocks by units does not affect splitting).

Put
\[
 \mathbf c\coloneqq A\mathbf1,\quad C\coloneqq\operatorname{diag}(\mathbf c),\quad
 \mathbf g\coloneqq 2A\mathbf c-C\mathbf c,\quad
 \mathbf d\coloneqq(2A-C)\mathbf g . \tag{W}
\]
In every row \(d_i=\mu_i c_i\) with \(\mu_i\) a unit. For Euler
\(\mathbf g=-\eta\mathbf c\), giving \(\mu_i=\eta^2\); for implicit
midpoint \(\mathbf g=(h^2/4)\mathbf1\), giving \(\mu_i=h^2/4\).
Explicit midpoint has \(g_j=0,-h^2\) at even, odd indices respectively.
Rows use the opposite parity, so \((A\mathbf g)_j=-h^2 c_j,0\)
respectively and \(\mu_j=-2h^2,h^2\).

At grade three the normalized chain minus bush gives
\((W_0\mathbf g,3W_0 A\mathbf g,0)\). Its entries generate the unit
ideal, since \(c_i=\mu_i^{-1}(\tfrac23(3A\mathbf g)_i-c_i g_i)\).
At grade \(n\ge4\) use the zero-augmentation combination
\[
 C^{n-4}(2(3A\mathbf g)-3C\mathbf g)=3C^{n-4}\mathbf d .
\]
Indeed \(3A\) extends the normalized size-three trees, and each
\(C\) adds a root leaf. The first weighted block has entries
\(3\mu_i b_i c_i^{n-3}\). No maximal ideal contains all of these:
in its residue field every \(b_i c_i\) would vanish, contrary to
\(2\mathbf b^{\mathsf T}\!\mathbf c=1\). Thus in either case a
linear functional takes this profile to 1. Subtract its value on the
bush times the last-coordinate functional. Together with that last
coordinate this gives a left inverse on the two profiles, not just
independence over a field.

Ordinary order and a weighted transpose do not suffice. In the
unmerged [order-six Euler extrapolation](../exact-order-over-rings/EULER-EXTRAPOLATION.md#extrapolation-with-no-extra-inverses)
all weights are nonzero, so the weighted transpose exists over
\(\mathbb Q\). The second stage in the two-step block has weight
\(2/3\), clock \(1/2\), and \((Ac)_i=0\). The size-three bush and
chain have \(N_t\) values \(1/4\) and \(0\) there, so their first
weighted blocks differ despite the same nonzero augmentation.

## Reducing the top order to the two grafts involving a leaf

At order \(p\ge4\), it suffices to check the two types of graft
\((p-1,1)\) and \((1,p-1)\) under the following hypotheses. Work with
integer augmented columns, \(D\ne0\), and componentwise multiplication
including the last entry. Define
\[
 E_j(\mathbf u,\xi)\coloneqq(jB\mathbf u,D\xi),\qquad
 \mathcal C\mathbf x\coloneqq\mathbf x\odot E_1\mathbf1 .
 \tag{4}
\]
Here \(E_j\) is extension at size \(j\), and \(\mathcal C\) attaches a
leaf to the root. Use graded modules through size \(p-1\) that contain the actual tree
columns, for example the exact spans or superspaces verified by the
lower-grade graft checks. At size one take the span of the leaf. Require
closure under extension and leaf attachment whenever the resulting size
is at most \(p-1\). Assume that, at each size
\(2\le k\le\lceil p/2\rceil\), columns with zero last coordinate
vanish at every stage of nonzero weight. This applies to saturated
packets as well: an integer linear equality on generators passes to
their saturation by cancelling a nonzero integer multiplier.

For any graft \(\mathbf x\odot E_n\mathbf y\) with input sizes
\(a,n\ge2\) and \(a+n=p\), the two factors have sizes \(a,n+1\).
Write the smaller factor as \(\mathbf q\), of size
\(k=\min(a,n+1)\le\lceil p/2\rceil\), and the other as \(\mathbf r\).
Since \(\mathcal C^{k-1}\mathbf1\) has last coordinate \(D^{k-1}\),
the column
\(D^{k-1}\mathbf q-q_*\mathcal C^{k-1}\mathbf1\)
has zero last coordinate. Multiplication by \(\mathbf r\) preserves
both that zero and every zero at a stage of nonzero weight. Thus the
residual in (2) on the original graft, multiplied by \(D^{k-1}\),
is \(q_*\) times the residual on \(\mathcal C^{k-1}\mathbf r\).
The latter is a graft of type \((p-1,1)\), since
\(\mathcal C^{k-2}\mathbf r\) has size \(p-1\). Cancellation over the
integers proves the claim. No new unit is needed upon base change.

At \(p=20\), the \(10+10\) graft has factors of sizes 10 and 11.
Only the first factor needs the stage identity. The decoder through
size nine gives it: the root product at size ten uses primitives of
size at most nine. No size-ten primitive identity is needed. An exact-arithmetic replay
checked all 625 pairs of the two grade-ten bases for the 70-stage tableau.
For the 57-stage order-18 tableau, the same identity passed all 3,217
nonleaf pairs, in addition to the two leaf cases (55 rows each). Neither
replay replaces the missing lower-grade Lean closure.

This argument proves the top residuals, not closure at lower grades.
To certify the top order one can take the kernel of (2) itself as the
terminal module. A prescribed top packet may need a separate membership
argument.

## When extension and leaf attachment generate every grade

For the two folded matrices above, **the word conditions imply all rooted
conditions**, grade by grade through the stated order, for arbitrary output
weights over a characteristic-zero field. The key is to account for each
coordinate where a small tree differs from the bush. This is a property
of these fixed matrices, not a sufficiency theorem for arbitrary tableaux.

Work over \(\mathbb Q\). Start with the leaf and generate only by (4):
\[
 U_1\coloneqq\mathbb Q\mathbf1,\qquad
 U_{j+1}\coloneqq\mathcal C U_j+E_j U_j . \tag{5}
\]
These are the spans of augmented columns for trees with at most one
nonleaf child at each vertex. Indeed, either remove a leaf at the root
or undo an extension. Put \(\mathbf h\coloneqq E_1\mathbf1\) and set
\[
 S_k\coloneqq\{i<s:\ D^{k-1}z_i\ne z_*h_i^{k-1}
                  \text{ for some }\mathbf z\in U_k\}. \tag{6}
\]
Stage indices start at zero; the last coordinate is not a stage.

**Criterion.** For each \(2\le k\le\lceil p/2\rceil\) and \(i\in S_k\),
suppose \(h_i\ne0\) and \(\mathbf e_i\in U_{2k-1}\).
Then \(U_m\) is the full rooted span for every \(m\le p\).

Indeed, \(\mathcal C\mathbf e_i=h_i\mathbf e_i\), so the axis persists
at every later grade. For a nonleaf graft of total size \(m\), use the
same smaller factor \(\mathbf q\) and larger factor \(\mathbf r\) as
in the top-order proof. By induction and (5) their grades are \(k\)
and \(m+1-k\), with \(m\ge2k-1\). Hence
\[
 D^{k-1}(\mathbf q\odot\mathbf r)
 = q_*\mathcal C^{k-1}\mathbf r
   + \sum_{i\in S_k}(D^{k-1}q_i-q_*h_i^{k-1})r_i\mathbf e_i
 \ \in U_m . \tag{7}
\]
The sum also accounts for the augmentation: the difference there is
zero. Cancel \(D^{k-1}\). Grafts involving a leaf are already in (5),
which completes the induction. The same closure proof works for
saturated integer modules: cancel nonzero integers by saturation,
not by assuming they are units in a target ring.

Run `python3 check_leaf_axes.py` in this directory. The
[exact replay](check_leaf_axes.py) checks (2), (6) and each required
axis, not merely the dimensions. For the 57-stage matrix the new
exceptional indices at grades 3, 4, 7, 8 and 9 are respectively
1; 2–6; 8–15; 7 and 17; 18–21. The 70-stage matrix has the same
list and adds 22–26 at grade 10. Each axis need only be checked once.

| Matrix | Through grade | Full graft candidates | Candidates in (5) |
|---|---:|---:|---:|
| 57 stages | 17 | 8,123 | 715 |
| 57 stages | 18 | 11,450 | 825 |
| 70 stages | 19 | 16,330 | 1,023 |
| 70 stages | 20 | 22,393 | 1,159 |

At grade \(m\) the two counts are \(\sum_{j=1}^{m-1}\dim U_j\dim U_{m-j}\)
and \(2\dim U_{m-1}\), counting the common size-two column just once.
These are candidate counts, not timings or Lean checks.

### Arbitrary output weights after base change

For these two matrices the implication also holds **for every output
vector over every commutative ring inverting \(p!\)**. This needs an
additional argument: clearing rational identities for one output vector
does not establish equality of spans after base change.

Form (5) over \(\mathbb Z[1/p!]\), without saturation. The replay checks
\(D\mid(p!)^5\). Outside the sets (6) the coordinate identities still
hold, since this ring embeds into \(\mathbb Q\). What remains is to
produce the axes in the actual modules and check that the corresponding
\(h_i\) are units.

The separate computation `local_axes` starts at the leaf. Every row at
the next grade comes from (4), integer linear combinations and removal
of common factors supported on primes dividing \(p!\). This includes the
Euclidean steps: a quotient is an integer multiplier, not an inverse of
the pivot. The rows need not span the module; each is a member. A row
supported at \(i\) alone certifies the axis when its entry is a unit.
Both this entry and \(h_i\) reduce to absolute value one by repeatedly
removing the gcd with \(p!\). All required axes occur by grade 10 for
the 57-stage matrix and by grade 11 for the 70-stage matrix, each by
its own deadline \(2k-1\). Thus the only factors cancelled are units.
Mapping these linear combinations to the target ring proves the claim.

### Why the first six axes appear when they do

For the common prefix on stages 0–6, the first possible grades are
**3 for stage 1 and 7 for each of stages 2–6**. This holds over every
nonzero commutative ring inverting 30. The same grades apply to the two
full matrices over their respective coefficient rings and after base
change to any nonzero ring inverting \(p!\). We do not claim that the
suffixes are defined over \(\mathbb Z[1/30]\).

Use (1) without the factor \(D^{n-1}\), using \(D=960\) for the prefix
and the respective common denominators for the full matrices. These
are unit rescalings. Suppress zero augmentations and put
\[
  \mathbf c\coloneqq A\mathbf1,\qquad C\coloneqq\operatorname{diag}(\mathbf c),
  \qquad \mathbf f\coloneqq A\mathbf e_1 . \tag{8}
\]
On both full matrices,
\[
  2A\mathbf c-\mathbf c^{\odot 2}=-\mathbf e_1/9,\qquad c_1=1/3.
\]
Thus \(\mathbf e_1\) occurs at grade three, and not earlier since the
first two grades each have one generator with augmentation one.
As \(C\mathbf e_1=c_1\mathbf e_1\), it persists.

Both \(\mathbf f\) and \(A\mathbf f\) vanish outside stages 2–6. There,
in order, the clocks and entries of \(\mathbf f\) are
\[
  (2/3,1/3,1,1/2,1),\qquad (2/3,1/3,-9,9/8,81).
\]
The vector \(\mathbf f\) is available at each grade 4–7 by extending
\(\mathbf e_1\) and cancelling the grade multiplier (3, 4, 5 or 6).

In general, suppose the support of a vector has \(r\) distinct clocks
with unit pairwise differences. If the vector is available in \(r\)
consecutive grades, its restriction to each clock is available in the
last grade: apply a Lagrange polynomial in \(C\), taking each term from
its required grade. Here at grade seven
we have \(\mathbf f,C\mathbf f,C^2\mathbf f,C^3\mathbf f\)
and \(A\mathbf f\). The four distinct clocks have unit differences,
so cubic interpolation suffices. All five entries of \(\mathbf f\)
on its support are units. Only stages 4 and 6 share a clock; after
eliminating the three singleton coordinates, \(A\mathbf f\)
separates the remaining two because
\[
  (A\mathbf f)_6/f_6-(A\mathbf f)_4/f_4=-5/81
\]
is a unit. This proves membership without row reduction.

Why not grade six? Row 7 is the embedded order-six output. Since
\(z_0=0\) in every grade above one, its grade-six condition is
\[
  81z_2+81z_3+10z_4-64z_5+z_6=20z_* .
\]
The replay checks this equation on the grade-six word span. Its
restriction to the prefix involves only denominators dividing powers
of 30, so the identity on the original columns survives base change.
All five coefficients on the left are units. This excludes each of the
five axes at grade six, and hence at every earlier grade by persistence.

### A certificate for the later axes

Here we work with the full matrices and invert \(p!\). The following
grades suffice for (7); they are not claimed to be the earliest ones.
All clocks used for persistence are units. When an axis is available
from grade \(j\), its image under \(A\) is available in every grade
\(j+1,\ldots,p\): extend the axis at the preceding grade and cancel
the grade multiplier. At any grade we may erase coordinates whose
axes are already available **in that grade**.

**Stages 7–15 and 17 by grade 10.** Use the difference between
extension of the grade-\(n-1\) bush and the grade-\(n\) bush:
\[
  \mathbf q_n\coloneqq (n-1)A\mathbf c^{\odot(n-2)}-\mathbf c^{\odot(n-1)} .
  \tag{9}
\]
We need more than clock powers of the first five known columns of
\(A\). At stages 7 and 15 the clock is one and
\[
  21a_{15,j}=29a_{7,j}\pmod {31}\qquad(2\le j\le6).
\]
Thus those columns and all their clock powers cannot separate these
two stages in characteristic 31.

At grade 10 the six vectors \(C^jA\mathbf e_i\) for \(i=5,6\) and
\(0\le j\le2\) are available by extending the axes at grades
\(9-j\) before applying the clock powers. Also take
\(C^3\mathbf q_7,C^2A\mathbf q_7,C^3A\mathbf q_6\).
In turn append \(C^2\mathbf q_8\) and \(C^2A^2\mathbf q_6\).
These vectors all belong to grade ten and vanish outside stages
1–15 and 17. Erase the known axes 1–6. The two determinants on
stages 7–15 and 17 have reduced numerators with gcd \(125\).
All denominators are units. The adjugates produce every axis times
each determinant; Bézout's identity gives the axes themselves.
No stage-16 axis is used.

Over a nonzero ring inverting the factorial, grade ten is sharp for
stages 8–15. At grade nine,
\[
 \begin{aligned}
 -176975z_7+162000z_8&+139264(z_9+z_{10})-8z_{11}\\
  &-137781(z_{12}+z_{13})-8z_{14}+189000z_{15}=21000z_* .
 \end{aligned}
\]
The replay verifies this homogeneous equation on the grade-nine word span.
All coefficients on stages 8–15 are units after inverting \(18!\),
and persistence rules out earlier appearances as well. This also
proves sharpness for stage 7 over the rationals, but its coefficient
need not be a unit in the target ring. It does not address the
earliest grade of stage 17.

**Stages 18–21 by grade 14.** The column \(A\mathbf e_{17}\) is
supported on stages 18–21, with entries
\((-64/729,64/729,-768/78125,14080/729)\) at clocks
\((1/3,2/3,4/5,-1/3)\). All entries and pairwise clock differences
are units. Interpolating over grades 11–14 gives all four axes.

**Stages 22–26, only for order 20.** The combinations
\[
 (r_{18},r_{19},r_{20})\coloneqq(4692/7,476,390625/1701),\qquad
 \mathbf y_j\coloneqq A(\mathbf e_j-r_j\mathbf e_{21})
 \quad(18\le j\le20) \tag{10}
\]
vanish outside stages 22–26. Use the three columns at grade 16
and the \(C\)-images of the first two from grade 15. The absolute
determinant on these five stages is \(3^6 5^8 7^4 11/2^{25}\), a unit.

The [replay](check_leaf_axes.py) checks the support identities and
minors on the literal matrices and compares these grades with
\(2k-1\) for every index in (6).

## Which coefficient rings preserve an order condition?

Keep the **integer span** of each grade instead of its rational span.
The same bilinear recurrence applies over \(\mathbb Z\). Use
Euclidean row operations without dividing by the content of a row:
such a division can erase an obstruction in positive characteristic.

For fixed \(A,\mathbf b\), take the gcd of the values of
\(n(D\mathbf b)^{\mathsf T}\!\mathbf v-D\alpha\) on the integer
generators at grade \(n\). In any nonzero commutative ring inverting
\(D\), every order condition at that grade holds if and only if
this gcd is zero in the ring. There is no field or reducedness
assumption. Taking the gcd across grades gives the analogous
criterion for order at least \(p\).

If one checked tree gives a nonzero scaled defect, the unknown gcd
divides it. Strip primes dividing \(D\) from that defect to obtain
a modulus \(m\). Run the recurrence modulo \(m\), and take the gcd
of \(m\) and the final generator values. This computes the same
ideal after inverting \(D\), without factoring the witness.
The argument also works starting from the gcd of several checked
defects. Use `--complete-defect` on a literal to fall back to
this test if ordinary witnesses do not prove exact order.
If all supplied defects vanish, the fallback uses integer spans.

The [checker regression](check_integral_span.py) compares both
versions with exhaustive enumeration. One fixture has zero tall
and bushy defects at grade four but a unit ideal after inverting 6.
Another has grade-three ideal \((25)\) after inverting 6: order
three holds modulo 5 and 25, but not modulo 125.

The integer spans also retain the information necessary for a
fixed-\(A\) existence question. If \(D\) clears \(A\) and
\(\mathbf b\) is unknown, impose \(n\mathbf v^{\mathsf T}\mathbf b
=\alpha\) for each integer generator at each relevant grade.
Smith reduction of the resulting integer system uses only
invertible row and column operations over every target ring.
Its diagonal equations test divisibility in the target ring,
where a rank test over a field would lose that information.

## Retaining actual rooted trees as witnesses

The same recurrence now optionally retains the original tree and its
integer vector at each successful rational basis insertion
(`tree_witness_bases`). Internally the elimination rows are still
primitive integer combinations; the next grade uses the selected
original vectors. Bilinearity ensures that these generate exactly the
same rational spaces as the echelon rows. This is not a second order
verifier or a different normalization.

For each selected tree of grade \(n\), multiply its stage coordinates
by \(n\), leaving the final coordinate unchanged. A further exact
basis reduction across all grades through \(p\) gives at most \(s+1\)
actual tree equations that determine the affine space of admissible
output weights on the **fixed** stage matrix. If the equations are
inconsistent, a linear combination of these rows cancels the stage
coordinates but not the last coordinate. The basis depends on the
stage matrix; it does not solve for the matrix itself. The same rational
certificates transfer to ordered fields (indeed any characteristic-zero
field), while the existing integer module and localization arguments
remain unchanged. The common recurrence and closure implication are
already formalized in
[RootedTreeAugmentedSpan](../../lean/RKCert/ReviewedNative/RootedTreeAugmentedSpan.lean).
Selection of literal witnesses and the joint rank reduction here are
exact arithmetic, not new Lean theorems.

### A general fixed-stage alternative in Lean

The [fixed-stage feasibility module](../../lean/RKCert/ReviewedNative/FixedStageFeasibility.lean)
extends the existing augmented-span core. For any fixed matrix \(A\)
and order \(p\), form the span of the augmented vectors
\[
  (t!\boldsymbol\Phi_t(A),1),\qquad |t|\le p.
\]
An order-p output exists if and only if this span does not contain
\((\mathbf0,1)\). The forward implication is valid over every
nonzero commutative ring. Over a field, the converse follows by
separating that vector from the span using a linear functional;
normalizing its last coordinate then produces the output vector.
The use of the factorial-scaled row needs no invertibility assumption.

A basis chosen from the augmented vectors has at most \(s+1\)
elements. If a feasible output exists, the stage projection is injective
on the span, so the bound improves to \(s\). Lean therefore proves:

- at most \(s\) actual rooted-tree conditions characterize **every**
  feasible output on a fixed stage matrix that admits order \(p\);
- if no such output exists, at most \(s+1\) actual rooted-tree
  conditions have a linear combination with vanishing stage vector
  and last coordinate one.

These statements hold over all fields, including positive
characteristic. The field assumption is used in dual separation and
basis selection, not in the inconsistent-row obstruction. The
[ten-entry audit](../../lean/AuditFixedStageFeasibility.lean) checks the
alternative, the finite witnesses, and the sharper feasible rank.
The theorem does not choose the stage matrix or solve its nonlinear
existence problem.
