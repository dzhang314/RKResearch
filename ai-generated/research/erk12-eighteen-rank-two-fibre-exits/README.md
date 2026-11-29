# Two physical fibre exits in the large rank-two ERK12 chart

**Result.** In the real, all-live, width-eighteen ordinary order-twelve
case with \(r=2,f_4=4,N=9\) or \(10\), two exact alternatives from the
[fibre packing](../erk12-eighteen-rank-two-fibre-packing/README.md) are
impossible:

1. an active rank-two four-row joint \((c,F_3)\) block;
2. a latent three-row dormant block at a common root of \(D,q\).

The first exit uses the actual strict order, low one-slot contexts,
and a one-stage deletion after lower triangular normalization.
The second uses the literal three-by-three local forward and weighted
reverse blocks. This does not settle three disjoint ordinary pairs,
the remaining effective latent blocks, or a general tableau with
zero weights. The portable native result checks the deletion lemma
under explicit rooted hypotheses, not the whole chart.

## 1. Low one-slot contexts and two exact stage operations

A stage vector is the Butcher weight vector; its **elementary weight**
is its read by \(b^\top\). Use grade equal to rooted tree size minus
one, with extension \([t]\) costing one and pointwise root product
\(t\#u\) adding the grades. A single marked slot of an expression
can be advanced by \(A\), or multiplied by the vector of an unmarked
rooted word. Pay cost one for each advance, and the grade of each
unmarked factor. The resulting elementary-weight rows are the
one-slot contexts \(\rho\), including \(b^\top\) at cost zero.
The actual old weighted reverse is \(A^\dagger=B^{-1}A^\top B\).

In this all-live chart any old context row of cost \(d\le3\) is
\((Bv)^\top\) for an actual \(v\in E_d\). Move the context operators
across the \(B\)-pairing from the elementary output toward the slot,
starting at \(1\). A product by a genuine grade-\(j\) word adds \(j\).
The operator \(A^\dagger\) sends actual original pairs of grade
\(j\le2\) to original pairs of grade \(j+1\): on the scalar part
use its reverse primitive and the paid \(L_{j+1}\) residual, writing
the scalar powers in \(Y=1-C\); on the pure part use the genuine
\(A^\dagger F_j\subset F_{j+1}\). These are precisely the
[low reverse inclusions](../erk12-eighteen-unaligned-backward/README.md#6-actual-ordinary-weighted-reverse-in-this-last-rank-four-case).

Suppose a physical cohort \(R\) has constant genuine \(E_3\) reads.
Every such context restricts on \(R\) to a constant times \(b^\top|_R\).
If a lower triangular invertible \(S\) is identity outside this
cohort, mixes only its rows, and \(S1=1\), set
\[
 A'=SAS^{-1},\qquad b'{}^\top=b^\top S^{-1}.
\]
Old and new rooted vectors through grade three agree numerically
and are transported by \(S\): an advance commutes by conjugacy,
while old products of low words have constant reads on \(R\).
Their multipliers commute with \(S\). Hence each new low context row
is exactly \(\rho S^{-1}\) and has the same constant times \(b'{}^\top\)
on the cohort. In particular all context rows of cost at most three
kill \(e_j\) at any new zero-output coordinate \(j\in R\).
This continues to hold after another such conjugacy, even if the
intermediate \(B'\) is singular; no inverse of \(B'\) is assumed.

**One-row affine normalization at a ghost.** Suppose also that
all genuine old \(E_7\) reads on \(R\) are affine in one amplitude
\(a_i\). Make a lower invertible \(S\) differing from identity in
just one row \(j\in R\) of zero output weight. It transports actual
rooted vectors through grade seven: at a root of such grade there
is at most one factor of grade at least four, while all others are
constant on the cohort. Thus that product is affine. Its first
possible transport error is in grade at least eight and supported
only on \(e_j\).

An advance transports earlier errors by the new \(A'\).
In a product of total grade at most eleven there is at most one
factor with error of grade eight or more. The other factors have
total grade at most three and exact transported profiles.
A direct error from noncommutation of the product with \(S\)
is supported on the changed axis and first has grade eight.
By induction on the word, the difference between its new vector
and the \(S\)-image of its old vector is therefore a linear
combination of \(e_j\) with new one-slot contexts of remaining
cost at most three applied. These have zero elementary weight
by the covariance just proved. The shear keeps the output row
itself, since the changed row has zero output weight. This is
order preservation, *not* exact high-grade numerical transport.

**Deletion of a late duplicate donor.** Suppose \(i<j\) physically,
\(b_j=0\), the true \(E_7\) reads at \(i,j\) agree, and all current
context rows of cost at most three kill \(e_j\). Redirect the
strict successors of \(j\) to read \(i\):
\[
        \widehat A=A+(Ae_j)(e_i-e_j)^\top.
\]
The new operator is strict and no longer reads column \(j\).
Through grade eight all profiles agree, because the first possible
forwarding error is an advance of a grade-eight input. The identity
\[
 \widehat A\widehat z-Az
   =A(\widehat z-z)+(Ae_j)(\widehat z_i-\widehat z_j)
\]
makes its higher direct source an arbitrary multiple of the
**old** physical \(Ae_j\). In a product through grade eleven there
can again be at most one large error factor. Thus each added context
on \(Ae_j\) has cost at most two and kills it by the cost-three
premise on \(e_j\). Deleting physical row and column \(j\) and its
zero output does not change any of these elementary weights.

The deletion operation is kernel checked in
`ai-generated/lean/RKCert/ReviewedNative/ERKOneLargeGhostPruning.lean`,
using the earlier `ERKLateDuplicatePruning.lean` word grammar and
ordered finite-coordinate removal. Its theorem `pruneOneLarge`
uses an agreement grade \(m\), a tested outer context cost
\(k<m+2\) on \(Ae_j\), and preserves all elementary weights through
grade \(m+2+k\). `pruneOrderTwelve` takes \(m=7,k=2\).
The covariance and the shear supplying its premises are written.

## 2. The active rank-two four-row block cannot occur

By the large-head joint-block classification, this block \(R\)
has four rows, its local core has dimension two and contains
its indicator, and the head is cleared on all four rows.
The actual \(E_7=P_6(c)+U+wP_3(c)\) restricts to affine
functions of a nonconstant amplitude \(a\) on \(R\), and \(E_3\)
is constant there. Its indicator and the supported choice of
\(a\) are in \(U\subset F_4\), giving the three genuine moments
\[
                  \sum_{i\in R} b_i a_i^d=0,\qquad d=0,1,2.
\]
If there are at most three distinct amplitudes, interpolation
makes every amplitude pool zero. Original weights are individually
nonzero and \(a\) is nonconstant, so there must be two amplitudes
in two opposite-weight pairs. The other possibility is four
distinct amplitudes.

We first use a **quadratic** last-row change as in the
[exact fibre normalization](../erk12-eighteen-rank-two-fibre-packing/README.md#6-exact-two-ghost-transfer-for-the-local-affine-charts).
If its last row evaluates polynomials through degree two in \(a\)
at a target amplitude, every actual rooted vector through grade
eleven is exactly transported. Indeed a product with a factor of
grade at least eight has every other factor constant on the
cohort. Otherwise there are at most two nonconstant factors, each
affine in \(a\), so the required product degree is at most two.
This differs from the subsequent affine-at-ghost operation.

* **Two amplitudes.** Let \(k\) be the latest member, with
  equal-amplitude peer \(i\). Write \(j_0<j_1\) for the other
  physical pair. Replace only row \(k\) by
  \[
        e_{j_1}^\top+(b_k/b_{j_1})(e_k-e_i)^\top.
  \]
  Its diagonal is nonzero, and its action on any polynomial
  in \(a\) is evaluation at \(a_{j_1}\). From \(b'{}^\top S=b^\top\)
  one gets \(b'_k=b_{j_1}\) and \(b'_{j_1}=b'_i=0\); the earlier
  \(j_0\) is untouched. Rows \(j_0,j_1\) still agree through
  \(E_7\). The covariant low contexts kill the new ghost
  \(e_{j_1}\), so redirect it to \(j_0\) and delete it by §1.

* **Four amplitudes.** Write \(i_1<i_2<i_3<i_4\) for the four
  indices with distinct amplitudes \(a_1,a_2,a_3,a_4\).
  Replace row \(i_4\) by quadratic Lagrange evaluation at \(a_1\)
  from the three old nodes \(a_2,a_3,a_4\). The \(i_4\) diagonal
  coefficient is
  \((a_1-a_2)(a_1-a_3)/((a_4-a_2)(a_4-a_3))\ne0\).
  The new amplitudes are \(a_1,a_2,a_3,a_1\).
  Transport of the old supported \(a\) and its square gives the
  same three zero moments in the new amplitudes. Interpolation
  forces \(b'_{i_2}=b'_{i_3}=0\), with the other two weights
  opposed. Now further change the ghost row \(i_3\) to
  \[
       e_{i_3}^\top+
         \frac{a_1-a_3}{a_2-a_1}(e_{i_2}-e_{i_1})^\top .
  \]
  This has diagonal one and transports \(E_7\) so that the
  entire \(i_3\) read equals the earlier \(i_1\) read. Its
  order preservation and covariant context vanishing follow
  from the one-row affine operation in §1. Delete the ghost
  \(i_3\) by the second operation there.

Both cases construct a strict ordinary order-twelve tableau of
width seventeen, contradicting the
[eighteen-stage floor](../../lower-bounds/paid-beta/05-PAID-ORDER-TWELVE.md).
No order between actual numerical clocks or exterior weight sign
is assumed, and the four specific physical block rows need not
be consecutive.

## 3. The dormant latent common root cannot occur

This is the dormant three-slot option of the
[latent common-root branch](../erk12-eighteen-rank-two-fibre-packing/README.md#5-the-one-clock-latent-cases).
Let \(R=(i_1<i_2<i_3)\) be its three actual inactive peers at
\(\eta\in Z(D)\) where \(q(\eta)=0\). Here \(\eta\in(0,1)\),
the localized \(u\) is nonzero at all three rows, and the
head is gauged zero there. The other two core directions are
disjoint active indicators. The ordinary pool on \(R\) is the
positive Lobatto mass \(\omega_\eta\). Thus the pure \(u\)
is not constant there, since \(b^\top u=0\).

Both \(Au\) and \(A^\dagger u\) are in \(F_5\): the first uses
the true grade-four \(u\); the second follows also by testing
against \(E_6\) via \(AE_6\subset E_7\) and the full
annihilators \(BF_4,BF_5\). Their restrictions to \(R\) are
therefore multiples of \(u\). The first forward and the first
reverse cohort reads, respectively, are zero by strictness
and the support of \(u\), so both multiples are zero.
The actual three-by-three block on \(R\) vanishes: \(Au\) at
\(i_2\) kills \(A_{i_2,i_1}\), \(A^\dagger u\) at \(i_2\)
kills \((b_{i_3}/b_{i_2})A_{i_3,i_2}\), and \(Au\) at \(i_3\)
then kills \(A_{i_3,i_1}\). All these divided weights and
amplitudes are nonzero.

Put \(P=D/(X-\eta)\), \(q_0=q/(X-\eta)\). The genuine grade-four
input \(E=P(c)-q_0w-u_{\rm active}\) has model \(P\),
where the two genuine active indicators clear their physical
reads even if a mask shares \(\eta\). Its support is restricted
to \(R\) and the literal endpoint axes; on \(R\) it equals
\(P(\eta)\). The actual grade-five \(CE\) clears the physical
origin. The terminal is too late to contribute there, and
all the internal taps are zero. Thus the numerical \(A(CE)\)
is zero at all three physical rows of \(R\). Its genuine
grade-six model is \(J[XP]\), while its pure remainder on
\(R\) is one multiple of \(u\), by \(F_6=U+wP_2(c)\). This
multiple cannot cancel the same nonzero constant \(J[XP](\eta)\)
at all three rows, because \(u\) is nonconstant. Nonvanishing
is the previously checked
[fixed omitted-root primitive](../erk12-eighteen-two-pair-middle-geometry/README.md#1-ingress-and-the-true-grade-four-localized-test).
This does not kill the head-effective common-root case
including its possible fourth peer, or the uniform nonzero
head triple with \(q(\eta)\ne0\).

## 4. Exact remaining three-pair chronology

In the fully cleared survivor take the three disjoint literal
opposite-weight pairs as the indicator basis of \(U\).
Every exterior physical row has nonzero \(w\), including the
common double if present, by the [exact exterior census](../erk12-eighteen-rank-two-fibre-packing/README.md#4-exact-signed-exterior-geometry-in-the-fully-cleared-large-branch).
Take the first chronological completion \(j\) of any core pair
\((i,j)\), with indicator \(s\). Since the two weights are opposed,
their coordinate contrast is a nonzero multiple of \((Bs)^\top\).
Its row contrast after \(A\) is a multiple of
\((B A^\dagger s)^\top\). The genuine \(A^\dagger s\in F_5\)
has the form \(u+w p(c)\) for \(u\in U,\deg p\le1\), and the
contrast is supported strictly before physical \(j\).

If \(p=0\), this support condition forces \(u=0\), since no literal
core pair is entirely before the first completion. The two \(A\)
rows would be literally equal. In that situation strictness
allows merging them at the earlier row (redirect its successor
column and add the two output weights), preserving all rooted
profiles at retained rows and every elementary weight, by direct
induction. This contradicts the true width floor. Therefore
\(p\ne0\). Every exterior row strictly after physical \(j\) is at a
root of \(p\), since its head read is nonzero and its core read
vanishes. All such exterior rows consequently have **one** numerical
clock, so there is at most one in the coprime chart, at most two
when they are the common double. Every other core completion is
later and has the same upper bound on its following exterior rows.

The statement dualizes in the genuine ordinary weighted reverse:
its pure flags through grade five agree with the original ones,
all core pairs and exterior head reads are the same under physical
reversal, and its chronological first completion is the latest
original first presentation. Thus all first core presentations
precede every original exterior row except for a possible single
initial exterior clock (with two peers only at the common double).
In the coprime chart the eight middle exterior stages are therefore
strictly between all three first presentations and all three
completions. This uses only the first completion in each direction;
it does not assert that every individual \(A^\dagger s\) has
nonzero exterior component.

## Checking the portable theorem

For any of Lean 4.34.1, 4.35.0, 4.36.0, or 4.37.0-rc1,
work from `ai-generated/lean`. Temporarily create
`$BUILD/RKCert/ReviewedNative`, compile the earlier file by
`lean -o "$BUILD/RKCert/ReviewedNative/ERKLateDuplicatePruning.olean" RKCert/ReviewedNative/ERKLateDuplicatePruning.lean`,
then run `LEAN_PATH="$BUILD" lean RKCert/ReviewedNative/ERKOneLargeGhostPruning.lean`
with the same compiler. No pinned library is used. The three
new printed theorem axiom lists contain only standard Lean
logical axioms, no `sorryAx` or executable finite certificates.
