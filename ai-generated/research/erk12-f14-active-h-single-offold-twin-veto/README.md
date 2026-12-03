# Active-h F14: one off-old raw twin cannot reach order twelve

Take the physical fourteen-stage old head of the
[active-h real order-ten control](../erk12-f14-active-h-actual-low-entrance),
with the literal degree-seven decoder at eight old
evaluation clocks and the actual strict five-raw
attachment. The five raw rows use exactly four
distinct scalar labels (one label occurs twice);
none of those labels is an old evaluation clock.
The twin may include the last stage, have a
chronological gap, and have either nonzero or
zero pooled ordinary weight. Individual zero
ordinary weights are allowed. This is a
nineteen-row construction obstruction within
the specified chart, not a general ERK12 floor.

The proof also works for a moving old head
satisfying precisely the physical/source
hypotheses and three nonzero moment guards in
the [active-h singleton proof](../erk12-f14-active-h-safe-delay-singleton-veto),
including **both** retained old safe moments at
\(h\). In particular releasing either of those
moments is outside this statement.

## 1. Actual marker degrees, not pooled profile assumptions

Write \(f_t\) for the raw Butcher weight vector
minus the decoded old one, \(B\) for the raw
strict lower triangular block, \(\lambda\) for
the literal raw ordinary row, \(C\) for the
diagonal of raw clocks and \(T=I-C\). Let \(K\)
be the degree-eight nodal polynomial for the
literal old evaluations. At every raw label
\(x\), \(K(x)\ne0\) by hypothesis. For an actual
primitive source, write its old interpolation
polynomial as \(L\), and its full first raw
response as \(V=U+EL\) in the original physical
attachment \( (I-BE)D+\sum U^\alpha q_\alpha\).
There are two independent lower \(L\)'s from
size-six inputs and two independent delayed
\(L\)'s from the **safe size-seven** inputs,
after subtracting their paid lower components.
The third delayed direction, from safe size
eight, is used to identify literal rows but is
not used as a size-seven source.

The original grade calculations in the
[fixed two-horizon proof](../erk12-f14-fixed-two-truthful-distinct-raw-veto)
give safe onset nine, with actual safe
discrepancies through grade \(g\ge9\) spanning
\(E(K\mathcal P_{g-9})\). The true marked
lower \(V\) is at size \(7+j\) with \(j\)
root leaves and the marked safe-seven delayed
\(V\) at size \(8+j\). The interpolated
remainders are multiples of \(K\), of quotient
degree at most \(j-2\) for the lower and
\(j-1\) for the delayed. Indeed the old
interpolants have degree at most seven;
multiplying a profile by \(X\) and interpolating
retains the eight literal values, so their
difference is divisible by \(K\). The unmarked
literal responses and subtracting the paid
lower sources supply the stated degrees.
In particular the available safe tests pay
all these remainders. Thus an actual row \(d\)
killing \(f_t\) through grade \(g=9,10,11\)
has the respective numbers of genuine mark
readings:
\[
\begin{array}{c|ccc}
g& E(K\mathcal P_{g-9})&dC^jV_{\rm lower}&
                             dC^jV_{\rm delay}\\ \hline
9& j=0      &0\le j\le2&0\le j\le1\\
10&0\le j\le1&0\le j\le3&0\le j\le2\\
11&0\le j\le2&0\le j\le4&0\le j\le3 .
\end{array}
\]
All readings in this table vanish. For a
repeated label \(x\), the coefficient of its
\(x^j\) in a marked response is the actual
sum \(\sum_{i:c_i=x}d_i V_i\), **not** the
product of two independently pooled factors.

The original pure tests are exact with repeated
labels as well, as they are linear in the
ordinary row. On the two lower columns the
unweighted test \(I(X^jL)\) for \(0\le j\le4\)
is injective, and the reflected test
\(I((1-X)X^jL)\) for \(0\le j\le3\) has
kernel dimension at most one. On the two
safe-seven delayed columns the latter test
is injective. These are the exact three moment
consequences of the preceding singleton proof:
the \(X\)-weighted \(J_5,J_6\) have independent
evaluation at \(e,z\); the \(X(1-X)\)-weighted
\(J_4,J_5,J_6\) have rank two there, with kernel
generator \(Q\) satisfying \(Q(h)\ne0\);
the independent safe-seven \(L\)'s vanish
also at \(h\). All pure degrees used here are
at most eleven, so no assumption about
the scalar twelfth moment is made.

For distinct labels in a set \(S\), write
\(w_x=1/\prod_{y\in S,\ y\ne x}(x-y)\).
A row annihilating \(1,X,\ldots,X^{|S|-2}\)
is a constant times \(w\), and one annihilating
\(1,X,\ldots,X^{|S|-3}\) has entries
\(w_x l(x)\) for affine \(l\). Interpolation
gives the annihilations by comparison of top
coefficients, and evaluation on the distinct
labels gives the claimed codimensions. In
either pure read, response on a single scalar
label gives image dimension at most one,
regardless of its separate ordinary weights.

## 2. Literal twin difference and fold

Let \(i<j\) be the actual twins. A nonzero
anti-twin annihilator through grade \(g\)
gives \(f_t(i)=f_t(j)\) for every original
tree through \(g\). For \(g\ge9\), the actual
first lower and all three delayed actuator
responses are consequently equal there (take
the parents of the corresponding independent
inputs). The two copies' evaluated decoder
brackets are identical since their clocks
are identical. Their original unary difference
therefore says
\[
         (B_j-B_i) f_t=0
         \quad\text{for } |t|\le g-1 .
\]
Here \(\Delta=B_j-B_i\) is the difference
of **padded physical rows**. Strictness puts
zero at every column from \(j\) on, so in
each clock class it reads at most one row.
If \(\Delta=0\), the same clock and equal
\(V\)'s give equal \(U\)'s, and the original
old-block formula gives identical padded
old rows also. Redirect later taps to the
earlier copy and add their output weights.
This is a literal all-grade, strict fold
to eighteen rows, incompatible with the
[real floor](../erk12-eighteen-real-coverage-join/PROOF.md).
No conclusion of literal equality is drawn
just from equality through a finite grade.

## 3. First adjoint and terminal

The actual row \(d_0=\lambda B-\lambda T\)
kills through eleven, by the original
unary/leaf difference and the paid scalar
and pure tests. Its sums at the four
distinct labels, multiplied by \(K(x)\),
are a constant barycentric row, by the
three safe tests. If this constant is
nonzero, every **singleton** \(d_0\)
coefficient is nonzero. The lower products
are zero separately on all four labels by
the first four lower marks. Thus both lower
pure images are supported on at most the one
twin label, contrary to unweighted injectivity.

Otherwise \(d_0=0\) or \(d_0\) is pure anti-twin.
In the latter case \(\Delta\) kills through
ten, and its coefficients times \(K(x)\) are
an affine barycentric row on the four labels.
A nonzero affine numerator can vanish at at
most one label. The four original lower
marks force all lower responses off that
label to be zero, also at the twin by
their actual equality and the one-copy
support of \(\Delta\). Again unweighted
injectivity forbids this. If the affine
row is zero then \(\Delta=0\) and the fold
applies. Thus the only unfurled case is
\(\lambda B=\lambda T\).

The last physical row has nonzero ordinary
weight: a zero there permits literal
deletion in a strict tableau. Its first
canonical equation now forces clock \(1\).
There is a physical row with
\(\lambda_iT_i\ne0\), by the nonzero
reflected lower moment image. The true
second defect \(d_1=\lambda T B-\lambda
T^2/2\) kills through ten and vanishes at
the last physical row. It is nonzero:
at the latest row with \(\lambda_iT_i\ne0\),
all later rows in \(\lambda T B\) have
zero coefficient and its target
\(\lambda_iT_i^2/2\) is nonzero.

## 4. Second adjoint: terminal, live and zero aggregates

The two safe tests make \(K(x)\sum_{i:c_i=x}d_{1,i}
=w_x l(x)\) on the four labels, with \(l\) affine.
The four lower marks make every aggregated
lower product zero separately.

* **Unit twin.** The final copy is one of the
  twins. If all scalar aggregates were zero,
  the remaining twin coefficient would also
  be zero since its final partner is zero;
  all singleton coefficients would then
  vanish, contradicting \(d_1\ne0\).
  Otherwise the three nonunit labels are
  genuine singletons. A nonzero reflected
  lower image forces one of them to be a
  root of \(l\), since all other nonunit
  singleton lower responses are zero. At
  that root the **actual** \(d_1\) entry
  is zero, so each aggregated delayed
  product also vanishes there. The three
  delayed marks make those four delayed
  products a constant barycentric row,
  which must therefore be zero. Each
  delayed reflected image is supported at
  most at the same nonunit root, a
  contradiction. The unit twin is removed
  only from the reflected pure image,
  not from these four-label mark equations.

* **Nonunit twin, nonzero defect aggregate.**
  The terminal at \(1\) is singleton, so
  \(l(1)=0\) and the affine numerator is
  nonzero at each of the other three labels.
  The terminal has zero actual coefficient.
  The three delayed marks therefore make
  the three nonterminal delayed products
  zero separately. The two nonterminal
  singleton delayed responses are zero.
  Both delayed reflected images would
  be carried by the one twin label,
  a contradiction. This does **not**
  assert equality of the two actual
  twin responses.

* **Nonunit twin, zero defect aggregate.**
  The actual nonzero \(d_1\) is pure
  anti-twin. Now \(\Delta\) kills through
  nine and has support on at most one
  representative per each of the three
  nonterminal labels. With the one safe
  test its entries times \(K(x)\) are
  an affine barycentric row there.
  If nonzero, the three lower marks
  force every lower response off its
  possible root to vanish (using actual
  twin equality). Reflected lower
  visibility requires that root at a
  nonterminal label. The two delayed
  marks make the three delayed products
  a constant barycentric row, and the
  actual zero at the root forces that
  row to vanish. Both delayed reflected
  images are again carried by the same
  single label, contrary to injectivity.
  A zero barycentric row gives
  \(\Delta=0\), the literal fold.

In the latter two clauses, zero versus
nonzero refers to the scalar aggregates of
the **defect** \(d_1\); both clauses allow
either zero or nonzero ordinary aggregate
\(\lambda_i+\lambda_j\). No division by
an individual weight or ordinary aggregate
was used in any clause. The same applies
to the first adjoint. This covers every
chronology and output-mass pattern with
exactly one off-old twin, not two twins,
a triple, or a twin plus an old contact.

## Replay

The script checks the exact Jacobi guards
on the fixed physical anchor and the
interpolation identities independently of
the source arguments. It also counts both
chronological families without assuming
the twin is adjacent. Python 3, SymPy and
python-flint; point RK_RESEARCH_DIR at
the root of the published research folders
when replaying this folder out of tree.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
