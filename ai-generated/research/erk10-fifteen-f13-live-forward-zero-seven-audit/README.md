# A live high forward-zero row alongside seven nonzero high labels

This is an independent exact constructive audit of the
[pure five-opening decoder](../erk10-five-opening-nonsplit-kernel/README.md)
over \(\mathbb F_{13}\). Use ten high rows, exactly one
physical high \(x=0\) row, seven distinct **nonzero** high
clock labels, live physical high scores, and the unique
endpoint \(x=1\) first in reverse. There is no continuation.
The prior [seven-visible structural proof](../erk10-five-opening-zero-high-seven/README.md)
already treats this one-zero, unique-endpoint chart over
paid fields without live-score guards. Here the new
deliverable is a direct exact constructive decoder and
the reusable kernel-checked cofactor spans, not a stronger
stage endpoint or any unrestricted \(\mathbb F_{13}\) bound.

## The zero-clock row remains a real donor

Use \(y=1-x\), \(Y=\operatorname{diag}(\mathbf y)\),
and \(K=B^T\) in reverse. Every weight is a unit, so
normalize \(L=\operatorname{diag}(\mathbf w)^{-1}
K\operatorname{diag}(\mathbf w)\).
The high \(x=0\) row has reverse \(y=1\). Its normalized
positive nominal entries are 1, not zero, and its
defect ratios may be nonzero. It is retained in all
actual predecessor matrices. It has coefficient zero
only in **output** tests by strictly positive powers
of \(x\). A separate true zero physical score is not
assumed or introduced.

The old origin and high zero share one scalar site.
The nine exact meshes are those of the previous
[seven-label support census](../erk10-fifteen-f13-seven-and-endpoints/README.md).
There are six ordinary nonendpoint visible labels and
two repeated physical slots among them. A visible
zero-mass pool must repeat, but both of its physical
weights may be nonzero. This possibility is kept in
every prefix and split solve.

## Paid structure of the first four grades

The [short-word plateau theorem](../erk10-five-opening-plateau-endpoint/README.md)
gives \(K\mathbf w=Y\mathbf w\) and
\(\dim D_4\le3\). The first reverse endpoint has all
positive defects actually zero. The six positive
grade-three probes therefore kill all six ordinary
visible aggregates; the high \(y=1\) component remains
unrestricted. A silent invariant plateau is impossible.
With \(\mathbf u=K(Y\mathbf w)-Y^2\mathbf w/2\)
we have \(D_2=\langle\mathbf u\rangle\),
\(\dim D_3=2,\dim D_4=3\); triangular inversion off
\(y=0\) gives \(\mathbf u\ne0\). Grade four has
only five positive probes, hence its visible aggregate
is a multiple of the true one-line cofactor
\[
       \gamma_y=\frac{1}{(1-y)\prod_{\substack{z\text{ ordinary}\\z\ne y}}(y-z)}.
\]
The high zero is not one of these six factors.

* If \(\mathbf u\) has one supported label, the
  earlier true contact proof gives \(\mathbf v=K\mathbf u\)
  as the second grade-three basis direction. The true
  first active ordinate \(a\) and first nonzero
  \(\mathbf v\) ordinate \(b\) may be hidden or
  visible, and \(a=b\) is included when the label
  repeats. All earlier ordinary rows are at \(a\)
  with the original ratio \(q_a=-a^2/2\).
  With the same calibrated \(\tilde{\boldsymbol G}\),
  \(\tilde{\boldsymbol J}\) and \(K\mathbf v\)
  identities as in the
  [one-active decoder](../erk10-fifteen-f13-seven-and-endpoints/README.md),
  the new grade-four direction \(\mathbf r\) is
  obtained at the first genuine nonzero corrected
  read. If it leaks, the marking coefficient
  \(\epsilon\) in \(Y\mathbf v=b\mathbf v+
  \epsilon \mathbf r\) is zero, because \(Y\mathbf v\)
  still has pure visible aggregates.
* If \(\mathbf u\) has two supported labels,
  \(D_3=\langle\mathbf u,Y\mathbf u\rangle\).
  The first \(a,b\) anchor both affine grade-three
  multipliers and the old components of the two actual
  grade-four reads. Their one residual line is again
  normalized at its first true nonzero read.
  A visible singleton can have a genuine \(r\) in
  the leaking case. The hidden singleton can have an
  \(r\) even in the visibly pure case.
* If three labels support \(\mathbf u\), they
  are necessarily the hidden row and two visible
  pairs, by the two-slot budget. Then \(D_4\) is pure
  with actual basis \(\mathbf u,Y\mathbf u,
  Y^2\mathbf u\). The first three distinct
  ordinary shapes are those active labels. An
  identical earlier active ratio is retained when
  the corresponding visible pair has zero mass.
  This changes the physical chronology and is never
  replaced by a claim that two tableau rows are equal.

Before the second anchor, leading repeated \(a\) copies
are allowed. Completion of a visible active pool with
all those original ratios is impossible when its mass
is live, or when the grade-four line already needs a
nonzero aggregate there. Thus it is retained precisely
where the prefix equations permit it. The hidden row,
if it is \(a=1\), has no counterpart constraint.
Complete visible pools are tested with the true mass,
both paid D3 aggregates and the actual D4 cofactor
for the same physical score split. No conditions are
imposed on the hidden row's own aggregate.

## Universal two-dimensional grade-five contact span

The genuinely new terminal reads are
\[
    LY^4\boldsymbol1-Y^5\boldsymbol1/5,\qquad L\mathbf r ,
\]
where the second row uses score-divided \(\mathbf r\)
and in the three-active case \(\mathbf r=Y^2\boldsymbol q\).
Both belong to grade five after multiplying by the physical
scores. They vanish at the first reverse endpoint. On the
six ordinary visible labels the four positive probe equations
cut out **two** cofactor dimensions, represented by
\(\gamma_y\) and \(y\gamma_y\).
Indeed Lagrange interpolation at six nodes makes
\(\sum p(y)/\prod_{z\ne y}(y-z)=0\) for all degrees at
most four, exactly the required positive powers after dividing
out \(1-y\). The four probe columns on any four distinct
ordinary labels have an invertible shifted Vandermonde minor,
so these two independent vectors span the annihilator.
The analogous five-probe nullspace is the single line above.

The portable native file verifies these necessary spans at
every mesh by explicit residue elimination: for arbitrary
six integer coordinates with the four (or five) required
remainders zero, the first four (or five) coordinates
are forced linear functions of the last two (or one),
with the cofactor interpolation coefficients. Divisibility
combinations and the exact integer coefficient identities
are checked in the kernel, not by evaluating a sample of
vectors. The physical interpretation and word-to-grade proof
remain mathematical.

The finite solver tracks both affine grade-five cofactor
polynomials simultaneously. For every completed pool and
every actual live score split, solve the grade-four ratio
for its common \(\lambda\), then form the attainable pair
of readouts in the full affine row space.
The bit mask is an exact encoding of the four free
polynomial coefficients over \(\mathbb F_{13}\), not
an approximation. It intersects the possible tuples
for that **same** \(\lambda\), not independently chosen
masses for different contacts. Its output probes omit
the hidden value at \(x=0\), while all earlier hidden
source taps are retained in each actual dot product.
Open pools impose no unproved conditions.

## Replay and exact result

With one active label, 36 strata reach at most row six,
with 132 completed six-row prefixes across all meshes.
With two active labels, 36 strata reach at most row five.
The nine three-active strata reach at most row six,
with 1,771 such prefixes. No prefix gets to ten rows.
The optional terminal builder would solve the true
grade-five and forward cubic equations and recheck all
1,205 rooted conditions before comparing an order-eleven
failure. No F13 or integral 13-adic witness results.

Use the earlier zero-score-singleton and seven-label
packets on PYTHONPATH:

    export PYTHONPATH=../erk10-fifteen-f13-zero-score-singleton:../erk10-fifteen-f13-seven-and-endpoints
    python3 -B livezero7_one.py
    python3 -B livezero7_two.py
    python3 -B livezero7_three.py
    python3 -B emit_span.py
    lean --threads=1 ERK10SevenVisibleContactResidues.lean
    sha256sum -c sources.sha256

The exact finite replays and residue-scalar theorems do not
assert an end-to-end native HasOrder exclusion.
