# Two old-only affine auxiliaries can be shortened at order twelve

Use the literal [rational nine-row dense-five bank](../erk12-f9-two-independent-sixth-means).
Consider either of its actual rough pairs: physical rows 4 and 5
at clock \(2/5\), or rows 6 and 7 at \(1/3\). Two zero-output
auxiliaries at the respective affine chord parameters \(-1,2\)
are proposed after the old rows and before eight new scalar rows.
The two old pair members are at chord parameters 0 and 1.
This note proves that, if a tableau in the stated chart has
order twelve, one auxiliary can be removed without changing
any of its rooted elementary weights through order twelve.
Consequently this 19-row chart is excluded over the reals by
the [established 18-row exclusion](../erk12-eighteen-real-coverage-join/PROOF.md).

The chart retains the original nine old rows and their decoder
\(D\). Both auxiliary incoming rows are old-only convex or signed
affine combinations of the chosen two old incoming rows;
no auxiliary feeds another or receives a scalar tap.
For the eight new strict scalar rows let \(B\) be their actual
strict lower triangular block, and let \(E_X\) and \(I_X\) be
evaluation and integration from zero at their eight clocks.
Their ordinary incoming attachment is \((I_X-BE_X)D\) on
the old columns. The only further attachment is the sum of
two actual chord readouts with arbitrary scalar tap columns
\(s,t\). Original old and scalar output weights are arbitrary;
both auxiliary output weights are zero. No sign or mesh
assumption on the scalar clocks or weights is used.

## The two original rooted sources

For any rooted tree \(u\) with ordinary Butcher weight vector
\(\Phi_u\), the actual chord evaluation \(q_u(\theta)\) is
the value at the stage with incoming row
\((1-\theta)A_{\rm left}+\theta A_{\rm right}\):
\[
 q_u(\theta)\coloneqq
 \prod_{v\text{ child of }u}
  \big((1-\theta)A_{\rm left}+\theta A_{\rm right}\big)\Phi_{v,F}.
 \tag{1}
\]
The old pair clock is equal. The original two incoming rows
agree on all actual source trees through size two and differ
on a genuine source of size three. Thus a term of chord
degree \(k\) requires \(k\) children of size at least three,
and first can occur at size \(3k+1\). In particular the degree
is at most three through size twelve. The two extra readouts
\(\eta_2(u),\eta_3(u)\) are the second and third coefficients
in powers of \(\theta-g\) in (1), for \(g=1/3,-5/24\) on the
respective pair. They really are fixed linear combinations
of the four stage values at \(0,1,-1,2\).

Call a root eligible when all its children have size at most
five. In both original tree catalogues, the exact ranks of the
eligible rows \((\Phi_{u,F},\eta_2(u),\eta_3(u))\), adding the
last two columns successively, are
\[
\begin{array}{c|rrr|r}
 |u|&\Phi_F & \Phi_F,\eta_2 & \Phi_F,\eta_2,\eta_3&
     \text{number of true roots}\\ \hline
 7&7&7&7&28\\
 8&7&8&8&47\\
 10&7&8&9&142 .
\end{array}
\tag{2}
\]
In particular there is a rational combination \(v_8\) of the
size-eight roots with old vector zero and
\((\eta_2,\eta_3)=(1,0)\). There is a rational combination
\(v_{10}\) of the size-ten roots with old vector zero and
\((\eta_2,\eta_3)=(0,1)\).
The replay explicitly solves and substitutes both isolators.
The size-seven quadratic column is dependent, so the proof
does not use an unavailable size-seven isolator.

The scalar vector of every eligible root \(u\) is exactly
\((|u|/u!)X^{|u|-1}\) on its eight clocks: the original
dense-five decoder and chronological cancellation give
the true \(A\Phi_v\) on every child of size at most five.
The chord coefficients vanish on all those child inputs.
The actual old horizon row at clock one is also truthful
on every eligible root because it is exactly \(I_1D\).
Hence the nominal derivative coefficient sums of \(v_8\)
and \(v_{10}\) are zero, read at this original old horizon.
Their actual eight scalar vectors are therefore zero as
well. Their auxiliary stage values need not vanish.

## Exact order forces the two readout channels to be invisible

The unary parent of \(v_8\) (take the parent of each term of
the combination) has zero old **and auxiliary** stage vectors:
all their incoming rows depend only on the zero old vector.
Its scalar vector is precisely \(s\) by the literal chart.
The parent of \(v_{10}\) has the same properties and scalar
vector \(t\). Further unary parents and leaf attachments
at the root act on a scalar-only vector by \(B\) and
\(C=\operatorname{diag}(X)\), respectively. These operations
keep its old and auxiliary vectors zero. The associated
exact elementary weight target remains zero under either
operation: at a fixed common size the tree factorial is
multiplied by a common factor.

Write \(\lambda\) for the actual scalar output row. If all
the literal elementary weights through twelve are correct,
this proves
\[
   \lambda W s=0\quad (|W|\le3),\qquad
   \lambda W t=0\quad (|W|\le1),
   \qquad W\text{ any word in }B,C .
\tag{3}
\]
The first unary parents have sizes nine and eleven,
respectively. Equation (3) does not assert that the
quadratic channel is invisible at its very first onset,
which is size seven before adding the parent.

Delete the \(\theta=2\) auxiliary. Replace the two readouts
in each scalar row by the single quadratic divided
difference
\[
 d_2(q)\coloneqq
      \frac{q(-1)-2q(0)+q(1)}2
      =\eta_2(q)-3g\eta_3(q),
 \tag{4}
\]
paid with column \(s\). This is a strict real 18-row
tableau: all three sources in (4) precede each scalar
row, the retained \(-1\) row is unchanged, and its
scalar clocks stay the same since (4) kills constants.
The original old and scalar output rows are unchanged.
There is no interpolation at a coinciding or limiting
node.

For an original incoming child \(u\), the direct
change from this replacement is
\((-3g s-t)\eta_3(u)\), where \(\eta_3(u)\) depends
only on the original old rows. This first appears
at size ten in the input, hence size eleven in
the changed stage profile. Through size twelve
a root can contain only one changed child read.
At size eleven the sole possible change is the
direct vector just displayed. At size twelve,
the only added possibilities are its product with
one leaf, its unary propagation, or a new direct
size-eleven child read. Their output differences
are therefore combinations of the identity, \(B\),
and \(C\) applied to \(-3g s-t\), all zero by (3).
No estimate or tolerance is used. The shortened
tableau has every original elementary weight
through size twelve, proving the claimed obstruction.

This theorem covers only these two old-only chord
auxiliaries and their specified readouts. It does
not address auxiliaries with truly receiving rows,
with nonzero output weights, two different chords,
or arbitrary 19-stage methods.

From this directory, using standard Python 3:

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

Set `RK_RESEARCH_DIR` to the canonical `ai-generated/research`
directory when replaying out of tree. The packet contains
a written argument and two original exact rooted-tree
checks, not a native Lean proof.
