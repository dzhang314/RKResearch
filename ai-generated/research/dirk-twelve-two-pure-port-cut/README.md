# Two distinct nonzero clean size-six ports need four physical dirty rows

Let \(A\) be any lower-triangular matrix over a field \(K\) in which
\(2,3,5\) are nonzero. Put \(\mathbf{c}=A\mathbf1\). With the stage
weight convention, the actual rooted vectors are
\[
 \mathbf{\Phi}_\bullet=\mathbf1,\qquad
 \mathbf{\Phi}_{[t_1,\ldots,t_k]}=
 \bigodot_j A\mathbf{\Phi}_{t_j}.
\]
For a scalar polynomial \(P\) of degree at most four, write
\(J_z(P)=\int_0^z P\) for the algebraic primitive with constant term
zero. Let \(E_q\) denote the span of the genuine rooted residuals
\[
 \mathbf{\Phi}_t-\frac{|t|}{t!}\mathbf{c}^{|t|-1},\qquad 1\le|t|\le q,
\]
where \(t!\) is the product of the rooted subtree sizes. Here only
\(q\le6\) is used. Call a physical row **clean** if its coordinate
vanishes on \(E_6\), and **dirty** otherwise. This is stronger than
scalar moments alone and does not assume an earlier output order,
nonzero diagonals, distinct chronological clocks, or positivity.

**Claim.** If there are clean rows at two distinct nonzero clocks,
there are at least four dirty physical rows. In particular an
anchored nine-row DIRK prefix cannot supply six distinct physical
size-six-clean clocks. The claim does not exclude a dense decoder
using linear combinations of dirty physical stages.

## The rooted rank-one obstruction

In any causal prefix containing a clean row at a nonzero clock,
\(\dim E_5\ge2\). Indeed define
\(\mathbf{d}=A\mathbf{c}-\mathbf{c}^2/2\),
\(\mathbf{g}=A\mathbf{c}^2-\mathbf{c}^3/3\), and \(C=\operatorname{diag}\mathbf{c}\).
The vectors \(\mathbf{d},\mathbf{g},C\mathbf{d},A\mathbf{d},C\mathbf{g},A\mathbf{g}\)
are in \(E_5\): the first two subtract the appropriate matching bush,
while attaching a leaf at the same root or adding a unary root to a
zero-profile combination gives precisely \(C\) or \(A\) applied to
that combination. All resulting grades are at most five.

Let \(\delta\) be the first nonzero physical clock. Earlier clocks
are zero, so the diagonal alone supplies its actions on
\(\mathbf{c},\mathbf{c}^2\). Their two cubic and quadratic primitive
equalities cannot hold simultaneously at \(\delta\ne0\). If the
residual rank is one, take its carrier \(\mathbf{v}=\mathbf{d}\) when
\(\mathbf{d}\ne0\) and \(\mathbf{v}=\mathbf{g}\) otherwise. Its value
at the first nonzero row is nonzero, since the two defects would
otherwise both be zero. Then \(C\mathbf{v}=\delta\mathbf{v}\) and
\(A\mathbf{v}\) is a scalar multiple of \(\mathbf{v}\).
Before the next distinct nonzero clock, at a row \(i\) with clock
\(\delta\), let \(s_i\) be its total taps to the clock \(\delta\),
including the diagonal. Then
\[
 d_i=\delta s_i-\delta^2/2,\quad
 g_i=\delta^2 s_i-\delta^3/3=\delta d_i+\delta^3/6 .
\]
If \(\mathbf{d}\ne0\), proportionality \(\mathbf{g}=\lambda\mathbf{d}\)
forces \((\lambda-\delta)d_i=\delta^3/6\). If \(\mathbf{d}=0\),
\(g_i=\delta^3/6\) instead. In either case the carrier values at
all such rows are the same nonzero scalar. They are zero at rows
with different clocks by the eigenvector equation. Thus there is
no clean row at clock \(\delta\) before a second nonzero clock. If
that second clock \(v\) occurs, \(\mathbf{v}_i=(A\mathbf{v})_i=0\)
there. Hence its total taps into \(\delta\) are zero. By chronology
the scalar actions on the first two powers now again rely only on
its own diagonal, impossible with \(d_i=g_i=0\) at \(v\). This
contradicts the existence of a nonzero clean row in either case.

## The literal cut between the two clean clocks

Assume at most three dirty rows in the whole prefix. Let \(i\) be
the first clean row at a nonzero clock \(z\). Cleanliness of that
row implies its action on every residual in \(E_5\) vanishes, because
adding the unary root is still a paid size-six identity. The action
on the matching bush vectors gives \(J_z(P)\) for every \(P\) of
degree at most four. Both statements hold in the actual causal
prefix ending at the row, not just in a surrogate moment matrix.

The restriction of row \(i\) to the dirty predecessor coordinates
is nonzero. Otherwise the row, including its diagonal, only sees
predecessor clocks zero and its own clock \(z\). Its action would
annihilate \(X(X-z)\), but \(J_z(X(X-z))=-z^3/6\ne0\). On that
dirty set the true \(E_5\) rank is at least two by the preceding
proof. It has a nonzero annihilator, so there are exactly three
dirty predecessors, the rank on them is exactly two, and their
annihilator is one-dimensional. Appending clean rows cannot reduce
this existing rank or remove these existing constraints.

Let \(j\) be the first clean row at a clock \(w\ne0,z\). Its
restriction to the same three dirty predecessors is proportional
to that of \(i\): both annihilate the actual earlier rank-two
residuals (restriction at the same dirty coordinates is unchanged
by lower triangularity). All other earlier clocks are \(0,z\),
including any number of repeats. Consequently, on polynomials
vanishing at \(0,z,w\), its full action must equal the same scalar
multiple of \(J_z\). But for \(P=X(X-z)(X-w)\), the resulting
proportionality on \(P,XP\) is contradicted by
\[
 J_w(P)J_z(XP)-J_w(XP)J_z(P)=z^3w^3(w-z)^3/120\ne0.
\]
Both reads have degree at most four. Sixty times their primitives
are explicit integer polynomials, and the cleared determinant has
right side \(30z^3w^3(w-z)^3\). Thus no invertibility assumption
on tableau diagonals or unrelated gaps is used.

## Ring transfer and native scope

The conclusion holds over an integral domain inverting \(5!\), by
passing to its fraction field. More generally, over a commutative
ring inverting \(5!\), it holds whenever the product \(zw(w-z)\)
is not nilpotent: choose a prime not containing the product, then
pass to the fraction field of the residue domain. The claimed
clean identities survive and the number of dirty rows cannot
increase. In particular this applies if the three factors are
units in a nonzero target ring. Distinct nonzero nonunits alone in
an arbitrary ring are not asserted sufficient.

`DIRK12TwoPurePortCutCore.lean` kernel-checks the denominator-free
pure-cut determinant, same-clock first-defect identity, and
endpoint read in the core generic `Lean.Grind.CommRing` class on
4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The actual rooted-span,
field-rank and physical chronology argument above is separate.
