# The literal rank-two unshared cluster straddles the nonzero contrast run

Work in characteristic zero or characteristic \(103\), under the
actual hypotheses and the remaining guard of the
[unshared rank-two cut](../erk16-width25-eighth-nine-literal-single-clock-graph-two-unshared-cut/README.md):
original strictly explicit width \(25\), ordinary order sixteen,
\(f_8=9,\ s=0,\ e_t\in E_8,\ \dim L_6=6\), exactly seven seed
labels, one live unshared extra clock and active rank-two graph
with five true contrasts. Use \(y=1-A\mathbf1,\ N=A^T\).
The cut earns \(m=14,\ h=3\), eight actual numerical \(yb\)-pools,
and two live sites \(M=\{m_-,m_+\}\) at reflected clock \(\xi\)
outside that grid, with original \(m_-<m_+\).
It earns the actual \(F_4\) column \(w_0\), the whole compensated
blind carrier \(\mathcal H\subseteq F_4\), and the true pair
\(Q=(Y-\xi)Q_0,\ P=YR\), with \(R\ne0\) and
\(Q_0=G L,\ R=\kappa G\). Here \(G\) is the monic product
on the three missing seed-only pool labels and \(L\) is affine.
The common actual read of \(w_0\) on \(M\) is \(w_M\ne0\),
and the two original output weights on \(M\) sum to zero.

Let \(i\) be the first true contrast with nonzero forward
clock, and \(j\) the last true contrast. Then
\[
                         m_-<i<j<m_+,
\]
with \(A_{i,m_-}\ne0\) and \(A_{m_+,j}\ne0\).
The first stage \(i\) has at least three distinct prior active
seed labels with nonzero tap sums; the last stage \(j\) has
at least six distinct later signed seed tap pools.
Moreover each missing seed fibre has nonzero summed
later-contrast transpose read, and at an internal missing
label both physical seed sites have a nonzero earlier
contrast read on the linear forward mask. In one-based
physical indices \(i\ge8,\ j\le17\).
These are necessary constraints, not a contradiction in
the last unshared chart or a change of the stage bound.

## 1. The two true reverse reads of the base quartic

The unshared cut already gives \(m_-<i\) and the nonzero
product
\((Q_0(\xi)-w_M)\sum_{k\in M,k<i} A_{ik}\).
Thus at the earlier side the single possible \(M\)-tap is
nonzero. To obtain the other side use the actual row
\(\ell_*=bw_0\in E_{11}^\perp\), since \(w_0\in F_4\).
For \(k=1,2\) the row \(N(Y^k\ell_*)\) annihilates \(E_8\)
(the \(k\) clock marks and one transpose use at most
three grades). Its actual offseed restriction is thus
on the line supported on \(M\), so its read at \(j\) is
zero.

Let \(a=y_j\). The true monomial primitive for
\(bY^k Q_0(y)\) at \(j\), \(k=1,2\), is paid by
\(L_6=dK[Y]_{\le5}(y)\) because the degree is at most
six and \(d_j=0\). At every original seed, \(bw_0\)
equals \(b Q_0(y)\). On \(M\) the difference is
\(b(Q_0(\xi)-w_M)\); on blind sites and the terminal
the factor \(Y^k\) kills any nonzero output weight.
There is no later true contrast and there are no
other live offseed rows. Consequently
\[
 b_j I_{0,a}(Y^kQ_0)
       =\xi^k(Q_0(\xi)-w_M)
                    \sum_{\substack{p\in M\\p>j}} b_p A_{pj}
                         \qquad(k=1,2).                       \tag{1}
\]
If this weighted later aggregate is zero, the two
right moments of \(Q_0=G L\) vanish. The \(245\)
two-right ranks of the
[missing-fibre scalar proof](../erk16-width25-fixed-grid-missing-fibre-ports/README.md)
exclude this. Thus \(m_+>j\), its single possible
tap is nonzero, and the earlier proof now gives
\(A_{i,m_-}\ne0\). The true origin may itself be a
zero-clock contrast before the run; the straddle
claim concerns the **nonzero** run.

## 2. Actual prior active and later signed seed taps

Compensate the actual blind values of \(w_0\)
by a column in \(\mathcal H\subseteq F_4\),
giving \(w^\circ\in F_4\) supported on the
physical active seeds and \(M\) only.
The origin and terminal reads are zero by
pure anchoring and the literal terminal.
It keeps the \(Q_0\) seed values and the common
\(w_M\) cluster value. Each of
\(A(Y^k w^\circ)\), \(k=0,1,2\), lies in
\(F_{5+k}\subseteq F_7\), so its actual read
at \(i\) is zero. Thus the weighted tap sums
from the original earlier active seed rows
and \(m_-\) annihilate powers zero through
two. The \(m_-\)-term is at the unshared
\(\xi\) and is nonzero from \(w_M A_{i,m_-}\ne0\).
Vandermonde therefore requires at least
three other distinct nonzero earlier
seed-label tap sums, all on active seed labels.

At the last true receiver \(j\), \(N\ell_*\) is
zero because its offseed read lies on the line
supported on \(M\). The only later \(M\)-term
is nonzero and there are no other offseed
\(\ell_*\) terms. On seed, since \(\xi\) is
unshared, the actual row is
\(d R(y)/(y-\xi)\). Thus the seven real
physical seed-tap pools
\[
               D_j(\alpha)=\sum_{\substack{p>j\\ y_p=\alpha}}
                                      A_{pj}d_p
\]
cannot all be zero. The original \(N(dY^k)\),
\(k=0,\ldots,4\), are in \(D_6\) and
vanish at \(j\), giving five vanishing
power moments of these pools. Hence at
least six distinct later seed labels have
nonzero \(D_j(\alpha)\). At least three
are active, since only three seed labels
are missing. The two directions distinguish
a weighted sum of individual prior taps
from the nonzero signed later seed-pool
tests; neither asserts that every
individual tap inside a pool is nonzero.

## 3. Missing seed fibres have actual paid contrast inputs

Let \(\beta\) be one of the three genuine missing
seed-only \(yb\)-pools. The original \(Q\) vanishes
there, and every \(F_7\) pure seed read also
vanishes there: it is \(Q_0\) times a polynomial
from the actual marked seed trace. Let \(\theta\)
be the real quintic compensated mask from the
unshared cut: \(q(c)\) minus its grade-five
pure lift and the compensated blind values.
It is supported only on true contrasts and
possibly terminal. With multiplier \(X\) its
scalar primitive correction is in \(F_7\).
Thus at **each** physical seed site with
\(\beta\ne1\), its actual forward read equals
\(I_{\beta,1}((1-Y)Q)\). The two earned outer
stops of the unshared cut on this same
\(Q=(Y-\xi)G L\) do not allow this third
left test to vanish, by the exact
missing-node scalar rank. The terminal
cannot contribute, and a possible zero-clock
origin is killed by \(X\). Hence the read
requires an actual earlier nonzero
contrast: both physical seed rows at
each internal missing label are strictly
later than \(i\).

For the right side, the original discrepancy
\(NV-b\,I_{0,y}(YQ)\) belongs to \(D_6\)
by the actual unmasked degree budgets.
Sum this equation over the two physical
seed rows at label \(\beta\). The original
signed \(d\)-pool is zero, so its genuine
summed transpose read is the nonzero
pooled \(b\)-weight there times
\(I_{0,\beta}(YQ)\).
The latter does not vanish: it is the
third, right, missing-node scalar test
in the same exact rank check, which also
includes \(\beta=1\).
Consequently some actual contrast must
be strictly later than at least one of
the two seed rows at each missing label.
In particular at most one physical seed
row per missing label can be later than
\(j\), and the six-label later tap count
requires later taps on at least two
missing labels. Each such missing label
has its other physical row before \(j\);
at an internal one that earlier row is
strictly between \(i\) and \(j\).

## 4. Literal stage indices

Here \(F_3\subseteq\mathcal H\): any actual
\(F_3\) nonzero first polynomial would be
\(Q_0S\), \(\deg S\le1\), but the shifted
row \((Y-\xi)bw\) of \(F_3\) annihilates
\(E_{11}\) and is seed-supported. Its
polynomial has degree at most two by the
three actual clock marks into \(E_8^\perp\),
contradicting the true cubic \(R S\) for
nonzero \(S\). The actual origin is not
one of the active seed sites, since its
pure \(w_0\)-read is zero.

The physical stages two and three are
both blind. A zero second clock would
duplicate the origin; the original width
could then be cropped with exact rooted
order, contradicting the
[existing width-25 floor](../erk16-arbitrary-ring-floor25/README.md).
The actual second-stage read of the
quadratic pure defect \(D=2Ac-c^2\)
is therefore \(-c_2^2\ne0\), forcing
that row into \(\mathcal H\)'s physical
blind support. If stage three had all
\(F_3\)-reads zero, then \((AD)_3=0\)
would give \(A_{32}=0\), and \(D_3=0\)
would give \(c_3=0\), again a literal
duplicate of the origin. Thus stage
three is also blind.

Strictly before \(i\) are the origin,
both these blind rows, \(m_-\), and
at least three active seed sites at
different numerical labels. They
are disjoint, giving \(i\ge8\).
Strictly after \(j\) are at least six
physical seed sites contributing the
distinct signed tap pools, \(m_+\),
and the terminal, so \(j\le17\).
No additional residual chronology
or width floor is claimed.
