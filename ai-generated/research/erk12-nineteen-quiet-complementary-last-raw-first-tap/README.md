# Four consecutive honest recipients cannot have a single late first tap

**Result.** In the real fixed literal quiet complementary rank-seventeen
chart, suppose the second and third positive honest stages are actual
**14 and 15**, with fourth and fifth at 16 and 17 as already proved.
If the only genuine rough read of the advanced honest \(p\)-indicator
\(AP\) is nonzero at actual13, this chart is impossible.
This also applies when there are further, earlier, **AP-silent** rough
rows. In particular it excludes the remaining tuple \((12,14,15)\)
from the [one-late-rough packet](../erk12-nineteen-quiet-complementary-one-late-rough/README.md).
Thus in this quiet complementary scope the first positive honest
must be physical **10 or 11**, not 12.
It does not yet exclude those two earlier first positions.

Work in the same strict re-anchored tableau, with actual physical
rows and the grade convention of the
[rough-outflow theorem](../erk12-nineteen-quiet-complementary-rough-outflow/README.md).
Write \(p\) for the first positive canonical honest clock,
\(\mathcal H=\{a,b,c,d\}\) for the four fixed positive honest clocks
at original indices \(14,15,16,17\), and \(i_z\) for the corresponding
index. The labels in \(\mathcal H\) are distinct but are not sorted
by numerical size. Actual 13 is rough in the stated hypothesis;
write \(\rho=c_{13}\). Its \(s_{13}\ne0\) and its numerical
separation from \(\mathcal H\) are earned in the
[packed-donors packet](../erk12-nineteen-quiet-complementary-packed-donors/README.md),
including the prior strictly early timing of a possible missed
fixed root. No restriction \(\rho\ne0,1\) is needed.

## 1. Three actual adjoint advances at the last rough column

Let \(D,F=XD,f=JF,G_p=D/(X-p)\) and \(U(z)=U_1(z)=(AP)_{i_z}\)
have their earlier meanings. Let \(H(X)=\prod_{z\in\mathcal H}(X-z)\),
so \(G_p=132H\).
The genuine \(AP\) has grade seven, hence its actual tests by
\(sP_2(C)\subset\operatorname{Ann}(E_7)\) yield the three zero pooled
moments of \(s\odot AP\).
The only non-honest contribution is at actual13 by hypothesis;
every earlier rough stage is allowed, but its actual \(AP\)-read
is zero. The earlier honest origin and \(p\) have strict zero
reads, and \(s_{18}=s_{19}=0\). Therefore the exact Cauchy row is
\[
        \frac{N(X)}{G_p(X)(X-\rho)},\qquad \deg N\le1.
\]
Write \(N=\xi n\), where \(\xi\ne0\), with \(n(X)=X-v\) for a
linear numerator, and \(n=1\) for a constant numerator.
A zero numerator is impossible by the four genuine nonzero honest
residues. For each \(z\in\mathcal H\),
\[
  \frac{s_{i_z}}{\xi}=\frac1{\beta_z},\qquad
  \beta_z=\frac{(z-\rho)G_p'(z)U(z)}{n(z)} .                     \tag{1}
\]
Every original denominator is nonzero, since \(U(z)\ne0\),
\(s_{i_z}\ne0\), the actual \(\rho\) is distinct from \(z\), and
\(N(z)\) gives the corresponding nonzero residue.
In the affine case this proves \(H(v)\ne0\) independently of
the later arithmetic.

For \(j=0,1,2\), each actual \(sC^j\) kills \(E_7\) by the
[exact fourth adjoint](../erk12-nineteen-uncoupled-nonzero-square-honest-timing/README.md).
Therefore \(sC^j A\) kills \(E_6\) and belongs to \(W=K+sP_3(C)\).
Its coefficient of \(h\) is zero: at actual18 one has
\((sC^jA)_{18}=0\) by strictness and \(s_{19}=0\), while
\(s_{18}=0,\ h_{18}\ne0\).
The unit zero \(s_{19}=0\) is the actual terminal read of the
[uncoupled ingress](../erk12-nineteen-aligned-five-seven-five-head-four-adjoint-uncoupled-rank-sixteen/README.md).
Thus each \(sC^j A\) is literally \(sV_j(C)\) for a scalar
\(V_j\in P_3\). These are genuine right advances at one higher
adjoint grade, not ordinary moments of \(AP\).

Write \(L_z(X)=H(X)/((X-z)H'(z))\) for the four-site scalar cardinal.
The four actual honest columns recover \(V_j\) by interpolation.
At any such column \(i_z\), its successors with potentially
nonzero \(s\)-read lie among the four actual 14–17 scores
(the additional honest18 and terminal19 have zero \(s\)-reads).
The same is true at the last rough column 13.
Consequently, with
\[
 B_k=\sum_{z\in\mathcal H}\beta_z A_{i_k,i_z}L_z(\rho)
                             -\frac{\xi}{s_{13}} A_{i_k,13},
\]
equality of the interpolated and actual \(V_j(\rho)\) gives
\[
                         \sum_{k\in\mathcal H}
                                    k^j B_k/\beta_k=0
                  \qquad (j=0,1,2).                            \tag{2}
\]
Indeed at either column first divide \(sC^jA\) by its actual
nonzero \(s\)-entry, then use (1). The strict zeros in
\(A_{i_k,i_z}\) are retained; no raw row or honest score is removed.

## 2. A genuine forward comparison cancels before elimination

For each \(k\in\mathcal H\), the actual normalized row difference
\(A_{i_k}/f(k)-A_{i_p}/f(p)\) has rough restriction \(sP_{p,k}(C)\)
with \(P_{p,k}\in P_3\), because it kills \(F_6\) from the exact
honest \(F_7\)-trace. On original column 13 it follows that
\[
              \frac{\xi}{s_{13}}A_{i_k,13}=f(k)\xi P_{p,k}(\rho).
\]
The earlier row \(i_p\) is strict zero there.
For any \(z\in\mathcal H\), whether earlier or later than \(k\),
subtract the genuine \(sP_{p,k}(C)\) adjoint and test its
honestly supported difference on the true grade-six scalar
cardinal \(\Lambda_z(c)\). Its actual honest values are the
indicator of the \(z\)-fibre, and an additional physical18
term is zero by strictness and the chosen gauge. The common
honest seventh-grade \(f(c)\)-error cancels in the normalized
difference, giving
\[
 \beta_z A_{i_k,i_z}
    =f(k)\left(\xi P_{p,k}(z)
                     +\beta_z K_{p,k}(z)/F'(z)\right),\qquad
 K_{p,k}(z)=\frac{J[F/(X-z)](k)}{f(k)}
                  -\frac{J[F/(X-z)](p)}{f(p)} .
\]
This is the same full scalar-cardinal argument as for the
earlier genuine donor in the one-late-rough packet. It uses
only a true grade-six bush, not an isolated actual axis at
an unpaid grade.

Substituting in \(B_k\) cancels the full unknown polynomial
\(P_{p,k}\) by four-point interpolation. Since
\(F'(z)=z(z-p)G_p'(z)\) and
\((z-\rho)L_z(\rho)=-H(\rho)/H'(z)\), this yields
\[
 \frac{B_k}{H(\rho)}
       =-f(k)\sum_{z\in\mathcal H}
                             \frac{\mathcal C_k(z)}{n(z) H'(z)},
 \qquad
 \mathcal C_k(z)=\frac{U(z)K_{p,k}(z)}{z(z-p)} .                  \tag{3}
\]
This use of \(H(\rho)\ne0\) is independent of \(\rho=0,1\).
Let \(I_k\in P_3\) interpolate these **four** fixed values
\(\mathcal C_k(z)\) on \(\mathcal H\). This is not the earlier
\(C_b\) interpolant with only three prescribed values and a
shared cubic leader.

The three actual moments (2) put \(B_k/\beta_k\) on the
four-site barycentric line: \(H'(k)B_k/\beta_k\) is a common
scalar for all \(k\). This also includes the zero row.
Using (1), \(G_p'=132H'\), and (3), the four numbers
\[
 \frac{f(k)n(k)}{U(k)}\sum_{z\in\mathcal H}
                             \frac{\mathcal C_k(z)}{n(z)H'(z)}
\]
are therefore proportional to \(k-\rho\).
If \(n(X)=X-v\), the sum in this display is
\(-I_k(v)/H(v)\) by the actual Lagrange formula.
Thus the four values of
\[
                       D_k(v)=\frac{f(k)}{U(k)}(v-k)I_k(v)
\]
must be affine as a function of \(k\).
If \(n=1\), the same proportionality applies instead to the
four numbers \((f(k)/U(k))[X^3]I_k\), precisely the degree-four
coefficient of \(D_k(X)\). Both cases are covered without
discarding a top-coefficient drop of \(N\).

## 3. Two fixed quartics and their leading coefficients

Choose any ordered pair \(\alpha,\beta\) of distinct sites
of \(\mathcal H\), and take the two other sites \(k\).
Define the two actual degree-at-most-four polynomials
\[
   \mathcal E_k=(\beta-\alpha)D_k
                   -(k-\alpha)D_\beta+(k-\beta)D_\alpha .
\]
For a linear numerator the preceding affineness says that a
single real \(v\) is a common root of these fixed quartics.
For constant \(N\), both quartic leading coefficient reads
must vanish.

The finite [replay](replay.py) verifies nonzero quartic leaders
and a nonzero padded \(8\times8\) Sylvester determinant at
every fixed orientation at each of three complete split primes.
The ten leader and five determinant products respectively are
\(150,45\) modulo 181, \(147,22\) modulo 479,
and \(459,141\) modulo 1021.
It suffices to use one ordering of the four complementary
sites per residue \(p\): affineness of the whole four-site table
is equivalent to the pair of tests in every choice of the two
base sites. No assumption relates numerical root order to
actual chronological order.
The monic \(D/132\) has separate simple residues at all three
primes, and every original denominator used in these fixed
coefficients is a tested unit. Thus the residues certify the
nonzero leaders and Sylvester determinant in the original
coefficient field. A common real root even outside that field
would give a nonzero evaluation vector in the kernel of the
padded matrix, impossible. The candidate \(\rho\) and \(v\)
were not reduced modulo a prime.

If the first positive honest were physical12, the prior
[one-late-rough cut](../erk12-nineteen-quiet-complementary-one-late-rough/README.md)
forces second and third at 14,15 and the actual rough tap
\(A_{13,12}\ne0\). Physical13 is then the only rough row after
that first honest, so all hypotheses just proved apply.
The general argument also applies when physical13 is the only
nonzero rough \(AP\)-read but earlier actual rough rows are
present. This is a written exact exclusion with scalar replay,
not a full width-nineteen or native tableau lower bound.
