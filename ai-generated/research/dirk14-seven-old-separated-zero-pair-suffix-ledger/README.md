# Exact causal suffix ledger for the separated-pair order-twelve chart

This gives a complete conditional raw solve and explicit original
order-twelve criterion in the retained chart, after the
[narrow genuine last-four contacts](../dirk14-seven-old-separated-zero-pair-narrow-direct/README.md).
No common scalar solution of the whole criterion is asserted.
There is no new unconditional order or upper bound.

## Original chart and input targets

Keep the same seven old literal rows and their degree-four
decoder \(D\), with only the endpoint old output weights,
and the same three restores. Raw order is two zero-weight
raw zero helpers (forward clocks \(1/5,2/5\)), the early
live proper pair member, nine individually live distinct
ordinary proper rows, and the opposite terminal pair member.
Their actual weights are \(+\rho,-\rho\), \(\rho\ne0\).
Write \(X=1-c,\ U=2X-1\), and let \(x\) be the pair's common
reverse \(X\), distinct from the ordinary clocks. Require
the signed scalar rule through degree thirteen and the
live three-restore pivot. Causal order is not numeric clock order.

Define the original raw vectors
\[
 D_j=N^\top(wX^j)-wX^{j+1}/(j+1),\quad
 d=D_1,\quad h=N^\top d,\quad g=N^\top h,\quad k=N^\top(Xh).
\]
Keep actual \(D_0=0\), local \(d_i=w_i x^2/2\) on the
two co-site rows and zero elsewhere, and the retained
\(D_1,\ldots,D_6\perp Z_7\).
The [padded rank proof](../dirk14-seven-old-separated-zero-pair-second-radius-padded-cap/README.md)
binds the uniform actual \(Z_7\) and shallow \(Z_8\)
spaces for this same old bank and two zero helpers.
For \(B=c(c-1)\) they are \(\operatorname{ev}(BP_4)\)
or \(\operatorname{ev}(BP_5)\) plus the two helper units.

In the real rank-two chronology of the
[cofactor proofs](../dirk14-seven-old-separated-zero-pair-radius-cofactor/README.md),
order twelve necessarily gives a quadratic pooled cofactor
\(R_h\) and the original ties
\[
 D_2=\lambda h+\eta_2d,\quad
 D_3=L_3(X)h+\eta_3d,\quad
 g=L_g(X)h+\eta_gd,\qquad D_4,D_5,D_6,k\perp Z_7 .
\]
Here \(L_3,L_g\) are affine. These ties follow from the
actual order-twelve one-leaf/unary placements and the same
two rank-two chronological functionals, not an assumption
that independently assigned feature vectors are actual.
The final row fixes \(D_{j,f}=w_f jx^{j+1}/(j+1)\),
\(h_f=x d_f,\ g_f=xh_f,\ k_f=x^2h_f\).
This determines the co-site splitting constants.

The executable takes a geometry and a candidate true
quadratic \(R_h\), not a raw solution. With \(L\) the hull
of all ten distinct proper labels, counting the pair once,
the pooled value at \(U\) is \(R_h(U)/[(U^2-1)L'(U)]\).
Subtract the known terminal value from the pair pool and
give both helpers zero. The regular last-two ratio guards
are \(H_y,H_z\ne0\), where \(H_i=h_i/w_i\) on ordinary
rows. No operation divides by a zero helper weight.

## Last five: the rank is forced, not presumed

In an ordinary column \(j\) use \(\mu_i=w_iN_{ij}/w_j\).
Actual \(h\) forces the terminal tap
\(\mu_f=2H_j/x^2\), and \(H_f=x^3/2\).
On the reachable ordinary rows the required data are
\[
 m_\ell=X_j^{\ell+1}/(\ell+1)+D_{\ell,j}/w_j-x^\ell\mu_f,
 \quad b_g=g_j/w_j-H_f\mu_f,\quad b_k=k_j/w_j-xH_f\mu_f.
\]
The last two ordinary columns' small Vandermonde powers
pay \(D_0,d,D_2\) and determine \(L_3,L_g\) from their real
ratios. Here \(y,z\) are the last and penultimate ordinary
reverse clocks and \(\lambda=2(3x-y)(x-y)/(3x^2)\).
The third and fourth columns have their first three or
four moment pivots, so their extra genuine \(D_3,g\)
contacts are checked in the original units.

The fifth-last column has five reachable ordinary sites.
Its \(D_0,\ldots,D_3,g\) system has rows
\(1,X,X^2,X^3,H\). Its determinant is a scalar
Vandermonde times the fourth divided difference of actual
\(H\). If this vanishes, a cubic \(P\) agrees with \(H\)
on all five sites. For each of their original columns the
true power moments then give
\[
 g_j/w_j=JP(X_j)+
 \left(\lambda[T^2]P+L_3(X_j)[T^3]P+
             2(H_f-P(x))/x^2\right)H_j .
\]
Here \(JP(t)=\int_0^t P\). The last term is the true
terminal tap correction; all ordinary \(d_j=0\).
Thus \(g_j/w_j=L_g(X_j)H_j\) implies that
\(JP-\ell P\), for affine \(\ell\), has five distinct
zeros. Its degree is at most four, so it is identically
zero. Since \(H_y\ne0\), comparison of the lowest
coefficient shows that \(\ell\) has zero constant term;
the other comparisons then force \(P\) to be a single
monomial \(aX^r\) with \(r=0,1,2,3\).
This argument does not divide by \(H\) at any of the
other three sites.

The true last two moments give
\(H_z/H_y=s^2(3-s)/(3s-1)\), \(s=z/y>0\).
For a monomial of degree \(0,1,2,3\) the four
cross-multiplied equations respectively have factors
\((s-1)^3,\ s(s^2-1),\ 4s^2(s-1),\ 3s^2(s^2-1)\).
Their only positive root is the impossible \(s=1\).
Thus rank five is necessary for any completion, and
every larger suffix inherits that rank for these five
rows. The fifth column is solved uniquely.

The actual values of \(D_4,D_5,D_6,k\) in those five
columns now interpolate **forced** pooled cofactors of
degree at most four, because each must kill \(Z_7\).
Fill both helper entries by zero and the pair by its
pool less the already known terminal value. All four
higher target vectors are therefore completely forced
before solving any of the other ordinary columns.

## The first extra column conditions, with every rank stratum

Once the terminal tap has been removed, test the
remaining four ordinary columns independently:

| Reachable ordinary count | Exact solve and remaining checks |
| --- | --- |
| 6 | Solve powers 0–5 uniquely; check power 6, \(H\mu=b_g\) and \(XH\mu=b_k\). |
| 7 | Solve powers 0–6 uniquely; check the two actual actions. |
| 8 | Solve powers 0–6 with one free power-null direction; both actual actions must agree on it. |
| 9 | Solve powers 0–6 with two free power-null directions; test the original two-action system. |

The first extra \(D_6\) condition is
\(m_6+\sum_{\ell=0}^5 p_\ell m_\ell=0\), with
\(T^6+\sum p_\ell T^\ell\) the actual ordinary node
hull of that column. The two action residuals use the
same power solution. For \(m=8\) use the power-null
vector \(1/L_m'(X_i)\) (ordinary suffix hull).
With actual action column \((a,b)\ne0\), the test
is \(a\,r_k=b\,r_g\) after the particular
power solution. If it is zero test both original
residuals. For \(m=9\) add \(X_i/L_m'(X_i)\) to
the null basis. The actual action matrix is
\[
 \begin{pmatrix}a_0&a_1\\a_1&a_2\end{pmatrix},
 \qquad a_j=\sum_i H_i X_i^j/L_m'(X_i).
\]
An exact rank 0, 1 or 2 solve tests the original
residuals. No nonzero assumption is made on either
remaining determinant. On the live ranks there are
six residual equations (3+2+1), **not** a claim that
they are six algebraically independent scalar conditions.

## Unique restore and actual conservation through the first three columns

All active rows can now solve their own first three
literal entries from the live evaluation matrix of
\[
  N\,\operatorname{ev}\Sigma=J\Sigma,\qquad
  \Sigma_j=c(c-1)\left(c^j-\frac{6}{(j+2)(j+3)}\right),
  \quad j=1,2,3,
\]
where \(J=\int_0^c\). Positions used in each active row
already exist by chronology. Both helper rows of raw
\(N\) are still zero.

For \(D_m\), evaluate actual minus target on each
\(\Sigma_j\). Scalar precision and true integration by
parts give \(\sum w X^m J\Sigma_j=
\sum w X^{m+1}\Sigma_j/(m+1)\).
The degree is at most twelve for \(m\le6\).
Both functions vanish at the weighted old endpoints:
\(\Sigma_j\) has the endpoint factor, and \(\int\Sigma_j=0\).
Helpers have zero weights and every target annihilates
\(\Sigma_j\). The difference is supported only on the first
three columns, so it vanishes by the live restore matrix.
For \(h\) use \(d\cdot J\Sigma=0\) by the opposite pair.
For actual \(g,k\) use \(h\cdot J\Sigma=h\cdot XJ\Sigma=0\):
these degree-at-most-six/seven polynomials with the endpoint
factor are killed by quadratic \(h\). Their targets also
kill \(\Sigma\), including the affine \(h,d\) terms.
This proves all actual thirteen-column placements.

Rebuild the literal original matrix by
\(A_{\rm new,old}=JD-NED,\ A_{\rm new,new}=N\).
It is lower triangular, with row sums \(c\) since \(D1=1\).
The physical lift of \(D_m\) is \((-E_D^\top D_m,D_m)\),
where \(E_D\) evaluates the old coordinate cardinals.
Indeed the last old row gives \(JD\) at 1, the old
cardinals match actual unit coordinates at the endpoints,
and scalar integration by parts applies to each such
degree-four polynomial and its primitive. The independent
literal replay checks all 20 row sums and seven lifts.

## Original order consequence, conditional on successful checks

For shallow trees (all children of size at most six),
the low old decoder and actual restores give pure
monomials at the active sites and genuine two-helper
deviations. Old endpoint profiles match the monomial.
Through size nine this gives the \(\operatorname{ev}(BP_{s-3})\)
plus helper space; quadratic \(h\) kills it. Through size
eight cubic \(g,D_3\) kill it. Local \(d\) cancels on every
shallow co-site residual through ten.

For the other trees of size at most ten there is one
large child \(u\) of size at least seven, with other
siblings of total size \(p\le2\); those smaller primitives
are pure also on the helpers. The original raw residual
is a scalar multiple of \(c^p N z_u\) plus an evaluated
old decoder correction of degree at most \(5+p\)
vanishing at both endpoints. This correction is killed
by the same polynomial placements. The actual
\(N^\top g,N^\top D_3\) are combinations of the paid
\(g,k,h\), so both kill \(Z_7\). Hence \(g,D_3\)
kill \(Z_8\). Actual \(N^\top h=g\) and
\(N^\top(ch)=g-k\) then give \(h\perp Z_9\).
Since \(c^p\) is constant on the support of \(d\),
\(d^\top c^pN=(1-x)^p h^\top\), giving \(d\perp Z_{10}\).
The actual \(D_2\) tie gives \(D_2\perp Z_9\).

Every original tree through twelve has at most one
child of size \(s\ge7\). The other siblings give
pure scalar padding \(c^p\) at live sites. The actual
\(D_m\) reads for \(m\le p\) convert the elementary
output to the integrated weight \(\int_c^1 u^pdu\)
times the child's actual profile. Its two exact moments
are the child itself (smaller total degree) and the
result of adding \(p+1\) leaves to that child's own
root (same total degree but strictly smaller largest
child). Induction on this pair proves original order
at least twelve. A size-seven profile itself is pure
at weighted sites, so the retained \(D_0,\ldots,D_6\)
and exact scalar P13 also prove all max-child-seven
conditions through fourteen. No full order-fourteen
claim follows.

## Replay

Executable predecessor: direct narrow tail packet,
patch SHA-256
05601be00a2d1e5a7ebd6cf2ba77b30aa4653bcfcc10a9c21fa849c6691dca9c,
with its literal old/scalar predecessors. The existing
real narrow seed still exits at its actual fourth
contact; this is expected. The power-null rank tests
use synthetic rational data, and the separate actual
conservation repair uses the literal old/scalar geometry
without asserting high target compatibility.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
    lean SuffixLedgerReceipt.lean | diff -u lean-expected.txt -

The module-style stock Lean 4.36 receipt (no Mathlib)
kernel-checks the four closed ratio factors and 21
restore/IBP rational moment equalities. It is a finite
arithmetic receipt, not a formalization of the theorem.
