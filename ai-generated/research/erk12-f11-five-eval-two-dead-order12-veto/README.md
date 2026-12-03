# Two output-silent raw stages in the distinct F11 attachment

Use the [same exact five-evaluation dense-six F11 attachment](../erk12-f11-five-eval-distinct-live-order12-veto),
with all eight raw clocks mutually distinct and disjoint from the
five literal old evaluation sites \(0,a,b,x,y\). Exactly two of
the raw ordinary output weights are zero. The six others are
nonzero. The original strict raw block and both old-primitive
actuator columns are arbitrary; in particular both dead raw rows
may have nonzero incoming and outgoing taps.

**This exact attachment chart cannot have ordinary order twelve.**
This is a separate two-dead argument. It does not exclude repeats,
retained raw contacts, other attachments, or arbitrary nineteen
stages.

## 1. Original tests and the two dead transport products

If the final physical row is ordinary dead, discard it. Strictness
keeps every earlier rooted stage vector, and its ordinary weight
is zero. This would give a real eighteen-stage order-twelve ERK,
contrary to the [separately established lower bound](../erk12-eighteen-real-coverage-join/PROOF.md).
Hence the physical terminal is live. Let \(z_1,z_2\) be the two
dead clocks, \(L(X)=(X-z_1)(X-z_2)\), and let \(N_6\) be the
monic polynomial of the six live raw clocks. Set \(N_8=L N_6\).
All evaluations at raw nodes not already zero by the definitions
are distinct from each other and from every old evaluation site.

As explained in the prerequisite proof, the genuinely rooted low
and paired tests require no division by raw weights. They give:
old support on the five literal evaluation sites; exact ordinary
scalar quadrature through degree eleven; the six pure moments
\(\lambda C^m U_s=b_s s^m\), \(0\le m\le5\), for each bad old
site \(s=a,b\); and the original deviations
\[
\begin{split}
 \delta_j&=\lambda T^j B-\lambda T^{j+1}/(j+1),\quad T=1-X,\\
 \delta_j E(K_5P_{5-j})&=0,\quad
 \delta_j(s^m E\ell_s+C^mU_s)=0
                     \quad(0\le m\le4-j),\quad j=0,1.
\end{split}
\]
Here \(C\) multiplies by the primal raw clock, \(K_5\) is the old
nodal polynomial, and \(\ell_s=K_5/((X-s)K_5'(s))\).
For any nonzero \(\delta_j\), interpolation on **all eight raw
clocks**, not just the live ones, gives
\[
       \delta_{j,i}=\frac{p(c_i)}{K_5(c_i)N_8'(c_i)},\qquad
                        0\ne p\in P_{1+j}.
\]
On the six live raw rows the six pure moments uniquely represent
evaluation at \(s\) by the six cardinal coefficients. Equivalently,
\[
       (c_i-s)\lambda_i N_6'(c_i) U_{i,s}
                   =P_s=-b_sN_6(s)
\]
is now a constant. Nothing in this test solves for either dead
actuator entry.

For \(P_s\ne0\), let \(Q_s\in P_5\) interpolate
\[
       G_6(c_i)Q_s(c_i)=p(c_i)P_s,\quad
                   G_6(c_i)=\lambda_i K_5(c_i)N_6'(c_i)
\]
on the live rows. It is nonzero: \(G_6(c_i)\ne0\) and the
nonzero \(pP_s\) has degree less than six.
Subtracting \(s\) times the preceding paired read shows that the
signed measure with masses \((c_i-s)\delta_{j,i}U_{i,s}\) on
**all eight raw nodes** annihilates \(P_{3-j}\).
On the live nodes its masses are
\(Q_s(c_i)/(L(c_i)N_6'(c_i))\).
Multiplying the test polynomial by \(L\) therefore gives
\(\sum_{i\ {\rm live}}Q_s(c_i)c_i^k/N_6'(c_i)=0\)
for \(0\le k\le1-j\). This gives
\(\deg Q_s\le3+j\) by leading interpolation.
The same identities give \(\int_0^1 K_5Q_s P_{1-j}=0\)
by the actual degree-eleven scalar rule.

For each \(h=1,2\), test instead the linear polynomial
\(L(X)/((X-z_h)L'(z_h))\). The two original dead products are
determined *without dividing by either of them*, namely
\[
       (z_h-s)\delta_{j,z_h}U_{z_h,s}
                   = \frac{Q_s(z_h)}{L'(z_h)N_6(z_h)}.
\]
This follows by the same cardinal evaluation on the other
six nodes. It remains valid when \(p(z_h)=0\), where it explicitly
requires \(Q_s(z_h)=0\). We need only one combination of the
products: subtract the linear interpolant
\[
          r_s(X)=\frac{L(s)-L(X)}{L(s)(X-s)}
\]
from \(1/(X-s)\). It agrees with the reciprocal at both dead
clocks; the original difference measure kills \(r_s\).
The actual zero-mark equation therefore uses
\[
   \delta_j U_s
    =\frac{1}{L(s)}
       \sum_{i\ {\rm live}}\frac{Q_s(c_i)}{(c_i-s)N_6'(c_i)}
    =-\frac{Q_s(s)}{N_8(s)}.
\]
Meanwhile \(\delta_jE\ell_s=-p(s)/(K_5'(s)N_8(s))\)
by interpolation over all eight nodes. Thus \(Q_s(s)=-p(s)/K_5'(s)\).
The full scalar quadrature, noting its zero ordinary dead weights,
gives
\[
 \int_0^1 \ell_s Q_s
       = b_s Q_s(s)-
                \frac{p(s)P_s}{K_5'(s)N_6(s)}=0 .
\]
This leaves two more moments to recover.

## 2. Both lost moments are recovered with their true degrees

The eleven actual scalar sites, including any old sites of
zero mass, satisfy the full scalar quadrature. Their cardinal
weights are unique on degree ten. In particular on the live
raw sites \(G_6(c_i)=\int_0^1 K_5(X)N_6(X)/(X-c_i)\,dX\).
The polynomial \(K_5N_6\) of degree eleven is zero at all sites
that have any ordinary output mass. Consequently
\(\int_0^1 K_5N_6=0\), an additional true moment not supplied
by degree ten.

Set \(q=3+j\) and define
\[
 \mathcal B(Y)=\int_0^1 K_5(X)
     \frac{Q_s(Y)N_6(X)-Q_s(X)N_6(Y)}{X-Y}\,dX .
\]
The divided difference has degree at most five in \(Y\).
Its six live values give \(\mathcal B=pP_s\) exactly, so that
its coefficients in degrees \(q,q-1\) both vanish.
Write \(n_\ell=[X^\ell]N_6\) and \(q_q=[X^q]Q_s\).
Expanding the divided difference in monomials gives
\[
\begin{split}
 [Y^q]\mathcal B
    &=\sum_{\ell=q+1}^6 n_\ell \int_0^1 K_5Q_s X^{\ell-q-1},\\
 [Y^{q-1}]\mathcal B
    &=\sum_{\ell=q}^6 n_\ell \int_0^1 K_5Q_s X^{\ell-q}
                                    -q_q\int_0^1 K_5N_6.
\end{split}
\]
The top \(Q_s\) term in the second formula is necessary, including
when \(Q_s\) has degree exactly \(q\). It vanishes by the genuine
degree-eleven scalar moment just proved. In each line, \(n_6=1\).
The first line supplies moment \(2-j\) from the already zero
smaller moments; then the second supplies moment \(3-j\).
Together with the zero-mark calculation, these give
\[
    Q_s\perp K_5P_{3-j},\quad Q_s\perp\ell_s,\quad
    Q_s\perp (K_5/(X-s))P_{4-j}.
\]
All integrals in these conclusions use the original unit interval.

## 3. Paired resultants, including an inactive old contact

If \(P_s=0\) then \(b_s=0\), and the live part of its
difference measure is zero. Its moments of degrees zero and one
force the two distinct dead products separately zero.
Thus its true zero-mark equation gives \(p(s)=0\), with no
claim that either physical dead slot is itself null.
At \(j=0\), both bad sites cannot be inactive for a nonzero affine
\(p\). One nonzero \(Q_s\in P_3\) would force the two first
scale determinants from the distinct-live packet to vanish
simultaneously. Their pinned nonzero resultants rule that out.
Therefore \(\delta_0=0\), and at the physical live terminal
strictness then forces actual clock \(1\).

At \(j=1\), take the latest other live raw donor. Its own
clock is distinct from 1, and every later receiver has either
zero ordinary weight or clock 1. Its actual \(\lambda T B\)
is zero, whereas the canonical \(\lambda T^2/2\) is nonzero.
Thus \(0\ne p\in P_2\), with \(p(1)=0\). At least one \(P_s\)
is nonzero, since if both were zero the two distinct bad sites
would add two roots. For a live \(P_s\), \(Q_s(1)=0\); the
resulting nonzero \(Q_s/(X-1)\in P_3\) forces its marked
scale determinant zero.

If \(P_r=0\) at the other bad site, use the already earned
\(p(r)=0\) and \(b_r=0\). Let \(H\in P_5\) interpolate
\(\lambda_i(K_5/(X-r))(c_i)N_6'(c_i)Q_s(c_i)\) on the six
live raw sites. Its true polynomial identity is
\[
                    (X-r)H-[X^5]H\,N_6=pP_s.
\]
Both sides have degree at most five and agree at the six nodes.
Evaluation at \(r\) shows \([X^5]H=0\), since \(N_6(r)\ne0\).
This coefficient is the original quadrature
\(\int_0^1 (K_5/(X-r))Q_s\) by \(b_r=0\) and the other old
factors. The previously restored \(K_5P_2\) moments now give the
missing marked determinant also zero, by dividing the test
polynomial by \(X-r\) with constant remainder. The pinned
nonzero resultant for the two marked determinants is a contradiction.

## Replay

Use Python 3 and SymPy. Set RK_RESEARCH_DIR to the public
research directory for an out-of-tree replay. The arithmetic
independently checks both symbolic coefficient identities,
the original two dead products (including vanishing transported
values), the reciprocal interpolation and the inactive-site identity.
It verifies the manifests of the first two proofs; their twelve
resultants can be replayed separately at the original immutable source.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

This is a written scoped exclusion, not a Lean result or a global
stage-count improvement.
