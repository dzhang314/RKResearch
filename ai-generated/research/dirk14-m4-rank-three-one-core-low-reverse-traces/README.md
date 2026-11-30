# DIRK14 real M₄ rank-three low heads: the one-core reverse traces

Exact necessary conditions within the
[one-core low-head residual](../dirk14-m4-rank-three-one-core-low-head-residual/README.md).
These are not exclusions of every remaining low-support tableau.
Use the real width-19 terminal-one C(2), full-E₁₁ M₄ chart with
\(f_5=3,z=1,k=1,2\) and nonzero pooled \(q\).
In the notation there,
\[
  m=r_w=10-k,\quad
  (qw)_{\rm pool}=\eta/H_*',\quad
  L^2G+S_0P=H_* Z,\quad 0\ne Z,\ \deg Z\le k-1,
\]
where \(H_*\) is the monic head hull of the distinct true head
labels. The ordinary pools are the fixed eight positive Lobatto
masses, but individual physical weights might be signed.

## 1. Clean reverse residues in the no-active-pole case

If there is no active \(L\)-pole, the class trace is literal:
a possible head has \(w=P/L^2\ne0\), a distinct clean state has
\(w=0\), and the separate \(h\)-mask contributes neither \(q\)
nor ordinary pool. At a shared numeric clock a clean pool is
not the total of the head and clean pools. Define the exact
rational function of an indeterminate \(z\)
\[
 \mathcal Q(z)=\sum_\lambda \frac{q_{\rm pool}(\lambda)}{z-\lambda}.
\]
Here its support lies on the head labels or the roots of \(G\);
the only possible extra clean label is the literal terminal
with \(q_s=0\). Its numerator after multiplication by \(H_*G\)
has degree at most four: the zero scalar moments through \(11-k\)
make its Laurent expansion at infinity start at \(z^{-(13-k)}\)
or later, and \(\deg(H_*G)=17-k\).

At a head label \(\xi\notin\mathrm{roots}(G)\), the numerator
equals \(q_{\rm head}(\xi)H_*'(\xi)G(\xi)
=\eta G(\xi)/w(\xi)=-\eta S_0(\xi)\) by the true terminal
identity there. At a shared numeric head/clean label, \(H_*G\)
has a double zero and \(\mathcal Q\) at most a simple pole, so
the same numerator is zero. The true terminal identity gives
\(S_0(\xi)=0\) there as well. Thus all real actual head labels
give
\[
   \mathcal Q(z)=\frac{-\eta S_0(z)}{H_*(z)G(z)}
     =\frac{\eta L^2(z)}{P(z)H_*(z)}
           -\frac{\eta Z(z)}{P(z)G(z)}
\]
because the numerator has degree at most four and there are
at least eight distinct head labels. This is valid even if
some clean and head clocks coincide; no double physical
pole is created in their aggregate.

At any \(G\)-root \(r\) with \(P(r)\ne0\), the clean
\(q\)-pool is accordingly
\[
      q_{\rm clean}(r)=-\eta Z(r)/[P(r)G'(r)].
\]
Subtract the known head residue of the first term if \(r\)
is shared. For \(k=1\), \(Z\) is a nonzero constant and there
are no common roots of \(P,G\): a common root would force
\(H_*(r)=0\) by the terminal identity, but a true no-pole
head has \(P(r)\ne0\). In particular all seven actual clean
\(G\) classes are reverse-live in this residual. This is not
an assertion about signs of their \(q\) values.

## 2. A visible cubic mark is impossible with affine \(L\) at \(k=1\)

For \(k=1\) the actual reflected cubic defect has form
\(d=u+\lambda q\), \(u\in U\), \(\lambda\) a constant, by
the genuine backward cap \(M_3\subset U+q\mathcal P_0\).
Suppose \(\lambda\ne0\) and \(L=x-\rho\) is affine (after a
nonzero normalization of the head). The genuine \(v w\)
is in \(E_{10}\) as a product of grades four and six. It is
also in \(D_\infty\): away from the pole it is constant on
each actual local state class, covered by its \(1,w,h\)
trace, and at a possible active pole it is literally zero
since \(v=wL\). Thus \(u(vw)=0\) and \(d(vw)=0\).
It would follow that \(q(vw)=0\).

If \(P(\rho)\ne0\), there is no active pole there, and
\[
  q(vw)=\eta\sum_{\xi\in H_*^{-1}(0)}
           \frac{v(\xi)}{H_*'(\xi)}
       =-\eta\,P(\rho)/H_*(\rho)\ne0 .
\]
Indeed \(v=P/(x-\rho)\) on the head labels, so divide
\(P=(x-\rho)V+P(\rho)\), with \(\deg V\le4\). Its polynomial
part vanishes in the sharp head barycentric read. The displayed
remaining reciprocal sum is obtained by evaluating the
Lagrange identity \(\sum_\xi H_*(z)/[(z-\xi)H_*'(\xi)]=1\)
at \(z=\rho\). All divisors are nonzero.
If \(P(\rho)=0\), write \(P=(x-\rho)P_0\), \(\deg P_0\le4\).
This is an everywhere quartic fit to \(v\) if no head is at
\(\rho\), or if \(P_0(\rho)=0\), and the prior true three-clean
quartic gate rules out both. In the remaining active simple
pole, \(v=P_0\) on all other head labels and is zero at
\(\rho\), so
\[
        q(vw)=-\eta\,P_0(\rho)/H_*'(\rho)\ne0
\]
by the one missing scalar sample. The value is zero on the
whole actual pole block, irrespective of its signed repetitions
or number of physical amplitudes. This again contradicts
\(\lambda\ne0\). Therefore \(d\in U\).

Thus the affine low-head \(k=1\) residual has
\(E_{10}=D_\infty\); in its literal class pockets the
[class-fold transfer](../dirk14-m4-chronological-class-fold-two-paid-reads/README.md)
requires a later physical copy with nonzero \(b\).
The genuine signed-copy chronology is still open.
