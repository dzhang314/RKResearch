# Scale-aware weighted-first DIRK11: the genuine cubic leader is live

**Result.** In the normalized characteristic-zero no-local/no-early
pointwise-zero one-physical-dirty 13-stage DIRK11 chart, suppose
the fourth proper reverse weight is the first live \(V\) support
and its \(G\) entry is live. The degree-three coefficient of the
candidate first later ghost polynomial
\(F=C(B+X-1)-(X-1)B^2\) cannot vanish.
This covers whether the next row is actually a ghost or the last
proper weight. The complementary live cubic case is **not**
excluded here; the unrestricted real DIRK11 interval remains
13–14. No common root of \(B,C\) is used.

## 1. Keep the raw and monic gauges separate

With \(Y=1-c\) and \(\widehat N=A^{\mathsf T}\), the literal
raw reflected defect is
\[
 \widehat G_{\rm raw}=\widehat N W(Y^2)-W(Y^3/3).
\]
In the fourth gauge \(X=Y/z,\ N=\widehat N/z\), this literal
defect becomes \(G_{\rm raw}=\widehat G_{\rm raw}/z^3\).
Its cubic \(\widehat P_{\rm raw}\), fitted to the three old
weighted ratios, becomes
\(P_{\rm raw}(X)=\widehat P_{\rm raw}(zX)/z^3\).
The live cubic leader \(\alpha\) is unchanged by this
simultaneous abscissa/output scaling. The **monic** quantities
used in the weighted-first argument are
\[
 G=G_{\rm raw}/\alpha,\qquad
 P=P_{\rm raw}/\alpha=X(X^2+pX+u),\qquad
 V=G-W(P).
\]
Scaling the vector and its weighted polynomial together
preserves the two homogeneous fits for \(NV,N^2V\).
The first literal old clock \(j\ne0\) has
\((G_{\rm raw})_j/w_j=j^3/6\), so the correct identity is
\(6\alpha P(j)=j^3\). This determines the unknown scale
\(\alpha\) when \(j,P(j)\) are live; it is **not** an
independent constraint on the monic \(p,u\).

In first-clock gauge \(X'=X/j\), use \(N'=N/j\) and
\(P'(X')=P(jX')/j^3\). Then \(B'=B(jX')/j\),
\(C'=C(jX')/j^2\), \(p'=p/j,\ u'=u/j^2,\ \mu'=\mu/j\),
and the affine slope \(\ell\) and raw leader \(\alpha\)
remain unchanged. The exact first fit says
\[
 P'(1)=1/(6\alpha),\qquad
 B'(1)=1/2-\alpha(p'+3/2).
\]
It does not permit the unqualified substitution
\(P'(1)=1/6,\ B'(1)=-1-p'\). The independent
weighted-first cut below uses neither substitution nor any
value of \(\alpha\). The first two Lean lemmas check the
appropriate denominator-cleared raw/monic relation and
primitive read.

## 2. An independent pure ordinary condition for lost leader

Use the
[universal weighted-first ingress](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-fourth/README.md#1-actual-rank-safe-proportionality-independent-of-head-geometry),
and return to fourth gauge \(X\).
Let \(S=X^3+s_2X^2+s_1X+s_0\) be the old proper cubic
and \(R=XS\). Write \(B=\ell X-\mu,\ \lambda=1/4-\ell\).
The genuine first primitive fits imply
\(IP-BP=\lambda R\). The weighted-first rank
calibration gives \(u=p^2/(p+6)\) with
\(p,p+6,2p+3,u,\lambda\) all live. The \(X^3\) and \(X\)
coefficients yield
\[
 (1/3-\ell)p+\mu=\lambda s_2,\qquad
 \mu u=\lambda s_0 .
\]
Consequently, with \(L_*=p^2(s_2-p)-(p+6)s_0\),
\[
 12\lambda L_*=p^3,\qquad
 \mu=\frac{p(p+6)s_0}{12L_*}.
\]
The leader \(L_*\) is actually live; these equalities
do not use \(1+\ell\) as a divisor, nor the inverse of
the full old interpolation \(P\) to compute \(B\).

The known second fit \(C=\Psi B+\Xi\) has
\([X^2]C=((8p+6)\ell-p)/(10(2p+3))\). Therefore
\[
 10(2p+3)[X^3]F
 =(1-4\ell)(3(p+2)\ell-p).
\]
If the leading coefficient is zero, then
\(3(p+2)\ell=p\). Multiplying and substituting the pure
coefficient equation above gives the new independent
condition
\[
 \mathcal D=(6-p)p^2s_2-8p^3-(36-p^2)s_0=0.
\]
There is no enumeration of roots of \(F\) in this derivation.
In the lost slice the purported first ghost equation is
legitimately of degree at most two at actual parameters.

## 3. Exact D16 and D60 projection and rank-safe recovery

Adjoin the full monic ordinary quartic \(H_z/\operatorname{lc}H_z\)
for the fifth proper weight \(a\), where
\[
 H_z(X)=\frac{J_5(zX)J_4(z)-J_4(zX)J_5(z)}{X-1}.
\]
Here \(z,J_4(z)\ne0\) by the actual ordinary proper clock
and Jacobi coprimality. In its complement adjoin the full
weighted-first monic \(p\)-cubic given by the genuine old
rank condition
\[
 2p^3+(s_1-3s_2-s_0)p^2+(6s_1-9s_0)p-18s_0=0.
\]
The absolute norm of \(\mathcal D\) in the exact rank-12
tower over \(\mathbb Q(z)\) has reduced degree pair 88/124.
Its denominator is a nonzero scalar times
\(z^{52}J_4(z)^{18}\). Its numerator is a nonzero scalar
times the cube of the forbidden ordinary endpoint-contact
quartic \(66z^4-144z^3+108z^2-32z+3\), and two irreducible
factors of degrees 16 and 60. The forbidden quartic makes
the ordinary pencil \(J_5+J_4\) have proper clock zero,
which is excluded. The resulting explicit coefficient
file **physical.txt** contains the two surviving factors.
The projection has no inverse exception beyond its live
ordinary leader.

For either exact irreducible factor let \(K\) be
\(\mathbb Q[z]\) modulo that factor. In the rank-four
\(a\)-power algebra let \(E(a)\) be the multiplication
determinant of \(\mathcal D\) in the rank-three \(p\)
quotient. Every actual fifth weight makes \(E(a)=0\).
Take the first three coefficient rows of
\(E,aE,a^2E,a^3E\), reduced in the monic quartic. At
an actual \(a\), their common kernel contains
\((1,a,a^2,a^3)\). The signed cofactor of the first
coordinate is verified nonzero at the chosen finite
place. Therefore these three rows have exact rank 3
and the ratio of consecutive cofactors determines the
actual \(a\), without assuming any other root of the
formal ordinary quartic is impossible a priori.
Similarly the first two reduction rows
\(\mathcal D,p\mathcal D\) in the specialized monic
\(p\)-cubic have nonzero first-coordinate cofactor
and determine actual \(p\). Every original evaluation
must use these same rank-safe recoveries.

**Degree 16.** At the good place \(107,\ z+98\) both
recoveries are live. Independently, exact rational
polynomial division verifies that the cleared numerator of
\(H_z(-4-H_{z,3}/H_{z,4})\) vanishes modulo the **exact**
degree-16 field. Its ordinary quartic leader is coprime to
that factor. This gives a literal reference \(a_*\) with
\(s_2=-4\). At \(p=-6\), the two exact old polynomial
equations have values \(-108(s_2+4)\) and \(432(s_2+4)\).
Thus this reference pair solves both necessary
polynomial equations in \(K\) and, by the checked
cofactor uniqueness, the actual pair would have to
be this pair. This contradicts \(p+6\ne0\).
The claim \(p=-6\) is not a conclusion from its
single finite residue.

**Degree 60.** At the good place \(103,\
z^3+100z^2+87z+98\), the two same cofactor recoveries
are live. Use the genuine three-branch
[weighted-first chronology](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-finite-clock/README.md#2-the-three-actual-branch-towers-over-qz).
In the two branches starting with a ghost, use the
actual truncated \(F\) with its full monic **quadratic**
rather than the generic cubic. Its quadratic leader
is checked, so no lower-degree possibility is lost.
Form the next-ghost or actual-fifth quadratic from
genuine weighted \(R,XR\) and marked \(N(X^2V)\);
the independently necessary quadratic is a unit in
each full rank-four monic continuation tower (2 by 2).
If \(a\) precedes a ghost, keep the true adjacent-fifth
quadratic and following first-ghost quartic, a rank-eight
tower, in which the actual last quintic residual is a
unit. Every fitting denominator/leader used by the
cited arithmetic is checked in the entire required
monic tower after the rank-safe \(a,p\) recovery.
No \(G\) or diagonal is assumed to be live before
the corresponding verified inverse. Numeric contact
with a pure clock is retained; the only synthetic
deflation removes an already genuine earlier ghost
number, distinct from the next physical ghost.
All three terminal absolute norm residues are printed
by **check.py**. They are nonzero, certifying the
same exact units in characteristic zero. No statement
about integrality or reduction of a proposed tableau's
unknown entries is made.

## 4. Additional scale-invariant live first-ghost taps

This does not enter the norm proof and can be reused in
the remaining cubic chart. The identity
\(I(BP)=B\,IP-\ell I^2P\) integrated from the first
primitive gives
\[
 \lambda IR=(1+\ell)I^2P-B\,IP,\qquad
 \lambda K_0=B^2-(1+\ell)C
\]
(the second is equality of quadratics on the old nodes).
The fourth live \(V\) value satisfies
\(u_b=\lambda R_b/B(1)\), and the actual fourth
tap into the literal first ghost \(r\) is
\(t_r=\lambda K_0(r)/B(1)\). Thus
\(d_r=B(r)-t_r\) even before dividing by \(B(r)\).
The true \(C(r)=d_r B(r)=(r-1)t_r\) holds.
Since the already excluded \(C(1)=0\) slice is
separate, \(r\ne1\). If \(B(r)=0\), then
\(C(r)=0\) and \(C-\Psi B=\Xi\) forces \(r=0\)
or 1, contrary to the actual live \(B(0),B(1)\).
If \(d_r=0\), then \(C(r)=t_r=0\) and again
\(B(r)=0\), impossible.

The genuine \(K(XV)=(XN-NX-N^2)(XV)\) is in \(Z_6\):
\(XG\in U_0\), its \(N\) and \(X\) successors have
the required grades, and \(W(XP)\) pays the true
quartic commutator. It is zero through the first
four live pure reads, hence a scalar times \(D=L-A_3G\).
Its literal \(r\) read is \((1-r)d_r^2G_r\), by
the two contributing \(V\) columns and true \(C(r)\)
identity. This is nonzero, proving \(A_3(r)\ne0\)
on the **actual** first ghost. This is distinct
from there being no spurious pole in an unreduced
formal clock tower.

Run **python3 project.py** and **python3 check.py** with
SymPy and python-flint. The optional **--output** on the
exact projection writes its coefficient lists. The
Lean companion checks the raw scale and the fixed
cleared slope, leader and first-ghost scalar bridges
over commutative rings. The full order ingress and
clock-field arithmetic are separate exact proofs.
