# At most 2016 sixth-clock candidates for the regular two-clean Gauss tie

**Result and scope.** In the original real, ordinary, width-twenty DIRK14
chart of the pinned [regular reduction](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md),
assume \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(\dim U=0\),
\(f_5=3\), strict cyclic support \(R\), hidden cubic, regular affine
\(m\) with no actual \(R\) zero, and exactly two ordinarily weighted
exterior cleans. With \(w=c_6/c_8\), for each ordered pair of distinct
original Gauss clean clocks there is an explicit nonzero resultant
of degree at most 48 in \(w\) which vanishes at every candidate.
This gives at most \(42\cdot48=2016\) distinct real \(w\) values
in the union. It is a necessary selector, not a sufficient tableau
test or an exclusion. No resultant is expanded or evaluated, and no
other exterior allocation or unrestricted lower bound is covered.

## 1. Original inputs and nonzero denominators

By the pinned tie and constant-\(m\) results, the first clean is
physical raw 8, tied numerically with live \(R\) raw 7, and raw 6
is proper. Write \(a_0=c_8,t_0\) for the original distinct roots of
shifted \(L_7\) at the two cleans. In units of \(a_0\), the five
distinct nonzero \(R\) donor clocks in rows 3 through 7 are
\(r,e,y,w,1\). In particular \(w\ne0,1\). Set \(s=r+e\), \(b=re\),
\(p=s/y=6-s^2/b\), and \(\theta=p/(2p-3)\).
Here \(s\ne0\): the original first-three ratio has third clock zero
if \(e/r=-1\). The other two earlier ratio exclusions \(e/r=2,1/2\)
give \(2p-3\ne0\).

Use \(Jf(X)=\int_0^X f\), \(S=J[X(X-r)(X-e)]\),
\(q=X(X-r)(X-e)(X-y)\) and the actual marked discrepancy
\(G=\Delta\nu-S\) of the tied-clean proof. Set \(R_*=G_6/q(w)\),
\(F_w=S(w)+R_*q(w)\), and
\[
 g=5-7w,\quad h=2-3w,\quad k=5w-3,\quad j=1-2w .
\]
The original grade-seven clean mask and raw-6 marked reads,
in the normalization of the [fifth-adic cut, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-gauss-negative-fifth-adic-cut/README.md#1-original-equations-in-first-clean-units),
give
\[
 14hs+21kb=3g,\qquad 2js+g(hp-3(1-w))=0,\qquad
 R_*=\frac{1-w}{1-3w+2y},\qquad
 R_*(w-y)=\frac{(1-w)(R_*-1)}2.
\tag{1}
\]
The affine \(m\) is nonconstant by the earlier actual third-adjoint
argument. Its root in these units is
\[
 \rho=w+\frac{(3\theta+2)F_w}{(1-w)^2w(1/4+R_*)}.
\tag{2}
\]
The derived \(1/4+R_*\ne0\) and \(F_w\ne0\) are from that argument,
not denominator assumptions. The denominator \(1-3w+2y\) is
paid by \(1-w\ne0\) in the original raw-6 commutator.

Let
\[
 V(X)=a_0^{-5}\frac{L_7^{\rm mon}(a_0X)}
                          {(a_0X-a_0)(a_0X-t_0)} .
\]
This is a monic quintic in \(X\), by polynomial division, not a
numerically sampled quotient at a clean. The original nominal
numerator for the actual live head is the complementary quintic.
At physical \(r,e\) the true marked field is
\(\Delta\nu=S\); thus \(V(r),V(e)\) are respectively a **single**
nonzero common scale times \((r-\rho)S(r),(e-\rho)S(e)\).
This uses both actual donor coordinates, not either clean coordinate.

At \(g=0\), (1) would give \(s=0\) because \(j=-3/7\).
At \(h=0\), (1) gives \(s=-1/2,\ b=1/7\), not the sum and
product of two real numbers (negative discriminant).
The case \(k=0\) is treated in §4 without division.

## 2. Two small polynomials over each ordered role field

In \(K_0=\mathbb Q(a_0,t_0)\), use variables \(w,z\), where the
actual parameter is \(z=s/g\). Put
\[
 P=3(1-w)-2jz,\quad T=2P-3h,\quad K=1-3w-2kz,\quad D=21k,\quad
 b_N=g(3-14hz),\quad s=gz .
\]
Equations (1) give \(p=P/h,\ y=ghz/P,\ b=b_N/D,\ \theta=P/T\).
The actual \(P,T\ne0\) follow from \(p\ne0,2p-3\ne0\).
The identity \((1-3w)P+2ghz=3(1-w)K\) gives \(R_*=P/(3K)\)
and earns \(K\ne0\); also \(1/4+R_*=g(3+2z)/(12K)\).
Eliminating \(b\) from \(s^2=(6-p)b\) gives the genuine quadratic
\[
 Q=h(21kg+28j)z^2-(42kh+6j)z+9k=0.
\tag{3}
\]

Define
\[
 \begin{aligned}
 B_0&=K w\{D(3w^2-4sw)+6b_N\}
            +2(1-w)(P-3K)\{D(w^2-sw)+b_N\},\\
 \rho_1&=TDg(1-w)^2(3+2z),\qquad
 \rho_N=w\rho_1+(7P-6h)B_0 .
 \end{aligned}
\]
Indeed (1) gives \(F_w=wB_0/(12KD)\), replacing
\(R_*(w-y)\) before clearing. Then (2) gives
\(\rho=\rho_N/\rho_1\) with all factors of \(\rho_1\) paid.

Write \(V_1X+V_0\) for the remainder of \(V\) modulo
\(X^2-sX+b\), and \(\bar V_i=D^2 V_i\). The remainder of
\(12S\) is \(LX+C\) with \(L=s(4b-s^2)\), \(C=b(s^2-3b)\).
Set \(\bar L=DL=s(4b_N-Ds^2)\), \(\bar C=D^2C=b_N(Ds^2-3b_N)\), and
\[
 \begin{aligned}
 A_*&=(s\rho_1-\rho_N)D\bar L+\rho_1\bar C,\\
 B_*&=-\rho_1 b_N\bar L-\rho_N\bar C,\qquad
 F=\bar V_1 B_*-\bar V_0 A_* .
 \end{aligned}
\tag{4}
\]
Thus \(A_*X+B_*\) clears the remainder of \(12(X-\rho)S\)
by the single factor \(\rho_1D^2\). Evaluation at the distinct
\(r,e\) is an isomorphism on the space of remainders of degree
at most one. The two marked profile evaluations therefore imply
\(F=0\), without a division by either remainder coefficient.
There is no choice of ordering or recovery of \(r,e\) from a
quadratic root in (4); both are accounted for at once.

All bars and (4) are polynomials. For example the highest required
power has remainder
\((s^4-3s^2 b+b^2)X-(s^3-2s b)b\).
In the order \((\deg_w,\deg_z)\), upper bounds for
\(\bar V_i,\bar L,\bar C,B_0,\rho_1,\rho_N,A_*,B_*,F\) are
\((6,4),(4,3),(5,3),(5,2),(5,2),(6,3),(11,6),(11,6),(17,10)\).
These follow by multiplication of the displayed terms.
Let \(R_{a_0,t_0}(w)=\operatorname{Res}_z(Q,F)\) with the
generic \(z\) degrees. A finite common \(z\) makes the specialized
Sylvester determinant zero even when a leading coefficient drops:
evaluation at that \(z\) annihilates every polynomial column of
the Sylvester map. No leading-coefficient or projective
saturation is used to discard actual finite \(w,z\) here.

## 3. Both branches at infinity and the exact degree bound

The discriminant of (3) is \(36[j^2+7kh(1-w)]\), whose
cubic coefficient divided by 36 is 105. The coefficient of
\(z^2\) has leading term \(2205w^3\); the other leading terms
are \(630w^2 z\) and \(45w\). On both branches for sufficiently
large positive \(w\), the quadratic formula yields
\(z=-1/(7w)+O(w^{-3/2})\), keeping both square-root signs.
Hence \(s,p,y\to1,\ b\to1/5\), with the denominators just
displayed nonzero in this limit. To check \(\rho\), expansion
from (1) gives
\[
 \begin{aligned}
 p-1&=-(1-4s/7)/(3w)+O(w^{-2}),\\
 3\theta+2&=-1+3(1-4s/7)/w+O(w^{-2}),\\
 \frac{F_w}{(1-w)^2w(1/4+R_*)}
       &=w+2-4(2s+y)/7+O(w^{-1}).
 \end{aligned}
\]
For the last line, expand \(F_w/w^4\) as
\((1/4+R_*)-[s/3+R_*(s+y)]/w+O(w^{-2})\),
using \(R_*=1/3+O(w^{-1})\). Thus (2) gives
\(\rho=1+4(y-s)/7+O(w^{-1})\to1\).

The remainder of \(12(X-\rho)S\) now tends to
\((2X-1)/25\). The limit of its unscaled determinant against
\(V_1X+V_0\) is \(-[V(\lambda_+)+V(\lambda_-)]/25\), where
\(\lambda_\pm\) are the two distinct roots of \(X^2-X+1/5\):
their sum is one, so evaluation of the \(V\) remainder sums
to \(V_1+2V_0\) at the limit. The sum cannot vanish for any
of the 42 original ordered roles, as follows.

* If \(a_0+t_0\ne1\), use a fifth-adic place of the Gauss
  splitting field, normalized by \(v(5)=1\). The pinned cut
  proves that the centered roots \(Y=2X-1\) are zero, four
  small roots with \(v(Y)=1/4\), and two units; the four small
  roots have separate residues after dividing by a fixed
  \(\pi\), \(\pi^4=5\). Opposite reductions within either
  equal-valuation cluster give actual opposite roots by
  simple-root Hensel uniqueness and evenness of the centered
  sextic. Thus \(v(Y_a+Y_t)\) is \(0\) or \(1/4\) for the
  nonsymmetric pair. The \(X^4\) coefficient of \(V\) is
  \((Y_a+Y_t-5)/(2a_0)\), with that same valuation. All
  coefficients of \(V\) are integral since all shifted
  Gauss roots are units. The power sums of \(\lambda_\pm\)
  through degree five are \(2,1,3/5,2/5,7/25,1/5\)
  by the quadratic recurrence. Therefore the quartic term
  in \(V(\lambda_+)+V(\lambda_-)\) has uniquely lowest
  valuation, strictly below \(-1\).
* If \(a_0+t_0=1\), put \(u=2a_0-1\ne0\) and let \(B,C\)
  be the other squared centered nonzero roots. The centered
  complementary quintic is proportional to \(Y(Y^2-B)(Y^2-C)\),
  with \(B+C=21/13-u^2,\ BC=35/(429u^2)\) from the sextic.
  At \(Y_\pm=(u+1)\lambda_\pm-1\), the sum and product are
  \(\ell=u-1\ne0,\ m_0=(u^2-3u+1)/5\).
  Dividing the summed quintic by \(\ell\) gives
  \(\ell^4-5m_0\ell^2+5m_0^2-(B+C)(\ell^2-3m_0)+BC\).
  After multiplication by \(u^2\) this is a rational
  polynomial of degree at most six, with odd part
  \(-2u^5/5+8u^3/65\), by substitution. It cannot vanish
  at \(u\): its exact minimal polynomial is proportional to
  the even sextic \(429u^6-693u^4+315u^2-35\), by
  Eisenstein at 7, whereas the odd part here is nonzero.

On both branches, \(F\) is this nonzero limiting determinant
times \(\rho_1D^4\), whose leading behavior is nonzero of
order \(w^9\), since \(T\sim3w,D\sim105w,g\sim-7w\).
With \(n=\deg_z F\le10\), the resultant product formula thus
has growth of exact order \(w^{3n+18}\): the leading
coefficient of \(Q\) contributes the \(3n\).
This proves nonzero and degree at most \(48\).

## 4. The separate denominator drop \(k=0\)

At \(w=3/5\), (1), \(s^2=(6-p)b\) and (2) give
\[
 s=6/7,\quad p=57/7,\quad y=2/19,\quad b=-12/35,\quad
 \theta=19/31,\quad R_*=-19/28,\quad F_w=279/30625,\quad \rho=-1/4.
\]
For example \(w^2-sw+b=-87/175\), \(R_*(w-y)=-47/140\),
and substitution into \(S(w)+R_*q(w)\) yields the stated \(F_w\);
the correction to \(w\) in (2) is \(-17/20\).

Extend any fifth-adic Gauss place to the actual coefficient
field. The protected profile identities at \(w,y\), with the
same common scale \(\eta\), give \(V(w)=\eta(w-\rho)F_w\)
and \(V(y)=\eta(y-\rho)S(y)\).
The monic integral \(V\) has \(v(V(w))=-5\), and
\(v((w-\rho)F_w)=-5\); thus \(v(\eta)=0\).
But \(y\) is an integral unit, \(y-\rho=27/76\) is a unit,
and \(v(S(y))=-1\), by the unique lowest term \(by^2/2\).
This would make \(V(y)\) nonintegral. Hence this shared
exceptional \(w\) is absent. The count is an upper bound on
the union and does not double-count overlapping roots.

## 5. An optional good-place criterion, not a selector

At a place of residue characteristic outside \(\{2,3,5,7\}\)
where the given \(V\) is monic integral, if \(v(w)<0\), set
\(Z=wz\) in (3) and divide by \(w\). The three leading
coefficients are units and the reduction is \(45(7Z+1)^2\).
A nonunit \(Z\) of positive or negative valuation would give
a uniquely lowest constant or quadratic term, respectively.
Thus \(\bar Z=-1/7\). The same formulas above give
\(\bar s=\bar p=\bar y=1,\ \bar b=1/5\), and \(r,e\) are
integral by their monic quadratic. The expansions for (2)
hold with \(O(w^{-d})\) meaning valuation at least
\(-d\,v(w)\) and with all indicated leading denominators
units after scaling. In particular \(\bar\rho=1\) despite
its expression containing \(w\). The exact remainder
determinant would then reduce to
\(-[\bar V(\bar\lambda_+)+\bar V(\bar\lambda_-)]/25=0\).
A residue role with nonzero sum therefore forces \(w\)
integral. This conditional criterion neither tests a
prime nor asserts the integrality of \(s,y,r,e\) when \(w\)
is integral: the quadratic leader can drop and \(D,P\)
or other paid nonzero denominators can be nonunits. Those
branches would need to be retained in any later selector.

## Verification

The four parent manifests and the referenced tracked proof
payloads are pinned. This packet contains written algebra
only. It does not enumerate candidate values or carry out any
modular or resultant replay.
