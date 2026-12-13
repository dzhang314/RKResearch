# A two-clean regular Gauss tie cannot have \(v_5(c_6/c_8)<-1\)

**Exact scope and result.** Use the original real ordinary width-twenty
DIRK14 tuple \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), hidden cubic, strict regular cyclic support
\(R\), and exactly two ordinarily weighted exterior cleans.
The [regular reduction](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md)
then gives the fixed Gauss nominal profile. The
[eighth-clean tie](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-eighth-clean-tie/README.md)
and the [actual affine-root identity](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-constant-m-exclusion/README.md)
give physical \(a=8,\ c_7=c_8\), both proper, proper raw 6,
and nonconstant affine \(m\) with no actual \(R\) zero.
We prove that at **every** extension of a normalized fifth-adic
place to the actual coefficient field,
\[
                              v_5(c_6/c_8)\ge-1 .
\]
It follows that \(c_6/c_8\) is algebraic and that its projection
from this exact real tableau chart is finite. No value in the
remaining place range is excluded here, and no other allocation
or unrestricted stage-count conclusion is made.

## 1. Original equations in first-clean units

Let \(a_0,t_0\) be the two original proper Gauss clean clocks,
with \(a_0=c_8\); both are roots of the shifted \(L_7\).
Use numerical units \(a_0=1\) in the following local equations
by dividing clocks by \(a_0\); retain \(a_0,t_0\) as symbols
for the original Gauss roots. Write \(r,e,y,w,1\) for the five
actual live \(R\) donor clocks at raws 3–7 in these units.
Put \(s_0=r+e,\ b_0=re,\ p=s_0/y\). The first-three ratio gives
\(y=b_0s_0/(6b_0-s_0^2)\); in particular
\(p=6-s_0^2/b_0\) and \(\theta=p/(2p-3)\).
Use
\[
 \begin{gathered}
 S(X)=X^4/4-s_0X^3/3+b_0X^2/2,\qquad
 q(X)=X(X-r)(X-e)(X-y),\\
 R_*=G_6/q(w),\qquad
 F_w=S(w)+R_*q(w),\qquad
 g=5-7w,\quad h=2-3w,\quad k=5w-3,\quad j=1-2w .
 \end{gathered}
\]
Here \(G=\Delta\nu-S\) is the actual marked field of the earlier
proof, not a nominal Gauss polynomial. These formulas are
covariant under the change of units: \(S,q,G\) are rescaled
by the fourth power of the clock scale; \(\theta,R_*\) do not
change. The earlier affine fit \(Tq=S_1(C)G+\mu Cq\) has
\(S_1(X)=(2\theta-4)X/5+(1-\theta/5)y,\ \mu=\theta/10\).

There are two exact scalar identities needed here.
First the genuine grade-six field \((C-wI)(C-I)G\) has zero
actual read at clean raw 8: \(G\) is zero through 5 except for
the omitted \(s\), whose actual tap \(A_{8s}=0\); the clock
factors kill both actual donors 6,7, and the clean has zero
diagonal. Its scalar model is \(-(X-w)(X-1)S\) and its
true grade-seven discrepancy is zero at the clean. Thus
\(\int_0^1(X-w)(X-1)S=0\), or, by integrating its three
monomials,
\[
                         14h s_0+21k b_0=3g .              \tag{1}
\]
Second, the actual raw-6 \(K_Tq_0\) and \(Tq\) comparisons,
with \(\delta_6=(1-w)/2\), give
\[
 R_*=\frac{1-w}{1-3w+2y},\qquad
 \frac{1-w}{2}=S_1(w)R_*+\mu w,\qquad
                  2j s_0+g\bigl(hp-3(1-w)\bigr)=0 .       \tag{2}
\]
In fact the first comparison is
\(\delta_6(1-R_*)=-(w-y)R_*\), and \(1-w\ne0\) earns
the denominator. Clearing the second comparison gives
\(2\theta(1-2w)y+5-(12+5\theta)w+7(1+\theta)w^2=0\);
use \(\theta=p/(2p-3)\) and \(s_0=py\) to obtain the last form.

The forced affine root \(\rho\) in the present units satisfies
\[
           \rho=w+\frac{(3\theta+2)F_w}
                              {(1-w)^2w(1/4+R_*)}.          \tag{3}
\]
All these divisions are paid by the original proper-sixth
donor and nonconstant-root proof. At the actual tied donor 7,
\(\delta_7=0\) and the earlier input
\(G-R_*q\) is zero through 6. Thus \(TG_7=R_*Tq_7\).
The actual advancing laws give
\[
  D_7=1-y-(R_*-1)S_1(1),\qquad
  G_7=\frac{(R_*-1)\mu q(1)}{D_7},\qquad F_1=S(1)+G_7 .   \tag{4}
\]
In particular \(D_7\ne0\) is earned by
\((R_*-1)\mu q(1)\ne0\): the earlier \(R\) labels are distinct
from this **actual** tied \(R\) donor.

The exact monic nominal numerator is
\(P_{\rm G}(X)=L_7^{\rm mon}(X)/[(X-a_0)(X-t_0)]\), a degree-five
polynomial (not a rational denominator in any actual input).
The regular \(v=G_{\rm nom}/m\) law and the true \(\Delta\nu\)
values on the three actual donors give a common nonzero
\(\eta\) with
\[
 \begin{split}
 P_{\rm G}(a_0 w)&=\eta(w-\rho)F_w,\\
 P_{\rm G}(a_0 y)&=\eta(y-\rho)S(y),\\
 P_{\rm G}(a_0)&=\eta(1-\rho)F_1 .
 \end{split}                                                 \tag{5}
\]
The last equality is the original **donor raw 7** at that
numerical clock; it would not hold with the true zero pure
value of the distinct clean raw 8. These profile identities
are separate from the actual clean quadrature used in (1).

## 2. A large fifth-adic pole would force two incompatible bounds

Fix an extension of the fifth-adic valuation and normalize
\(v(5)=1\). Suppose \(\alpha=-v(w)>1\). Write \(O_{\ge d}\)
for a term of valuation at least \(d\), similarly \(O_{>d}\).
All the finite expansions below are field identities with
higher-valuation remainders, using
\((1-z)^{-1}=1+z+z^2/(1-z)\) at \(v(z)>0\). No discrete
value group is assumed.

Let \(z=s_0/g\). Equations (1), (2) and \(s_0^2=(6-p)b_0\)
give
\[
       h(21kg+28j)z^2-(42kh+6j)z+9k=0.                    \tag{6}
\]
Indeed \(6-p=(-3k+2jz)/h\) from (2), and
\(21 k b_0=g(3-14h z)\) from (1).
Here \(v(g)=v(h)=v(j)=-\alpha,\ v(k)=1-\alpha\), so all
these divisions are valid. The three coefficients in (6)
from constant to leading have valuations
\(1-\alpha,\ 1-2\alpha,\ 1-3\alpha\): for example
\(v(kg)=1-2\alpha<v(j)\), and likewise for \(kh\).
If \(v(z)>\alpha\) the constant would have uniquely lowest
valuation; if \(v(z)<\alpha\) the quadratic term would.
Thus \(v(z)=\alpha\), and \(s_0\) is a unit.

Equation (2) gives \(p-1=(1-2jz)/h\), so \(v(p-1)\ge\alpha\)
and \(v(b_0)=-1\) from \(6-p=5-(p-1)\). Dividing (1) by \(21w\)
gives
\[
        -2s_0+5b_0+1+(4s_0/3-3b_0-5/7)/w=0 .
\]
Reduction now gives \((s_0-1)^2=0\), i.e. \(s_0\equiv1\).
For its precise depth, expand
\[
    p-1=-\frac{1-4s_0/7}{3w}+O_{\ge 2\alpha},\qquad
    5b_0=\frac{s_0^2}{1-(p-1)/5}.
\]
Substitution into the last divided equation gives
\[
 (s_0-1)^2-
   \frac{s_0^2}{5w}\left(\frac{1-4s_0/7}{3}+3\right)
                       +O_{>\alpha-1}=0 .
\]
The drift coefficient at the residue \(s_0=1\) is
\(22/7\), a unit. Thus \(\beta:=v(s_0-1)>0\) satisfies \(2\beta=\alpha-1\).
Since \(y=s_0/p\), we have \(v(y-s_0)\ge\alpha\) and
\(v(1-y)=\beta\).

Next (2) gives
\(R_*-1/3=2(1-y)/[3(1-3w+2y)]\) of valuation
\(\alpha+\beta\); \(1/4+R_*\) thus has the unit residue \(7/12\).
The two polynomial expansions at \(w\) give
\[
 \frac{F_w}{w^4}
   =\frac14+R_*-\frac{s_0/3+R_*(s_0+y)}{w}
                                   +O_{\ge 2\alpha-1}.
\]
The remainder bound includes \(b_0/w^2\), since \(v(b_0)=-1\).
In particular \(v(F_w)=-4\alpha\). Expanding the denominator
in (3) and \(\theta+1=3(p-1)/(2p-3)\) gives, respectively,
\[
 \begin{aligned}
  \frac{F_w}{(1-w)^2w(1/4+R_*)}
       &= w+2-\frac{4(2s_0+y)}7+O_{\ge\alpha-1},\\
  3\theta+2&=-1+\frac{3(1-4s_0/7)}w+O_{\ge2\alpha}.
 \end{aligned}
\]
Thus the large term in \(\rho\) cancels and
\[
            \rho=1+\frac{4(y-s_0)}7+O_{\ge\alpha-1}.
\]
In particular \(v(1-\rho)\ge\alpha-1\),
\(v(y-\rho)=\beta\), and \(v(w-\rho)=-\alpha\).

All original shifted Gauss roots are fifth-adic integers and
units. Indeed the centered equation is
\(Y(429Y^6-693Y^4+315Y^2-35)=0\), with leading unit and
reduction \(Y^5(4Y^2+2)\); \(Y=-1\) is not a root of that
reduction. Hence \(a_0\) is a unit and \(P_{\rm G}\) is
monic integral. At the actual nonintegral \(a_0 w\) its
valuation is \(-5\alpha\), and (5) gives \(v(\eta)=0\).
At the integral \(a_0 y\) its valuation is nonnegative.
But \(S(y)\) has valuation \(-1\) by the term \(b_0 y^2/2\),
and \(v(y-\rho)=\beta\). The second (5) therefore requires
\(\beta\ge1\), i.e. \(\alpha\ge3\).

For the outgoing donor at clock one, the cancellation in
\(F_1\) must be kept. Let \(e_0=1-y\) with \(v(e_0)=\beta\).
From \(\theta=-1+O_{\ge\alpha}\),
\[
   S_1(1)=-6e_0/5+O_{\ge\alpha-1},\qquad
   D_7=e_0/5+O_{\ge\alpha-1},\qquad
   (R_*-1)\mu=1/15+O_{\ge\alpha-1}.
\]
The relative error in \(D_7\) has valuation at least
\(\alpha-\beta=(\alpha+1)/2>1\), and the numerator's
relative error is at least \(\alpha\).
Since \(q(1)=(1-s_0+b_0)e_0\) and
\(v(1-s_0+b_0)=-1\), (4) gives
\[
  G_7=(1-s_0+b_0)/3+O_{\ge\beta},\qquad
  F_1=7/12-2s_0/3+5b_0/6+O_{\ge\beta}.
\]
The residue of \(F_1\) is \(1/12\ne0\) by \(s_0\equiv1\)
and \(5b_0\equiv1\). The last (5) now forces
\(v(P_{\rm G}(a_0))\ge\alpha-1\ge2\).

In fact \(v(P_{\rm G}(a_0))\le1\).
In the centered Gauss polynomial the two nonzero-residue
roots \(4Y^2+2=0\) are simple and unit-separated from all
others. Of the five roots reducing to zero, one is literal
center \(Y=0\); any other with positive valuation must have
valuation \(1/4\), by comparing \(-693Y^4\) with \(-35\).
With \(\pi^4=5\), the polynomial of the six noncentral roots
at \(Y=\pi Z\), divided by 5, reduces to \(2(Z^4-1)\).
Its four simple roots lift in the algebraic fifth-adic
closure with distinct, nonzero residues. Thus the five
clustered roots have pairwise differences of valuation
exactly \(1/4\). The monic \(L_7\) derivative at any root
has valuation at most \(4/4=1\); dividing by the other
omitted-root factor \(a_0-t_0\) cannot increase it.
This contradicts the bound at the actual Gauss role.
So \(\alpha>1\) is impossible.

## 3. Algebraicity and finite real projection, not total exclusion

For any actual candidate take the finitely generated field
of its tableau coefficients and needed witnesses over the
number field of the Gauss roots. If \(w=c_6/c_8\) were
transcendental over that base, extend it to a transcendence
basis, extend a fixed fifth-adic place by the weighted Gauss
valuation with \(v(w)=-2\) (equivalently give \(25w\) weight
zero), and extend this valuation algebraically to the
coefficient field. All original scalar identities remain
true there. The proved universal bound on extending places
would fail. Thus \(w\) is algebraic.

For each of the finitely many original Gauss clean roles,
the set of actual candidate \(w\) is semialgebraic: take
the entries of the original real tableau and the real
witnesses for \(\xi,m\) and the cyclic spaces. Tree conditions
through order fourteen are finitely many polynomial
equalities; ranks and the stated nonzero weights/support
are finite minor and sign tests (one can take a finite
union over physical supports). The pure spaces are finite
rooted-error spans. Zero dimension of the maximal invariant
part of \(M_4\) is a finite linear rank test, using
\(u,Cu,\dots,C^{19}u\in M_4\); higher powers follow by
Cayley--Hamilton. Cyclic span equalities and regularity
\(m(c_i)\ne0\) on \(R\) are likewise finite algebraic
conditions with witnesses. Include \(w c_8=c_6\), \(c_8\ne0\).
Projection to \(w\) is therefore semialgebraic. Since it
consists only of algebraic real numbers, it contains no
interval and is finite. No numerical candidate list or
exclusion at the remaining values is claimed. Other
allocations and extending places with \(v(w)\ge-1\) have
not been excluded. No numerical replay was run.
