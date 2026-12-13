# Valuation cuts for the five proper non-Gauss cleans in the tight one-line core

**Scope and remaining cases.** Retain the exact real ordinary
order-fourteen width-twenty chart of the
[tight five-clean theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-five-clean-gauss/README.md).
The original ranks are
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(f_5=3\).
There is a maximal clock-invariant line \(U\subset M_4\)
on the single forward clock \(\tau\ne1\), the original
\(M_2=\mathbb Rq\) has \(q\notin U\) and \(q|_\tau\in U\),
some numerical \(q\)-pool is live, and \(g\) is visible on
the off-\(\tau\) support of \(q\). This gives exactly thirteen
off-core supported raws, two \(\tau\) raws and five distinct
ordinary weighted exterior raws (cleans), with no ghost.
We restrict here to non-Gauss and **all five clean clocks
nonzero**, and use the preceding factorization
\[
 BD=XW_\lambda\ell,\qquad
 W_\lambda=H_*-\lambda L_7,\quad H_*=(L_6+L_7)/X,\quad
 0\ne\ell\in\mathcal P_1 .
 \tag{1}
\]
\(B\) is the monic clean hull, \(D=(X-\tau)P\) is the original
cubic contrast, and \(L_j\) are shifted Legendre polynomials
normalized at one. The theorem below leaves only algebraic
\(\lambda\ne0\) with \(v_7(\lambda)=1\),
\(v_7(14+\lambda)\ge6/5\), and the unique far root a clean
other than the first, at every place over seven. This remains
open here, as does the non-Gauss allocation with weighted
literal origin. There is no claim concerning other core
ranks, fifth ranks, or the unrestricted stage bound.

## 1. Two forward reads and the actual latest reverse read

Use the [original visible exterior cut](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-exterior-cut/README.md):
\(g_i=P(c_i)\) on the off-core supported raws,
\(b\odot g=q L(C)\) for \(\deg L\le1\),
and the genuine weighted exterior axes are in \(E_7\),
with \(F_7\) vanishing at their raws. For \(Q\in\mathcal P_2\)
the original input \((DQ)(c)-(C-\tau I)Q(C)g\) is in
\(E_6\) (scalar degree at most six, pure grade at most
\(3+1+2=6\)). It is zero on the \(q\)-supported off-core
raws and both core raws; thus it is supported on the
five actual cleans. Its advanced scalar model is
\(J[DQ]\) with \(Jf(x)=\int_0^x f\), and the true pure
error is in \(F_7\).

Let \(r,s,t\) be the clocks of the physically first,
second and last cleans. The two inputs with \(Q=X-r\)
and \(Q=X(X-r)\) vanish through the first clean.
The input with \(Q=(X-r)(X-s)\) vanishes through the
second. These are actual zeros before lower triangular
reads, including any live diagonals. They give
\[
 \int_0^r D(X)(X-r)X^j\,dX=0\quad(j=0,1),\qquad
 \int_0^s D(X)(X-r)(X-s)\,dX=0 .
 \tag{2}
\]
There is no ordering assumption on the numerical clocks.

In the other direction put \(S=(X-t)D\), of degree at
most five, and take the original covector
\[
 b\odot S(c)-q(C-\tau I)(C-tI)L(c).
\]
It is supported on the cleans strictly before the last
clean, and so its transpose advance reads zero at
that last raw. The scalar reverse primitive error is in
\(M_6=\operatorname{Ann}E_7\): pair with \(E_7\), use
\(A E_7\subset E_8\) and \(5+8=13\) on the advanced
test, then Fubini and \(6+7=13\) on the scalar primitive
\(\int_X^1 S\). The signed correction is in \(M_5\)
(its clock multiplier of \(q\) has degree at most three),
so its advance is also in \(M_6\). The true last clean
axis in \(E_7\) kills this error, and its ordinary weight
is nonzero. Hence
\[
                         \int_t^1 (X-t)D(X)\,dX=0 .
 \tag{3}
\]
Nothing here erases physical taps or requires either
ordinary-weight positivity or distinct clocks outside the
five clean labels.

## 2. Every place with \(v(\lambda)\le0\) is impossible

Use \(v(7)=1\). If \(\lambda\ne0\), \(W_\lambda\) has
degree seven and its monic complement to the five clean
factors is \((X-u)(X-v_*)\), where the two omitted roots
are counted with multiplicity. From (1) we may thus
take \(D=X(X-u)(X-v_*)\ell\) up to a nonzero scalar.
At any place where \(u/r,v_*/r\) are integral, write
\[
 U_1=(u+v_*)/r,\quad V_1=uv_*/r^2,\quad
 T(Y)=Y^2-U_1Y+V_1,\quad Y=X/r .
\]
For \(\ell(rY)=\alpha+\beta Y\), the first two
moments of (2) read
\(\alpha A_0+\beta A_1=\alpha A_1+\beta A_2=0\), where
\[
 A_j=\int_0^1Y^{j+1}(Y-1)T(Y)\,dY,\quad
 A_0=(-3+5U_1-10V_1)/60,\quad
 A_1=(-2+3U_1-5V_1)/60 .
\]
All but the monic degree-six term of the \(A_2\) integrand
integrate to integral numbers, so \(v(A_2)=-1\).
Consequently \(\alpha\ne0\) and
\(\gamma=\beta/\alpha=-A_1/A_2\) belongs to the field of
\(\lambda\) and the actual roots, even if the original
real coefficients of \(\ell\) do not. This pays all use of
the valuation on the affine ratio. We have \(v(\gamma)\ge1\),
and reduction of the two first equations gives
\[
 \overline{V_1}=4\overline{U_1}-1,\qquad
                  \overline{\gamma/7}=1-\overline{U_1}.
 \tag{4}
\]
For the second relation use \(7A_2\equiv1\) and
\(A_1\equiv U_1-1\) after the first relation.

If \(v(\lambda)<0\), divide \(W_\lambda\) by \(-\lambda\).
The leader is a unit and the reduction is that of
\(L_7(X)=P_7(2X-1)\), namely \(2X^7-1\).
Thus every root is integral (a negative-valuation root
would leave the top power uniquely lowest), and every
root reduces to \(1/2\). Therefore \(U_1\equiv2\) and
\(V_1\equiv1\), contrary to (4).

Suppose \(v(\lambda)=0\). Here
\[
 \overline{L_7}=2X^7-1,\qquad
 \overline{L_6}=1,\qquad
 \overline{H_*}=2X^6 .
\]
These follow, for instance, from the explicit coefficient
lists below and \(H_*=(L_6+L_7)/X\). Hence the reduction
of \(W_\lambda\) is \(2X^6-\bar\lambda(2X^7-1)\).
Its leader is a unit and its constant coefficient is
nonzero, so every root is integral and nonzero in
residue. The reciprocal residue roots satisfy
\[
                      Z^7+(2/\bar\lambda)Z-2=0.
\]
The unit linear term makes this polynomial separable.
Its seven roots form an affine \(\mathbb F_7\)-line:
take one reciprocal root \(Z_0=1/\bar r\);
differences are the roots of \(Z^7+(2/\bar\lambda)Z\),
and one nonzero difference times \(\mathbb F_7\)
is its full zero set. In particular the seven actual
root residues are distinct. In labels relative to \(r\)
we can write \(\bar r/\bar x_i=1+i w\) for
\(i\in\mathbb F_7\), with \(w\ne0\). We have
\(w\notin\mathbb F_7\), since otherwise one of these
seven reciprocals would be zero. Let \(p,q\)
be the omitted indices, and \(j\) the second clean
index, all distinct and nonzero. These are labels in
the residue line, not assignments by numerical ordering.

Put \(\sigma=s/r\). The last moment of (2), in the
variable \(Y\), has integrand
\(Y(Y-1)(Y-\sigma)T(Y)(1+\gamma Y)\).
Only its highest term can contribute a denominator
seven; its residue contribution is
\(\overline{\gamma/7}\bar\sigma^7\).
All lower terms with a factor \(\gamma\) vanish in
residue. The integral without \(\gamma\) is
\[
 -\sigma^6/30+(1+U_1)\sigma^5/20
                   -(V_1+U_1)\sigma^4/12+V_1\sigma^3/6 .
\]
Divide by the unit \(\sigma^3\), multiply by \(60\),
and substitute (4). In residue the resulting quartic
is exactly
\[
   (\bar\sigma-1)^2
    [\,4(1-\bar U_1)\bar\sigma^2
         +(6-\bar U_1)\bar\sigma+4+5\bar U_1\,]=0 .
\]
The quadratic factor must vanish. Write
\(T_0=2+(p+q)w\), \(D_0=(1+pw)(1+qw)\).
The original residue roles give
\(\bar U_1=T_0/D_0\), \(\bar V_1=1/D_0\),
\(\bar\sigma=1/(1+jw)\). All denominators are units by
the reciprocal-root construction. The first relation
of (4) gives \(D_0=4T_0-1\). Multiplying the quadratic
by \(D_0(1+jw)^2\) gives
\[
 4(D_0-T_0)+(6D_0-T_0)(1+jw)
                   +(4D_0+5T_0)(1+jw)^2
     = jw(2T_0+3jw).
\]
Thus \(4+[\,2(p+q)+3j\,]w=0\). The bracket is in
\(\mathbb F_7\); if zero it contradicts \(4\ne0\), and
otherwise it forces \(w\in\mathbb F_7\). This is impossible.

No algebraicity of the tableau was used. If \(\lambda\)
is transcendental, choose the Gauss extension of \(v_7\)
on \(\mathbb Q(\lambda)\), taking the minimum coefficient
valuation on polynomials in the indeterminate \(\lambda\)
and extending to quotients. It gives \(v(\lambda)=0\).
Extend the place to the field generated by the actual
algebraic \(W_\lambda\) roots over \(\mathbb Q(\lambda)\).
The normalized affine coefficient above already lies in
that field. This contradiction forces algebraicity.
For algebraic nonzero \(\lambda\), the arguments hold at
every place above seven, so only strictly positive
\(v(\lambda)\) can remain.

## 3. Positive valuation and the placement of the far root

For the Newton calculation the coefficient lists in
ascending degree are
\[
\begin{split}
 L_7&=(-1,56,-756,4200,-11550,16632,-12012,3432),\\
 H_*&=(14,-336,2520,-8400,13860,-11088,3432).
\end{split}
\]
They follow by expanding
\(L_n=\sum_k(-1)^{n-k}\binom nk\binom{n+k}k X^k\)
and using the defining sum for \(H_*\).
Let \(\nu=v(\lambda)>0\) and \(d=v(14+\lambda)>0\).
For nonzero \(\lambda\) the \(W_\lambda\) coefficient
valuations in degrees \(0,1,\ldots,7\) are
\(d,1,1,1,1,1,0,\nu\): the \(H_*\) coefficients in
degrees one through five have valuation exactly one,
while the corresponding \(\lambda L_7\) terms have
strictly higher valuation. The degree-six term is a
unit, and the top coefficient has valuation \(\nu\).
The segment from \((6,0)\) to \((7,\nu)\) gives a single
far root \(f\) of valuation \(-\nu\). If \(d\le6/5\),
the first segment is \((0,d)\) to \((6,0)\), since at
degree one it has height \(5d/6\le1\) (with equality
only at the tie) and at degrees two through five the
points lie strictly above it. Thus the six small
roots have valuation \(d/6\). If \(d>6/5\) is finite,
the segments go through \((1,1)\): their slopes are
\(1-d\) and \(-1/5\). This gives one small root of
valuation \(d-1\) and five of valuation \(1/5\).
For \(d=+\infty\) the constant vanishes, so the first
root is exactly zero and the remaining small segment
starts at \((1,1)\). When \(\lambda=0\) there is no far
root and the degree-six hull \(H_*\) has six small
roots of valuation \(1/6\).

When \(d<6/5\), normalize by any small root \(r\):
the scaled polynomial \(W_\lambda(rY)\), divided
by its degree-six coefficient, reduces to \(Y^6-1\).
Indeed the constant and degree-six terms are the only
surviving coefficients by the strict polygon, and
\(Y=1\) is an actual root. If a far root is present,
its normalized factor times the original leading
scalar reduces to a nonzero constant, since \(v(f/r)<0\).
Thus the six small root ratios reduce distinctly to
\(\mathbb F_7^\times\) by the squarefree reduction.
This also holds for \(\lambda=0\) with \(d=1\).
No such distinctness is asserted for the tied polygon.

### Far root omitted, or \(\lambda=0\)

All five cleans are now small. Up to a nonzero scalar
\(D=X(1-X/f)(X-u)\ell\), with \(u\) the other omitted
small root; for \(\lambda=0\) omit \(1-X/f\) and
let \(u\) denote the single omitted root.
Equation (3) is linear on the two coefficients of
\(\ell\). Its constant and linear coefficient moments
reduce to \(1/4,1/5\), since \(t,u\) and \(1/f\) have
positive valuation, with \(1/f=0\) in the fixed case,
and the integrand degree before integration is at most
five. In particular the constant coefficient of
\(\ell\) is nonzero, and after normalization
\(\ell=1+\theta X\), the ratio \(\theta\) is in the
actual clock field, is a unit and is congruent to
\(-5/4\). Thus again no real coefficients have
been assigned a valuation without a field formula.

For \(a=v(r)>0\), put \(z=u/r\), \(\epsilon=r/f\)
(zero in the fixed case), and \(\gamma=\theta r\).
Then \(v(\gamma)=a\), \(v(\epsilon)=a+\nu\) for a
finite far root. In scaled \(Y=X/r\), the first
moment is the integral on \([0,1]\) of
\[
             Y(Y-1)(1-\epsilon Y)(Y-z)(1+\gamma Y).
\]
Its primitive denominators are units. If \(v(z)<0\),
divide by \(-z\) before reduction, obtaining moment
\(-1/6\); if \(v(z)>0\), including \(z=0\), the
moment reduces to \(-1/12\). Thus \(z\) is a
unit, and the reduced moment \((2z-1)/12\) gives
\(\bar z=4\). The second first-row moment has one
possibly nonintegral-denominator term,
\(-\epsilon\gamma/7\); the other terms reduce to
\((5\bar z-3)/60=-1/120\) in residue. This is a unit
and equals \(-1\) modulo seven. Consequently the
fixed case \(\epsilon=0\) is impossible. Otherwise
we must have \(\nu+2a=1\) and
\(\overline{-\epsilon\gamma/7}=1\).
In particular \(\nu<1\), hence \(d=\nu\) and \(a=\nu/6\)
by the strict Newton segment. This fixes
\(\nu=3/4,\ a=1/8\).

For the second clean put \(\sigma=s/r\); its
residue is nonzero and distinct from \(1,4\) by the
strict scaled reduction. The final moment of (2)
now has integrand
\[
       Y(Y-1)(Y-\sigma)(1-\epsilon Y)(Y-z)(1+\gamma Y).
\]
The top primitive term contributes
\(\bar\sigma^7\). The remaining residue integral is
\(-\bar\sigma^5/20+(1+\bar z)\bar\sigma^4/12
-\bar z\bar\sigma^3/6\). With \(\bar z=4\) the sum
is
\(\bar\sigma^3(\bar\sigma^4+\bar\sigma^2+\bar\sigma+4)
=\bar\sigma^3(\bar\sigma-1)^3(\bar\sigma-4)\),
which is nonzero. This excludes every far-omitted case.

### Far root a clean

If \(r=f\), the two omitted roots are small. Their
ratios to \(r\) reduce to zero, violating (4).
If \(r\) is small and \(d<6/5\), both omitted
ratios \(a_1,a_2\) are distinct elements of
\(\mathbb F_7^\times\setminus\{1\}\). Relation (4)
says \((a_1-4)(a_2-4)=1\). But the possible
\(a_1=2,3,5,6\) give \(a_2=0,3,5,1\)
respectively, while \(a_1=4\) cannot occur in the
equation. None is allowed.

Thus a possible non-Gauss all-proper allocation has
nonzero algebraic \(\lambda\), \(d\ge6/5\),
and the far root is a clean later than the first
at every place over seven. In particular \(\nu=1\):
if \(\nu<1\) then \(d=\nu\), and if \(\nu>1\) then \(d=1\).
The tied and ultrasmall subcases for this placement
are left open. No part of the weighted literal origin
allocation is decided by this proof. No checker or
numerical role list has been run.
