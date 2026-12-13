# The five-proper non-Gauss allocation in the tight visible one-line core is impossible

**Scope.** Take the exact real ordinary order-fourteen
width-twenty chart of the
[tight five-clean theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-five-clean-gauss/README.md)
with original ranks \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(f_5=3\), maximal clock-invariant \(U\) a line in \(M_4\) at
forward clock \(\tau\ne1\), true \(M_2=\mathbb Rq\) with
\(q\notin U,\ q|_\tau\in U\), some numerical \(q\)-pool live,
and original cubic \(g\) visible on its off-core support.
There are thirteen such supporting raws, two core raws
and five actual ordinarily weighted exterior raws off
\(\tau\) (cleans); no ghost. Assume the five distinct
clean clocks are **all nonzero and non-Gauss**. This
excludes precisely that allocation. A clean at the
weighted literal origin is outside the proof.

## 1. Actual inputs in the last valuation case

The [prior valuation cuts](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-five-proper-valuations/README.md)
leave only algebraic nonzero \(\lambda\) with, at a place
over seven normalized by \(v(7)=1\),
\[
       v(\lambda)=1,\qquad d=v(14+\lambda)\ge6/5.
\]
Here \(W_\lambda=H_*-\lambda L_7\) is the exact
non-Gauss polynomial of the tight five-clean theorem.
The far root \(f\) of \(W_\lambda\) has \(v(f)=-1\),
and is one of the actual cleans, but not the first in
physical order. Its two omitted roots \(u,v_*\) are
therefore small, with strictly positive valuations,
allowing a root exactly zero. The exact hull identity
\(BD=X W_\lambda\ell\) with the five actual clean
factors \(B\) gives, up to a nonzero common scalar,
\[
              D=X R \ell,\qquad R=(X-u)(X-v_*),
                  \qquad 0\ne\ell\in\mathcal P_1.
\]
The omitted roots need not have distinct reductions.

Write \(r,t\) for the numerical clocks of the
physically earliest and latest cleans, respectively.
The prior valuation proof uses the original \(D=(X-\tau)P\),
\(g_i=P(c_i)\) on the off-core supported raws, and
\(b\odot g=qL(C)\) with \(\deg L\le1\).
For \(Q=X-r,X(X-r)\), the actual grade-six inputs
\((DQ)(c)-(C-\tau I)Q(C)g\) vanish off the cleans and
through the first clean. The true \(F_7\) error vanishes
at that weighted exterior row. Thus we have the two
forward moments of \(D(X)(X-r)X^j\) on \([0,r]\),
\(j=0,1\).

The latest signed input is precisely
\[
       b\odot ((X-t)D)(c)-q(C-\tau I)(C-tI)L(c).
\]
It vanishes at both core raws and on all \(q\)-supported
off-core raws. On the remaining cleans it has only the
ordinary entries \(b_i(c_i-t)D(c_i)\), so its support
is strictly before the actual latest clean, even if
the numerical value \(t\) occurs elsewhere. A transpose
read there is zero by triangularity. The true scalar
primitive error is in \(M_6\) by Fubini with degrees
\(5+8=6+7=13\); the signed subtraction has clock
multiplier degree at most three over \(q\), so belongs
to \(M_5\) and advances into \(M_6\). The latest
actual \(E_7\) axis annihilates that error and has
nonzero ordinary weight. This pays the complete numerator
support and the moment
\[
                   \int_t^1 X(X-t)R(X)\ell(X)\,dX=0 .
 \tag{1}
\]

## 2. The latest reverse moment fixes the affine scale

Let \(J_j=\int_t^1 X^{j+1}(X-t)R(X)\,dX\) for \(j=0,1\).
If \(t\) is small, all of \(t,u,v_*\) vanish in residue;
the moments reduce to \(1/5,1/6\), respectively.
The integrand degrees four and five introduce only
unit primitive denominators.

If \(t\) is far, it is the unique far root, so \(v(t)=-1\).
Set \(\Sigma=u+v_*\) and \(\Pi=uv_*\); both have
positive valuation (zero is allowed). The exact
integrals from zero to the lower endpoint \(t\) are
\[
 \begin{split}
 \int_0^t X(X-t)R(X)\,dX
    &=-t^5/20+\Sigma t^4/12-\Pi t^3/6,\\
 \int_0^t X^2(X-t)R(X)\,dX
    &=-t^6/30+\Sigma t^5/20-\Pi t^4/12 .
 \end{split}
\]
In each row the highest lower-limit power of \(t\) is
the unique lowest-valuation term, with orders \(-5\)
and \(-6\); all displayed denominators are units.
The corresponding integrals from zero to one have
valuation at least \(-1\), since their coefficient
dependence on \(t\) is affine with otherwise integral
coefficients and unit primitive denominators.
Thus \(v(J_0)=-5\) and \(v(J_1)=-6\), without any
required cancellation among coefficients.

In both cases \(J_1\ne0\). Equation (1) proves that
the constant coefficient of \(\ell\) is nonzero and
permits the normalization \(\ell(X)=1+\theta X\)
with \(\theta=-J_0/J_1\) in the field of the actual
clocks and \(\lambda\). Its valuation is zero if
\(t\) is small and one if \(t\) is far. This use of
the place does not require the original real affine
coefficients or tableau entries to be algebraic.

## 3. Contradiction at the actual earliest small clock

The small-root Newton polygon has six roots of
valuation \(1/5\) at \(d=6/5\). For \(d>6/5\)
there are five of valuation \(1/5\) and one of
valuation greater than \(1/5\), possibly the root
zero when \(d=+\infty\). These are the paid segments
of the prior proof.

The first clean \(r\) is nonzero and small. Put
\(\gamma=\theta r\), which has positive valuation by
§2. If \(v(r)>1/5\), both omitted roots have valuation
\(1/5\). Scaling \(X=rY\) and dividing \(R(rY)\)
by \(uv_*\) makes it reduce to \(1\), since both
\(r/u\) and \(r/v_*\) have positive valuation.
The first forward moment then reduces, after the
nonzero scaling factors, to
\(\int_0^1Y(Y-1)\,dY=-1/6\). Its degree before
integration is at most five, so all primitive
denominators are units. This is impossible.

It remains \(v(r)=1/5\). Both omitted ratios
are integral. Write \(U_1=(u+v_*)/r,\ V_1=uv_*/r^2\).
The exact two forward equations from §1 become
\(A_0+\gamma A_1=A_1+\gamma A_2=0\), with
\[
 A_j=\int_0^1Y^{j+1}(Y-1)(Y^2-U_1Y+V_1)\,dY .
\]
Here \(v(A_2)=-1\) by its sole monic degree-six term,
and \(A_0,A_1\) are integral. Thus \(v(\gamma)\ge1\).
If \(t\) were small, §2 would give \(v(\gamma)=1/5\).
Therefore \(t=f\) and \(v(\gamma)=6/5\).
Both \(\gamma A_1\) and \(\gamma A_2\) now have positive
valuation. Using the already paid explicit moments
\[
 A_0=(-3+5U_1-10V_1)/60,\qquad
 A_1=(-2+3U_1-5V_1)/60
\]
in the residue system \(\bar A_0=\bar A_1=0\)
gives \(\bar U_1=1,\ \bar V_1=3\).

On these same tied or deeper polygons, normalize
\(W_\lambda(rY)\) by its degree-six coefficient.
Only degrees zero, one and six can survive:
in unscaled \(W_\lambda\) their coefficient
valuations are \(d,1,0\), those in degrees two through
five are one, and the degree-seven coefficient has
valuation one. Since \(v(r)=1/5\), the reduction has
the form \(Y^6+kY+l\), with \(l=0\) for \(d>6/5\).
It has the root \(1\) from the actual \(r\) and the
two omitted ratio roots of \(Y^2-Y+3\).
These latter roots are distinct as the discriminant
is \(3\ne0\) in characteristic seven. Reducing
\(Y^6\) modulo \(Y^2-Y+3\) gives \(2Y+4\):
successive reductions for \(Y^2,Y^3,Y^4,Y^5\) are
\(Y-3,\ 5Y+4,\ 2Y+6,\ Y+1\).
Divisibility therefore forces \(k=-2,l=-4\).
But the value at \(1\) is then \(1-2-4=2\) in
characteristic seven, contrary to the actual root.

## 4. Exact allocation dispatch

The prior valuation proof excludes transcendental
\(\lambda\), valuations \(v(\lambda)\le0\), the fixed
\(\lambda=0\) case, a far root omitted or first, and
the shallow positive polygon when the far root is a
later clean. The only surviving all-five-proper
non-Gauss allocation was the far-later tied or
deeper case of §§1–3, now excluded. This dispatch
does not include the weighted literal-origin
non-Gauss allocation, independent core restriction,
all-zero signed pool, or any other rank tuple.
No computation or unrestricted stage-count conclusion
is asserted.
