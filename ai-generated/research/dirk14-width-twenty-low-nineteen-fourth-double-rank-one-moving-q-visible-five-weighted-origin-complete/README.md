# The weighted literal-origin allocation in the tight five-clean one-line DIRK14 core

**Exact scope.** Take the real ordinary order-fourteen,
width-twenty cell of the [tight five-clean theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-five-clean-gauss/README.md),
with original ranks \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\)
and \(f_5=3\). The maximal clock-invariant subspace \(U\)
of \(M_4\) is a line at the single forward clock
\(\tau\ne1\); the genuine \(M_2=\mathbb Rq\) satisfies
\(q\notin U,\ q|_\tau\in U\) (restriction extended by zero).
There is some nonzero numerical \(q\)-pool, and the
original cubic \(g\) is visible on
\(H=\{i:c_i\ne\tau,\ q_i\ne0\}\).
Thus there are thirteen \(H\) raws, two core raws and
five ordinary weighted exterior raws off \(\tau\), the
cleans. There is no ghost. We treat the distinct
non-Gauss allocation with the **weighted literal
first row at clock zero among the five cleans** and
four further proper (nonzero) clean clocks.

## 1. The true grade-six hyperplane on the five clean raws

Identify the space \(G\) of vectors supported on the
five clean coordinate axes with \(\mathbb R^5\).
The [original exterior cut, §5](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-exterior-cut/README.md#5-conditional-live-q-pool-refinement)
earns \(B_*:=M_6+CM_6=U\oplus q\mathcal P_5(C)\), of rank
seven and supported on the fifteen nonclean raws.
The genuine \(M_7=\operatorname{Ann} E_6\) has rank eight
and contains \(B_*\). Its restriction to the five clean
coordinates is nonzero: a clean axis \(e_i\in E_7\)
cannot be in \(E_6\). Otherwise \((C-c_iI)e_i=0\)
and the faithful \(E_7\) scalar split would force its
\(E_6\) scalar model multiplied by \(X-c_i\) to vanish.
Then the axis would be pure and its nonzero ordinary
weight would contradict the order pairing with the unit.
Thus the restriction of \(M_7\) to \(G\) has rank exactly
one, and \(E_6\cap G\) is four-dimensional.

For an actual \(m\in E_6\cap G\) let \(P_m\in\mathcal P_6\)
be its original grade-six scalar model. The
ordinary pairing against \(L_7\) is paid by \(6+7=13\)
and \(\int_0^1 P_m L_7=0\). This gives the exact hyperplane
\[
                   E_6\cap G
             =\left\{m\in G:\ \sum_{\rm clean\ i}
                                 b_i m_i L_7(c_i)=0\right\}.
 \tag{1}
\]
The defining form is nonzero because all five ordinary
weights and all five \(L_7(c_i)\) are nonzero in this
non-Gauss allocation. Consequently (1) is the full
actual space, not only an image of polynomial masks.
Pairing instead with every scalar polynomial through
degree six shows
\[
 P_m(X)=\sum_{\rm clean\ i}b_i m_i K_6(X,c_i),\qquad
 K_6(X,z)=\sum_{j=0}^6(2j+1)L_j(X)L_j(z).
 \tag{2}
\]
This uses \(\int_0^1 L_j(X)^2\,dX=1/(2j+1)\) for the
shifted Legendre \(L_j\).

Let \(r\) be the clock of the earliest **proper** clean
in physical order and \(S\) the monic hull of the
other three proper cleans, all physically later.
In (1) take \(m\) supported only on those three later
raws. In particular its coordinate at the true
weighted origin is zero. For a proper clean \(z\), the
tight theorem pays \(L_6(z)=(\lambda z-1)L_7(z)\), so
\(W_\lambda(z)=0\) for
\(W_\lambda=H_*-\lambda L_7\), \(H_*=(L_6+L_7)/X\).
The exact Christoffel--Darboux formula and this ratio give
\[
 \frac{K_6(X,z)}{L_7(z)}
 =\frac{7}{2}\frac{(\lambda z-1)L_7(X)-L_6(X)}{X-z}
 =-\frac{7}{2}
       \left[\frac{XW_\lambda(X)}{X-z}+\lambda L_7(X)\right].
\]
Writing \(a_z=b_i m_i L_7(z)\) on the three chosen true
raws, (1) is \(\sum a_z=0\); hence the last term cancels.
The polynomial \(\sum_z a_z S(X)/(X-z)\) has degree at
most one and ranges over all of \(\mathcal P_1\):
the two-dimensional coefficient map is injective on
evaluation at the three distinct labels. Every such
choice is realized by actual \(m\) because
\(b_i L_7(z)\ne0\). Thus the exact models of these actual
forward inputs form
\((XW_\lambda/S)\mathcal P_1\) in \(\mathcal P_6\);
the degree is at most \(8-3+1=6\).

The original \(Am\) read at \(r\) is zero by lower
triangularity, since all its actual support is
physically later. Its pure difference from the
primitive of \(P_m\) is in \(F_7\) and vanishes at
this actual weighted clean. Therefore
\[
           \int_0^r X^{1+j}\frac{W_\lambda(X)}{S(X)}\,dX=0,
                         \qquad j=0,1 .
 \tag{3}
\]
There is no ordering assumption on numerical clocks.
The original contrast factorization \(BD=XW_\lambda\ell\)
allows an arbitrary nonzero affine \(\ell\), but (3)
does not involve \(\ell\).

For comparison the true latest reverse moment is still
available. If \(t\) is the last clean, the original
covector \(b\odot((X-t)D)(c)-q(C-\tau I)(C-tI)L(c)\)
has support only on the earlier cleans; the actual
weighted origin is allowed there. It is zero on \(H\),
on the two core raws and at \(t\).
Its scalar degree is at most five, giving reverse
primitive error in \(M_6\) by \(5+8=6+7=13\).
The degree-three signed clock multiplier is in \(M_5\)
and advances into \(M_6\). The genuine latest \(E_7\)
axis therefore gives \(\int_t^1 (X-t)D(X)\,dX=0\).
This reverse moment is not needed for the exclusion
below.

## 2. The two forward moments at a place over seven

Use \(v(7)=1\). The exact coefficient and Newton
calculation of the
[five-proper valuation cut, §§2–3](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-five-proper-valuations/README.md)
concerns the polynomial \(W_\lambda\) itself, independently
of the placement of its selected roots. In particular
\(H_*=(14,-336,2520,-8400,13860,-11088,3432)\)
in ascending degree, and
\(\overline{H_*}=2X^6,\ \overline{L_7}=2X^7-1\).
We describe every root choice relevant to (3).

If \(\lambda\ne0\) and \(v(\lambda)\le0\), the leading
coefficient can be made a unit by dividing by
\(-\lambda\) when \(v(\lambda)<0\). In that case
the reduction is \(\overline{L_7}\); in the unit case
it is \(2X^6-\bar\lambda(2X^7-1)\).
All roots are integral in both cases by the unit leader,
and \(r\) is a unit by the nonzero residue constant.
The monic normalization of \(W_\lambda/S\) is an
integral quartic. The \(j=1\) integral of (3) has
a unique term \(r^7/7\) of valuation \(-1\) from its
monic degree-six integrand, all lower terms integral.
This is impossible. For transcendental \(\lambda\)
take the Gauss place on \(\mathbb Q(\lambda)\) with
\(v(\lambda)=0\) and extend to the actual root field
over \(\mathbb Q(\lambda)\), giving the same
contradiction. The models in (3) have no unknown real
affine coefficient to value.

If \(\lambda=0\), \(W_\lambda=H_*\) has degree six.
The complement \(W_\lambda/S\) has degree **three**,
with roots \(r\) and two omitted roots. All six roots
have valuation \(1/6\). After scaling \(X=rY\) their
ratios have distinct reductions \(\mathbb F_7^\times\):
the normalized polynomial reduces to \(Y^6-1\).
Write \(a,b\) for the two omitted ratios in residue,
so \(a,b\) are distinct and different from \(1\).
The first moment of (3) reduces to
\[
 \int_0^1 Y(Y-1)(Y^2-(a+b)Y+ab)\,dY=0.
\]
The coefficients of this moment are the reductions of
\((-3+5(a+b)-10ab)/60\). Thus
\(ab=4(a+b)-1\), or \((a-4)(b-4)=1\).
For \(a=2,3,5,6\) the putative \(b\) is respectively
\(0,3,5,1\), while \(a=4\) is impossible.
This exhausts the possible distinct nonzero residues
other than \(1\) and excludes \(\lambda=0\).

Now take \(\lambda\ne0\) with \(\nu=v(\lambda)>0\),
\(d=v(14+\lambda)>0\). The degree-seven Newton coefficients
have valuations \(d,1,1,1,1,1,0,\nu\).
There is one far root \(f\) of valuation \(-\nu\).
For \(d<6/5\) all six small roots have valuation \(d/6\)
and distinct scaled ratios in \(\mathbb F_7^\times\).
At \(d=6/5\) they all have valuation \(1/5\), with no
distinctness assertion; for \(d>6/5\), five have
valuation \(1/5\) and the unique ultrasmall root has
valuation \(d-1>1/5\). When \(d=+\infty\) this
ultrasmall root is exactly zero.
Indeed \(W_\lambda(0)=14+\lambda\); at \(\lambda=-14\)
its linear coefficient is \(-336-56\lambda=448\ne0\).
Thus \(W_\lambda\) has a simple zero there and
\(XW_\lambda\) a double zero. The physical origin
still counts as one clean, not as a removed factor
of \(S\), which uses only the three later **proper**
labels. This zero of \(W_\lambda\) is an omitted root,
never \(r\). Any other repeated root is counted with
multiplicity in the complement.

In the moving case \(W_\lambda/S\) is a quartic,
with root \(r\) and three omitted roots. If all three
omitted ratios to \(r\) are integral, scale \(X=rY\)
and make the quartic monic. Then \(j=1\) in (3)
has only the top \(1/7\) term of negative valuation.
This excludes in particular \(r=f\), and also the
case where \(f\) is a later clean and \(r\) has the
minimum valuation among the small roots.

If the earliest proper clean \(r\) is ultrasmall,
it is not zero, and each omitted root \(z\ne r\)
satisfies \(v(r/z)>0\). In the scaled variable \(Y\)
replace each of the three corresponding factors by
\(1-(r/z)Y\), absorbing only nonzero scalars.
The \(j=0\) integral of (3) then reduces to
\(\int_0^1 Y(Y-1)\,dY=-1/6\).
All its primitive denominators are units in degree
at most five. This excludes an ultrasmall \(r\)
regardless of whether the far root is clean.

There remains a small \(r\) of minimum small-root
valuation and a far **omitted** root \(f\). If \(u,v_*\)
are the two other omitted roots, put
\(U_1=(u+v_*)/r,\ V_1=uv_*/r^2,\ \epsilon=r/f\).
The complementary factors in (3) give exactly
\[
 A_0-\epsilon A_1=A_1-\epsilon A_2=0,\qquad
 A_j=\int_0^1 Y^{j+1}(Y-1)(Y^2-U_1Y+V_1)\,dY .
\]
Here \(A_0,A_1\) are integral, \(v(A_2)=-1\) and
\(v(\epsilon)>0\). If \(d<6/5\), reduction of the
first equality gives \(\bar V_1=4\bar U_1-1\) and
the same impossible pair of distinct ratios in
\(\mathbb F_7^\times\setminus\{1\}\) as for \(\lambda=0\).

Finally \(d\ge6/5\) implies \(\nu=1\), since otherwise
\(d\) is the lesser of \(1,\nu\). Here \(v(r)=1/5\)
and \(v(\epsilon)=6/5\), so both reduced equalities
give \(\bar A_0=\bar A_1=0\). The second moment is
\(A_1=(-2+3U_1-5V_1)/60\), and the two give
\(\bar U_1=1,\bar V_1=3\).
As in the tied polygon calculation, divide
\(W_\lambda(rY)\) by its degree-six coefficient.
Only degrees zero, one and six survive, giving a
reduction \(Y^6+kY+l\) with root \(1\) and the two
omitted ratio roots of \(Y^2-Y+3\).
These two ratios are distinct because the quadratic's
discriminant is \(3\ne0\) in characteristic seven.
The division \(Y^6\equiv 2Y+4\bmod(Y^2-Y+3)\)
forces \(k=-2,l=-4\), and the value there at \(1\)
is \(2\), not zero. This is a contradiction.

## 3. Tight-cell dispatch

The exact live-pool collinear ingress forces the
five-clean count. The [Gauss proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-five-clean-gauss/README.md)
proves the Gauss/non-Gauss dichotomy and excludes all
five-clean Gauss cases. In the non-Gauss case any
zero-clock clean must be the literal first by the
[true exterior-axis result](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-exterior-cut/README.md#2-shared-forward-flags-and-the-genuine-exterior-axes).
Without that clean the exact
[all-five-proper proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-one-moving-q-visible-five-proper-complete/README.md)
applies; with it §§1–2 above apply. Thus the tight
visible live-pool collinear \(H=13\) branch is excluded.
The independent \(q|_\tau\), all-zero-pool, invisible
cubic, \(q\in U\), and other rank or clock alternatives
are outside this dispatch. No checker, role scan, or
unrestricted stage-bound change is claimed.
