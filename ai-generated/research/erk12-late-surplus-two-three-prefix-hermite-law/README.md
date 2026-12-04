# The late half and double turn the prefix moments into a Hermite functional

**Result.** In the real nineteen-stage late-surplus full-spread one-adjoint-escape ERK12 chart \((2,3)\), let \(u=c_{17}\) be the reverse half, \(v=c_{15}=c_{16}=2u-1\) its double, and set \(\delta\coloneqq1-u\ne0\). Suppose a formal combination of rooted trees through grade six has scalar polynomial model \(P\) and numerical vector zero at physical stages 1–12. Write \(Y=1-X\) for a scalar integration variable and define
\[
                 m_j(P)\coloneqq\int_0^1 (1-X)^jP(X)\,dX .        \tag{1}
\]
Then
\[
 (m_2,m_3,m_4,m_5)
                 =m_2(1,3\delta,8\delta^2,20\delta^3).           \tag{2}
\]
In particular, if \(m_2=0\) **all four moments vanish**. If \(m_2\ne0\), the original half and double are already determined by \(P\). More intrinsically, for every polynomial \(f\) of degree at most three,
\[
 \int_0^1 Y^2P(X) f(Y)\,dX
                =m_2(P)\big[f(2\delta)+\delta f'(2\delta)\big].   \tag{3}
\]
The argument identifies the actual null direction of the [three-moment obstruction](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md). It also yields **at most two** seventh clean clocks beyond any fixed six distinct earlier cleans with known head values, away from the marker root, and **at most two** early shared-root head values for fixed seven distinct early clean clocks. No rank genericity is added to either statement. These are conditional restrictions, not a complete exclusion.

## 1. One original row accounts for the null direction

Put \(L(X)\coloneqq(1-X)(X-u)(X-v)\). For every pair \((\mathbf v,Q)\) through grade eight, ordinary order gives
\[
      \int_0^1 L(X)Q(X)\,dX
              =\mathbf b^\top L(C)\mathbf v = B L(C)\mathbf v,   \tag{4}
\]
where \(B=\mathbf b^\top+\alpha h\) is the compensated ordinary row and \(h\) is the reverse quadratic defect. Indeed \(L\) has degree three and multiplying by any of its clock marks costs at most grade \(8+3=11\). The [original adjoint identities](../erk12-nineteen-late-surplus-three-adjoint-forced-seventh/README.md) give \(h\in\operatorname{Ann}E_9\); since \(h\) is localized at a single numerical clock \(\eta_h\), its contribution is \(h L(C)\mathbf v=L(\eta_h)h\mathbf v=0\). This replacement does not assume \(B_i=b_i\) individually at any dirty stage.

The row \(B L(C)\) is zero at every stage 15–19. At 15 and 16 the factor \(X-v\) vanishes; at 17 the factor \(X-u\) does; at 18 \(B_{18}=0\) itself; at 19 the literal clock is one. These are the [physical positions](../erk12-late-surplus-two-three-rigid-final-seven/README.md), not a sorting of clock values. It follows from (4) that **every** scalar model of a grade-\(\le8\) combination zero through 14 satisfies \(\int LQ=0\). Unlike the rank proof of necessity, this proof need not count the dimension of any space of scalar aliases.

Let \((\mathbf w,P)\) be as in the result. By strict explicitness and \(A_{14,13}=0\), the actual vectors \(A\mathbf w,\ CA\mathbf w,\ A(C\mathbf w)\) are all zero through 14. Their scalar models \(JP,\ XJP,\ J(XP)\), where \(J\) denotes integration from zero, have grades at most \(7,8,8\) respectively. Their integrals against \(L\) therefore vanish. With the notation of the three-moment theorem the common left null row is specifically
\[
                   (uv,-u-v,1)=(2u^2-u,1-3u,1),                 \tag{5}
\]
whether or not the moment matrix has any other null directions.

## 2. The primitive is a square

In the reflected scalar variable \(Y=1-X\) one has \(L=Y(Y-\delta)(Y-2\delta)\). Its backward primitive is
\[
 \int_X^1L(s)\,ds
       =Y^4/4-\delta Y^3+\delta^2Y^2
       =Y^2(Y-2\delta)^2/4 .                                    \tag{6}
\]
Interchanging the integrations in \(\int LJP=0\) and \(\int L J(XP)=0\) gives zero integral against \(P\) and \(XP\), respectively, of the square in (6). Taking the difference gives the additional factor \(Y\). For \(\int LXJP=0\) subtract its backward kernel from (6); the difference is \(\int_0^Y y^2(y-\delta)(y-2\delta)\,dy\). In terms of (1) these three equivalent equations are
\[
 \begin{aligned}
 m_4-4\delta m_3+4\delta^2m_2&=0,\\
 m_5-4\delta m_4+4\delta^2m_3&=0,\\
 12m_5-45\delta m_4+40\delta^2m_3&=0 .
 \end{aligned}
\]
Subtract twelve times the second from the third. Since the half and double are distinct, \(\delta\ne0\); successive substitution gives exactly (2), without dividing by \(m_2\). Evaluating (3) on \(1,Y,Y^2,Y^3\) now proves it. In particular integration against \(Y^2 P\) on cubics is a scalar multiple of a value and first derivative at the doubled reflected clock, not an arbitrary functional.

## 3. At most two possible active shared-root readings

The [physical census and true interpolation](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md#3-construct-the-polynomial-from-the-actual-early-prefix) give an eligible \(P\) whenever seven distinct cleans occur through 12: the degree-\(\le6\) polynomial taking the actual pure head values there, with the five dirty reads cleared by grade-six indicators. Normalize the head so that \(Q(c_i)w_i=F(c_i)\) on cleans, with \(Q=X-\xi\) monic. Suppose the marker is shared, and a single early clean at \(\xi\) has undetermined value. All other early clean values equal the known polynomial \(P_b=F/(X-\xi)\) there. Thus
\[
 P=P_b+\lambda \ell_\xi,\qquad
 \ell_\xi(X)\coloneqq\prod_{s\ne\xi}\frac{X-s}{\xi-s},          \tag{7}
\]
the product being over the other six early clean labels. The actual normalized value is \(w_\xi=P_b(\xi)+\lambda\).

The fixed roots of \(F\) together with 1 yield the seven-node endpoint Lobatto rule, exact through degree eleven, with positive weight \(\omega_\xi\) at \(\xi\); this is the [same terminal polynomial and quadrature](../erk12-late-surplus-two-three-shared-clean-pools/README.md). Since \(\deg P_b=5\), multiplying by \(Y^j\) for \(2\le j\le5\) only costs degree ten. All other quadrature terms vanish: at the other fixed roots \(P_b=0\), and at 1 the factor \(Y^j=0\). Consequently
\[
 m_j(P_b)=\omega_\xi F'(\xi)(1-\xi)^j,\qquad 2\le j\le5.        \tag{8}
\]
Every term is nonzero because the fixed roots are simple and different from 1. The necessary quadratic \(9m_2(P)m_4(P)-8m_3(P)^2=0\) from (2) is a polynomial of degree at most two in \(\lambda\). At \(\lambda=0\) it is \(m_2(P_b)^2(1-\xi)^2\ne0\). Therefore it is **never identically zero**, and there are at most two possible values of the previously undetermined head for these fixed early labels. They are algebraic over the early clock field. Full (2) remains necessary; in particular the point with all first three moments zero and last moment nonzero is not admitted.

If the shared clock is the measured half, \(\delta=1-\xi\); if it is the double, \(\delta=(1-\xi)/2\). In either case the constant term in \(m_3(P)-3\delta m_2(P)\) is \(m_2(P_b)(1-\xi-3\delta)\ne0\). For an actual solution its coefficient of \(\lambda\) must thus be nonzero, and **at most one** value of \(w_\xi\) is possible. This does not assume the existence of that value or settle any of the remaining shared cases. At an inactive shared root the measured early head is already prescribed instead. If only six distinct early clean labels occur, (7) is inapplicable; the monic six-label hull from the nodal theorem is the applicable model, not a guessed root value.

## 4. At most two choices for the seventh clean clock

Suppose six distinct clean labels through 11 (including the literal origin) and their measured head values are fixed, and an additional, distinct clean clock \(k=c_{12}\ne\xi\) occurs at 12. In particular this always applies in the **coprime** chart, including its previously singular inlets. Let \(P_0\) be the degree-\(\le5\) interpolant of the six actual values. It is anchored at zero and not identically zero, since the normalized head is measured nonzero at the first nonzero clean. Direct evaluation at the seven nodes gives the required new interpolant
\[
            P_k(X)=\frac{(X-k)P_0(X)-F(X)}{\xi-k}.                \tag{9}
\]
At an old label \(s\), \(F(s)=(s-\xi)P_0(s)\), including a possible shared label \(s=\xi\); at \(k\) use \(k\ne\xi\). The five early dirty reads are cleared as before. The terminal model has \(m_j(F)=0\) for \(1\le j\le5\), either by exact quadrature or from its actual terminal support. Put \(s_j=m_j(P_0)\) and
\[
      U=(s_2,s_3,s_4,s_5),\qquad V=(s_3,s_4,s_5,s_6).
\]
After multiplying by \(\xi-k\), the moment vector in (2) for \(P_k\) is exactly \((1-k)U-V\).

The five entries \(s_2,\ldots,s_6\) cannot all vanish. Otherwise, writing \(P_0=XR\) with \(\deg R\le4\), the asserted five zeros would give \(\int_0^1 X(1-X)^2 R(X)^2\,dX=0\), since \(R\) is also a polynomial through degree four in \(Y\). This is impossible for nonzero \(P_0\) over the reals.

If \(U,V\) are independent, the distinct \(k\)'s give distinct projective directions on their line and no zero vector. Any three different finite parameters \(d\) give three independent vectors \((1,3d,8d^2,20d^3)\) by Vandermonde on the first three entries. The line therefore contains at most two such directions. Algebraically, the three quadrics
\[
 9m_2m_4-8m_3^2,\qquad 6m_2m_5-5m_3m_4,\qquad
 16m_3m_5-15m_4^2
\]
cannot all vanish identically on that line: away from \(m_2=0\) they parametrize precisely this cubic curve, while \(m_2\equiv0\) on a line in their common zero locus would force \(m_3=m_4\equiv0\) and leave only one projective point. Consequently some nonzero polynomial of degree at most two over the data field vanishes at every candidate \(k\).

If \(U=0\), necessarily \(V=(0,0,0,s_6)\ne0\), and (2) is impossible. If \(U\ne0\) and \(V=\alpha U\), the five shifted moments form a geometric sequence with \(s_2\ne0\). A nonzero multiple of \(U\) cannot have the required form for a nonzero \(\delta\): if \(\alpha\ne0\), \(9 m_2m_4-8m_3^2\ne0\); if \(\alpha=0\), already \(m_3=3\delta m_2\) fails. Thus \((1-k)U-V\) must be zero and \(k=1-\alpha\) is the only possibility. This proves the uniform quadratic bound with no hidden nonvanishing assumption. It does not bound arbitrary dirty-stage coefficients or exclude the alternative in which the next clean is at the pole itself.

Finally, seeking a *second* independent moment direction at grade six on the same first twelve rows cannot by itself sharpen (2). In every census alternative their numerical rank is exactly twelve by seven-label interpolation plus five indicators, or six-label interpolation plus five indicators and the one established unequal head read. The restricted pure rank is seven: besides the five indicator directions, \(\mathbf w,C\mathbf w\) are independent on the two clean nonzero-head anchors at distinct clocks. Thus the scalar-alias dimension on those twelve is \(7+7-12=2\). The genuine \(F\) and the indicated \(P\) span it. They are independent: at the two nonzero clean anchors \(F(s)=(s-\xi)w_s\) cannot be one constant times the two \(w_s\); in the six-hull case \(F\) cannot vanish at both since the nonconstant marker has just one root and both head readings are nonzero. The terminal direction has \(m_2=\cdots=m_5=0\). A different order condition, not a second choice of the same degree-six model, is needed.

This is a written scoped theorem with exact arithmetic replay, not an unrestricted stage improvement or native Lean result.
