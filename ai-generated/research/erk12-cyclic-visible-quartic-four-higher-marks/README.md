# Extra quartic marks exclude higher visible head charts

**Scope.** Let a real strictly explicit eighteen-stage Runge–Kutta tableau have ordinary rooted-tree order twelve and genuine pure sextic rank six. Assume the non-eigen, clock-noninvariant cyclic visible-stable case and genuine pure quartic rank four. If the true head has length \(r\ge3\), then it has length exactly three and the original physical origin has zero first residual. In particular this proof excludes length four with rank-four quartic. It also applies to the rank-four subcase of length five, which has an independent exclusion without that rank assumption. It does not address a rank-three quartic or the quiet length-three origin. This is a written result.

## 1. Rank four pays more than one genuine quartic mark

Use one-based original physical stages. Let \(E_j,F_j\) be the genuine numerical and pure spaces of rooted grade \(j\), \(\mathbf c\) the abscissae, \(C=\operatorname{diag}(\mathbf c)\), and \(\boldsymbol\ell^{\mathsf T}\) the first reflected residual. A physical site is active if \(\ell_i\ne0\), and dormant living if \(\ell_i=0\) and \(b_i\ne0\). The measured quintic head has length \(r\) and an invariant core \(U\) of dimension \(u=5-r\). The [literal core theorem](../erk12-native-actual-cyclic-literal-core/README.md) makes this core exactly the individual coordinate axes at the \(u\) nonorigin simultaneously raw and residual-null stages. In particular the origin is outside the core regardless of its weight and residual. The genuine head shape is

$$
 F_5=U+\mathbf w\,\mathcal P_{r-1}(\mathbf c),\qquad
 F_6=U+\mathbf w\,\mathcal P_r(\mathbf c),
 \tag{1}
$$

where \(\mathcal P_a\) consists of polynomials of degree at most \(a\), acting coordinatewise. There are at least \(r+2\) distinct effective head clocks, meaning clocks where some off-core coordinate has nonzero head. This follows from the [measured minimum head](../erk12-eighteen-native-minimum-live-head/ERK12WidthEighteenMinimumLiveHead.lean) and the literal coordinate description of \(U\).

If \(\mathbf v\in F_4\), both it and \(C\mathbf v\) belong to \(F_5\). Write their head polynomials as \(Q,Q'\), respectively, of degree at most \(r-1\). At the \(r+2\) effective clocks, \(XQ-Q'\) vanishes, and its degree is at most \(r\); hence it vanishes identically and \(\deg Q\le r-2\). Thus \(F_4\) is contained in \(U+\mathbf w\mathcal P_{r-2}(\mathbf c)\). The latter has dimension \(\dim U+r-1=4\) by the same effective-clock count, and \(F_4\) has rank four by assumption. Consequently

$$
 F_4=U+\mathbf w\,\mathcal P_{r-2}(\mathbf c).
 \tag{2}
$$

In particular \(C^k\mathbf w\) belongs to the genuine pure quartic space for \(0\le k\le r-2\). The last mark, \(k=r-1\), is guaranteed only at grade five by (1).

The actual cyclic flag gives \(\operatorname{Ann}(E_6)=\boldsymbol\ell^{\mathsf T}\mathcal P_4(\mathbf c)\) and \(\boldsymbol\ell^{\mathsf T}\) annihilates \(E_{10}\). For each numerical \(\mathbf v\in E_4\), its coordinatewise product with a vector of \(E_6\) belongs to \(E_{10}\). It follows that \(\boldsymbol\ell\odot\mathbf v\) is in the same fourth-degree adjoint band, so \(\mathbf v\) has a scalar polynomial trace of degree at most four on the active coordinates. Apply this first to \(\mathbf w\) and write its active trace as \(R(c_i)\). Two active sites at the same clock agree on the core (which vanishes on both), the head, and all scalar polynomials. By (1), they agree on all of \(E_5\), contradicting the [onto restriction to their whole physical clock fibre](../erk12-cyclic-native-fibres/README.md). Hence all active physical clocks are distinct. The eleven scalar residual moments force at least twelve such clocks, by the Vandermonde equations and the nonzero first residual.

Apply the fourth-degree trace now to \(C^{r-2}\mathbf w\). Its polynomial trace agrees with \(X^{r-2}R\) at these at least twelve distinct clocks. The latter has degree at most \(4+r-2\le7\), so the polynomials agree identically. The [visible profile](../erk12-native-actual-cyclic-raw-dichotomy/README.md) also gives \(P_0\ne0\) of degree at most \(u\). We have proved

$$
 w_i=R(c_i)\ (\ell_i\ne0),\qquad
 \deg R\le6-r=u+1,\qquad
 b_iw_i=\ell_iP_0(c_i)\quad\text{for all }i.
 \tag{3}
$$

Here \(R\ne0\), since otherwise \(P_0\) would vanish at all the distinct active abscissae.

## 2. The clock count earns a first nonorigin dormant stage

Let \(D\) be the monic hull of the distinct dormant living clocks, \(d=\deg D\). The \(u\) quiet core sites are distinct original sites and at least twelve sites are active. Therefore \(d\le6-u=r+1\). If the origin is itself both raw and residual-null, then it is an additional quiet raw site outside the core and \(d\le5-u=r\). For all \(\deg f\le10-u-d\), we have

$$
 \int_0^1 R(X)D(X)f(X)\,dX
 =\sum_i b_iR(c_i)D(c_i)f(c_i)
 =\sum_i\ell_iP_0(c_i)D(c_i)f(c_i)=0 .
 \tag{4}
$$

The degree bounds are exactly at most eleven for the ordinary quadrature and ten for the residual. The middle equality is pointwise on active sites by (3) and both terms vanish on every other site. No weight is pooled or divided out.

If \(u+d\le4\), use \(f=RD\), of degree at most \(u+d+1\le10-u-d\), to contradict positivity of its square. If \(u+d=5\), the same test applies when \(\deg(RD)\le5\); otherwise \(RD\) has degree six and is orthogonal to all polynomials of degree at most five. In this case it is a nonzero multiple of shifted Legendre \(L_6\), since the square of the leading-coefficient-matched difference has integral zero. In particular it does not vanish at zero.

If the origin is active, \(w_1=0\) because \(\mathbf w\in F_5\), so \(R(0)=0\) by (3). If it is dormant living, \(D(0)=0\). Hence in either of these two cases \(u+d\ge6\), and the upper count forces \(d=r+1\). All these distinct clocks come from distinct original dormant sites, so among them there is a first physical nonorigin dormant stage.

If the origin is both raw and quiet, the count \(d\le r\) leaves only \(u+d=5\); hence \(d=r\) and \(RD\) is a nonzero multiple of \(L_6\). In particular there is a first physical nonorigin dormant stage in this case too. All its possible dormant clocks are nonzero.

In every case let \(j\) be that first nonorigin dormant living stage and let \(x\coloneqq c_j\). By (3), \(w_j=0\). Also \(w_1=0\). If \(x=0\), the origin and \(j\), both outside the core, would agree on \(F_5\) by (1) and on all scalar polynomial vectors. The whole physical fibre restriction of \(E_5\) is onto, so these two stages cannot agree on all such vectors. Thus \(x\ne0\) in every case, independently of whether some differently supported clock can repeat.

## 3. The paid forward marks give a weighted square

Subtract from \(R(\mathbf c)-\mathbf w\) the unique core vector \(\mathbf u\) that agrees with it on its literal core sites, and set

$$
 \mathbf s\coloneqq R(\mathbf c)-\mathbf w-\mathbf u .
 \tag{5}
$$

At all active and all core sites \(\mathbf s\) is zero. Thus it can be supported only at dormant living sites and possibly the original origin if that origin is raw and quiet. For \(0\le k\le r-2\), the vector \(C^k\mathbf s-(X^kR)(\mathbf c)\) is in \(F_4\) by (2) and clock invariance of \(U\), and \(\deg(X^kR)\le4\) by (3). For \(k=r-1\) the corresponding vector is only needed in \(F_5\), and the scalar degree is at most five. Advancing with \(A\) and applying the [actual primitive defect theorem](../../lean/RKCert/ReviewedNative/GradedPrimitives.lean) proves that

$$
 AC^k\mathbf s-\bigl(J(X^kR)\bigr)(\mathbf c)\in
 \begin{cases}
 F_5,&0\le k\le r-2,\\
 F_6,&k=r-1.
 \end{cases}
 \tag{6}
$$

All these pure vectors vanish at \(j\), since \(w_j=0\) and \(j\) is outside the core. For \(1\le k\le r-1\), no earlier support survives \(C^k\): only the origin could contribute by physical choice of \(j\), and its clock is zero. Strictness makes \((AC^k\mathbf s)_j=0\). If the origin is active its support is absent even for \(k=0\). Hence

$$
 \int_0^x X^kR(X)\,dX=0\quad(1\le k\le r-1),
 \qquad
 \int_0^x R(X)\,dX=0\quad\text{if the origin is active}.
 \tag{7}
$$

If the origin is active, write \(R(X)=X S(X)\); then \(\deg S\le5-r\le r-1\) when \(r\ge3\). After substitution \(X=xY\), (7), including its \(k=0\) equation, says that \(S(xY)\) is orthogonal for weight \(Y\) on \([0,1]\) to all polynomials through degree \(r-1\). Taking \(S(xY)\) itself contradicts the positive square integral. Thus the origin cannot be active for \(r\ge3\).

Without that extra equation, the marks \(1\le k\le r-1\) in (7) say that \(R(xY)\) is orthogonal for weight \(Y\) to all polynomials through degree \(r-2\). If \(r\ge4\), its degree \(6-r\) or less is at most \(r-2\), so again its own square gives a contradiction. The substitutions multiply each zero integral by a nonzero power of \(x\), valid for either sign of \(x\). The remaining quiet length-three rank-four cases need separate treatment.
