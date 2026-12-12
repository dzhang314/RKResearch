# Hidden fifth-three cyclic fourth double: live pools and the regular sixteen-row bank

**Exact hypotheses.** Let an original real ordinary lower triangular twenty-stage Runge–Kutta tableau have order fourteen and actual ranks
\[
 (e_6,\ldots,e_{12})=(12,14,15,16,18,19,20),\qquad \dim U=0,\qquad f_5=3.
\]
Grade is rooted size minus one, \(M_j=\operatorname{Ann}E_{13-j}\), and \(U\) is the maximal clock-invariant part of \(M_4\). Use the strict cyclic support \(R=\operatorname{supp}\xi\) of the [rank-zero ingress](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-equal-support-and-strict-pole-ingress/README.md). Assume the original cubic \(g=Ac^{\odot2}-c^{\odot3}/3\) is zero on \(R\); the [visible-cubic theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-strict-fifth-three-visible-complete/README.md) proves this necessary.

**Results.** In this setting the fifth trace is nonscalar, there are at most sixteen actual raws in \(R\), and at least fourteen nonzero numerical \(\xi\) pools. These statements include an actual affine pole. If \(q=\xi m(C)\) generates \(M_2\) and its affine coefficient \(m\) is nonzero on all actual \(R\), there are exactly sixteen distinct singleton \(R\) clocks, with the rational profile and early chronology below. Neither the remaining regular chart nor an active-pole chart is claimed excluded.

## 1. Common hidden-cubic and raw-versus-pool bounds

The rank-zero ingress gives genuine scalar \(C(2)\), literal first zero, \(f_3=1\), \(f_6=5,f_7=6\), and \(M_j=\xi\mathcal P_{j-1}(C)\) for \(4\le j\le6\). The true \(M_7\) covectors supported on \(R\) are exactly \(B_*=\xi\mathcal P_6(C)\), hence
\[
 \dim E_6|_R=|R|-7.
\tag{1}
\]
A clock-local relation annihilating \(E_6\) is zero by the clock steps to \(E_9\) and the true cyclic \(M_4\). In particular \(E_6\) has full local rank on each actual raw block of \(R\). Signed \(\xi\)-moments vanish through degree twelve. There are at least eight distinct \(R\) labels; if any pool is nonzero, at least fourteen pools are nonzero. None of these are assumptions on \(b\).

The exterior axes are in the true \(E_7\). A weighted exterior (a clean) has \(F_6=F_7=0\) there by the \(6+7=13\) pairing and clock step. The clean labels are distinct, and a zero clean is literally first, by scalar \(E_7\) axis models. Let \(K_0\) be the span of unweighted exterior axes except the literal first. Such an axis has scalar model a multiple of \(L_7\) by the ordinary \(E_7\) Gram because its weight is zero; its initial value forces the scalar model zero. Being invariant pure in \(F_7\), it belongs to \(F_6\). These statements are the exterior-axis argument of the [scalar-sixth theorem, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-strict-scalar-sixth-complete/README.md#1-pay-the-exact-exterior-ranks-and-scalar-amplitude-saturation), which uses only the original exterior axes and true flags, not their number. The hidden \(g\ne0\) thus belongs to \(K_0\).

Use the [actual fifth-three forward cap, §1](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-dimension-two-terminal-fifth-three-trace-census/README.md#1-forward-bands-and-the-actual-local-sixth-gain): only its forward proof is used. Its \(F_4,F_5,F_6,F_7\) ranks, \(F_5=F_4+CF_4\), and real two-/three-detector arguments depend neither on the reverse core nor the normalization of a terminal weight. With \(Z\) the maximal clock-invariant subspace of \(F_6\), \(z=\dim Z\le2\); it contains \(K_0\). For an actual moving vector \(w\) chosen orthogonal to \(Z\) the same proof gives
\[
 F_6=Z+w\mathcal P_{4-z}(C),\quad F_7=Z+w\mathcal P_{5-z}(C),\quad
 F_4\subset Z+w\mathcal P_{2-z}(C).
\tag{2}
\]
If \(g,Cg\) were independent, \(F_4=K_0\) would be invariant, contrary to its true clock step. Thus \(Cg\) is proportional to \(g\). Write \(F_4=\operatorname{span}(g,v)\) and \(F_5=\operatorname{span}(g,v,Cv)\). The vector \(v\) is not in \(Z\), because \(F_5\) has rank three. Its band representation is \(v=\zeta+\ell(C)w,\ \zeta\in Z,\ 0\ne\ell\in\mathcal P_{2-z}\).

On \(R\), \(m\,v=P\) for a genuine polynomial \(\deg P\le5\) by \(q\odot v\in M_6\). If \(m\) is nonconstant with no active zero, \(Cv\) on \(R\) is a multiple of \(v\) plus a scalar polynomial of degree at most five, by subtracting the affine root times \(v\). If \(m\) is constant, \(v|_R\) is scalar of degree at most five. At an active zero \(\rho\) one has \(P(\rho)=0\); divide the polynomial by \(m\), not the physical values at \(\rho\). Then \(v|_R\) is a scalar through degree four plus a vector supported at \(\rho\), whose clock step is proportional to itself. In all three cases \((E_5+CE_5)|_R\) has rank at most eight. The true \(F_5+CF_5\) has rank at least four in rank-five \(F_6\); thus \(E_6\) has at most one additional dimension, giving \(|R|\le16\) by (1).

If all numerical \(\xi\) pools were zero, the at-least-eight distinct labels and at-most-sixteen raws would force exactly eight pairs. Since \(\dim K_0\ge1\), the restriction \(Z|_R\) has rank at most one. It is clock-invariant and hence supported at at most one label. At every pair outside that label and the possible affine zero, \(v\) has equal entries by its numerator formula, but \(w\) must have unequal entries by the genuine local \(E_6\) rank and (2). Consequently \(\ell\) would vanish at at least six different labels, impossible for a nonzero affine polynomial. This proves live pools, hence at least fourteen nonzero numerical pools, also at an active pole.

If \(E_4|_R\) were scalar \(\mathcal P_4\), then \(E_5|_R=\mathcal P_5\) by the true fifth clock step. The scalar-sixth exclusion and the at-most-one extra sixth direction would give exactly fifteen raws, with the already paid live pools. The [scalar fifth endpoint, §§2–3](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-strict-fifth-three-visible-complete/README.md#2-the-actual-fifth-amplitude-rank) uses just these genuine scalar fourth/fifth traces, the five exterior axes, original \(F_4,F_5\) ranks and clock step, signed moments through twelve, and ordinary \(M_4,M_5,M_6\) marks. Its own proof from there does not require \(g|_R\ne0\) or singleton raws. It excludes this case. Thus the quartic and fifth traces are nonscalar. No subsequent regular proof applies to an actual root of \(m\) on \(R\).

## 2. Regular case: all ranks, the residual multiplicity, and the exact head

Assume \(m(c_i)\ne0\) for every actual \(i\in R\). Let \(n\) count the distinct numerical labels before assuming singleton, and let \(\Omega(x)\) be their monic hull. For each such label \(a\) the numerical \(\xi\) pool is \(L(a)/\Omega'(a)\), where \(L\ne0\) and \(\deg L\le n-14\). Indeed the signed moments kill \(\mathcal P_{12}\); interpolation gives \(n-13\) independent such divided-difference weights of the displayed type, filling the full nullspace. They annihilate every polynomial of degree at most \(n-2\) after the numerator \(L\) is put inside the sum.

For the genuine \(v\in F_4\), test its square using \(\xi\mathcal P_3(C)\in M_4\), \(v^2\in E_8\) and \(Cv^2\in E_9\). The exact vanishing signed moments of \(v^2\) have multipliers \(x^j\) for \(0\le j\le4\). Since \(v=P/m\) is constant within a numerical block, they apply to the actual pools. If \(m=d_m(x-\rho)\) is nonconstant, \(\rho\) is off the labels and \(P(\rho)\ne0\), else \(P/m\) would be scalar through degree four. Put \(F=L P^2/d_m^2\), of degree at most \(n-4\). The \((x-\rho)\)-weighted square gives
\(\sum_a F(a)/[(a-\rho)\Omega'(a)]=0\).
Its polynomial part sums to zero; the simple residue is
\(-F(\rho)/\Omega(\rho)\), since \(\sum_a1/[(a-\rho)\Omega'(a)]=-1/\Omega(\rho)\).
Thus \(F(\rho)=0\). The unweighted square now cancels one exact factor \(x-\rho\) and gives the same simple residue test for \(F/(x-\rho)\), forcing \(F'(\rho)=0\). Therefore \(L(\rho)=L'(\rho)=0\). With \(14\le n\le|R|\le16\) this forces \(n=|R|=16\) and \(L\) proportional to \(m^2\).

If \(m\) is constant, \(v\) has degree exactly five on \(R\). Then the true fifth space contains scalar degree six on \(R\) from \(Cv\), and the true sixth contains degree seven from its next clock step. Pairing this \(E_6\) scalar trace with \(B_*\) gives signed moments through thirteen. The same protected square at multiplier \(x^4\) has exact degree fourteen and nonzero top coefficient, so the degree-fourteen signed moment is zero as well. Since the pools are live, Vandermonde now forces \(n\ge16\). Again \(n=|R|=16\), with \(L\) constant and proportional to \(m^2\).

In both cases the rank-nine trace in (1) is exactly \(\mathcal P_8/m^2\). That space has rank nine on sixteen singleton clocks and annihilates \(B_*\) because their barycentric weights are proportional to \(m^2/\Omega'\), with degree \(8+6\le14\) after cancellation. Every \(Z\) vector restricts to zero on \(R\): split it into its genuine clock-local components in \(Z\), and pair each with \(\xi\), which kills \(F_6\) and is nonzero at the one possible \(R\) raw there. The clean and literal-first vanishing then gives \(Z=K_0\). If \(z=2\), (2) would give \(F_6=Z+v\mathcal P_2\). Its \(E_6|_R\) would have rank at most eight: a scalar quintic gives degree at most seven, or the off-label simple pole gives \(\mathcal P_6+\mathbb R/(x-\rho)\). Thus \(z=\dim K_0=1\).

Write \(w|_R=W/m^2\). Since \(C^3w\) is in \(F_6\), matching \(x^3W\) on sixteen distinct clocks to degree at most eight gives \(\deg W\le5\). If \(m\) is nonconstant, \(W(\rho)\ne0\), since otherwise all \(w\mathcal P_3\) would again give at most the rank-eight simple-pole trace just excluded. If \(m\) is constant, \(\deg W=5\), else \(E_6|_R\) is scalar through at most seven. The actual \(v=\zeta+\ell(C)w\) matches \(\ell W=mP\) as a polynomial identity by the sixteen singleton clocks. In the nonconstant case evaluate at \(\rho\) to get \(\ell\propto m\); in the constant case use the exact degree-five \(W\) to get constant \(\ell\). Subtracting \(\zeta\in K_0\) and scaling \(w\) gives the genuine \(v=m(C)w\). All such removals are just changes of pure basis.

## 3. Regular weighted exterior profiles and earned clean exclusions

There are four exterior raws, one axis in \(K_0\), \(n_c\) weighted cleans, and a possible literal unweighted exterior first row, indicated by \(\epsilon\in\{0,1\}\). Thus \(n_c+\epsilon=3\). For \(f\in F_5\) write \(q\odot f=\xi P_f(C)\), \(\deg P_f\le6\), and \(b\odot f=\xi T_f(C)\in M_5\), \(\deg T_f\le4\). The physical contrast \(bP_f-\xi m T_f\) gives
\[
 \int P_f p=\sum_{\rm clean}b_iP_f(c_i)p(c_i),\qquad\deg p\le7,
\tag{3}
\]
using degree thirteen ordinary and twelve signed. This bank has rank two: precisely \(K_0=\mathbb Rg\) is in the kernel, by \(m\ne0\) on \(R\) and exterior and initial pure zeros. Positive degree-six Gram makes the clean amplitude bank rank two as well.

Apply [clean reciprocity, §1](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#1-the-exact-profiles-available-at-the-weighted-clean-rows) with the actual exterior axes and initial value. Cleans are all Gauss or all non-Gauss with \(L_6/L_7=\lambda x-1\) at their labels. Put \(M=L_6-(\lambda x-1)L_7=x(H-\lambda L_7)\), \(H=(L_6+L_7)/x\), and \(B\) the actual clean hull. The rank-two profiles in (3) are \(G\mathcal P_1\) with:
* \(G=L_7/B\) for two Gauss cleans and the literal unweighted exterior first row. Non-Gauss is impossible at this count because \(L_7\) imposes an amplitude hyperplane.
* \(G=xL_7/B\) for three Gauss cleans and no ghost. The literal first is in \(R\), so \(P_f(0)=0\) cuts one dimension in the three-dimensional Gauss kernel bank \((L_7/B)\mathcal P_2\).
* \(G=M/B\) for three non-Gauss cleans and no ghost. The rank-two amplitude space fills the one \(L_7\) constraint; the two-kernel differences \(M/[(x-a)(x-t)]\) give the stated bank.

These banks have a nonzero evaluation available at each clean (in the Gauss anchored case the two-dimensional zero-at-zero plane still has a nonzero coordinate at every Gauss label). Hence \(G\) is nonzero at every clean. As the numerators of \(v\) and \(Cv\) are \(W,xW\), respectively, their containment in \(G\mathcal P_1\) makes \(W\) a nonzero multiple of \(G\). In particular the actual \(v\) is proportional to \(G/m\) on \(R\).

For \(P_f\) in this bank the actual input \(P_f(c)-m(C)f\) is in \(E_6\); clear the axis \(K_0\). Its scalar primitive at an earlier clean is the true \(A\)-read, since the true \(F_7\) error is zero there. Its support is only on the selected cleans, if the literal exterior first also has \(P_f(0)=0\). For three Gauss and no ghost, take \(P_f=(x-a)G=xL_7/[(x-u)(x-t)]\) with \(a\) the earliest physical clean. Both later proper cleans \(u,t\) are distinct and \(a\) a distinct nonzero Gauss root. Causality gives the previously excluded 105-role equation. For three non-Gauss all proper at \(\lambda=0\), the same choice gives \(xH/[(x-u)(x-t)]\) at the first proper clean, with distinct nonzero actual roots of \(H\); the exact 60-role equation is excluded. These are precisely the two [fixed gates, §2](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates). The \(\lambda=0\) allocation with a weighted clean origin is not included in that argument: it lacks two later proper cleans. It is also impossible when \(m\) is constant because then this \(G\) has degree four, not the paid degree five \(W\).

## 4. An actual regular first-three-debut read, with all divisions guarded

This is an additional necessary condition in the remaining regular allocations, not their exclusion. The single \(K_0\) axis has raw index \(s\). It is the first actual proper (nonzero-clock) row: at the first nonzero \(d\), original \(C(2)\) gives diagonal \(d/2\), so \(g\) there is \(d^3/6\ne0\). Hidden \(g\) has only the one axis. Let \(T\) delete only that row and column as a principal array, retaining old clocks. Let \(r,e,t\) be the first three distinct nonzero retained clocks in physical order; there are enough since \(R\) has sixteen singletons. For the moment put \(\nu=(A e_s)|_{\rm retained}\), which is a scalar multiple of the moving \(v\) by \(A e_s\in F_4\). At \(r\), earlier retained clocks are zero, and the two actual equations \(Ac=c^2/2,\ Ac^2=c^3/3\) give
\[
 d(d-r)\nu_r=-r^3/6.
\tag{4}
\]
Thus \(d\ne r\), the two clocks are nonzero, and \(\nu_r\ne0\); \(\nu\) is a nonzero scale of \(v\). The true quartic defect \(Ac^3-c^4/4\) restricts to \(\gamma\nu\) with
\(\gamma=d(r-d)(r-2d)/2\) by (4): its value at \(r\) is \(r^3(r-2d)/12\). Writing \(Jp(x)=\int_0^x p\), one has
\[
 Tp-Jp=\bigl(\gamma[p]_{x^3}-p(d)\bigr)\nu\quad(p\in x\mathcal P_2),
 \qquad Tp-Jp\in\nu\mathcal P_1\quad(p\in x\mathcal P_3),
 \qquad T\nu\in\nu\mathcal P_1 .
\tag{5}
\]
These are actual scalar and marked laws: the omitted scalar tap is \(p(d)\nu\), the original grade-five pure error lies in \(F_5=K_0+\nu\mathcal P_1\), and \(A\nu\) for the cleared genuine fourth vector lies in \(F_5\). The cleared true sixth marked bank also gives \(T(w\mathcal P_3)\subset w\mathcal P_4\) from (2).

A retained proper head-dead row before five distinct earlier live head labels is impossible if it is the first proper head-dead row: the last marked bank forces its taps from all earlier live heads to vanish by degree-three Vandermonde. Those heads are in \(R\), so no duplicate live label is counted. Any earlier dead retained rows have clock zero, the tap from \(s\) is its zero \(\nu\) value, and its diagonal alone cannot satisfy both original \(C(2)\) and its exact cubic. A proper repeat necessarily includes a head-dead clean. Hence the initial proper rows \(r,e,t\) are live and no proper repeat occurs before or at the third debut. A possible additional retained origin is live: if the literal first belongs to \(R\) there is none; if it is a clean origin, \(G\) is nonzero there; and if it is a ghost, \(L_7(0)/B(0)\ne0\). There is at most one such peer. None can occur before the second proper debut: there the retained \(c,c^2\) give the same earlier proper tap sum with \(r^2/r=r\) (or both sums zero if before \(r\)); (5) would give ratio \(d\) at a live zero, contradicting \(d\ne r\).

Put \(p_0=x(x-r)(x-e)\). The commutator \(CT-TC-T^2\) sends \(p_0\) into \(\nu\mathcal P_1\) by (5), scalar integration \(xJp-J(xp)=J^2p\), and the marked \(T\nu\) read. It vanishes at the first two live proper rows by physical causality. Thus it is zero everywhere, and at the first nonzero input pivot \(t\) it equals \(-\delta_t^2 p_0(t)\), forcing the actual third-debut diagonal zero. This deduction allows the possible extra origin before \(t\), since \(p_0(0)=0\).

To remove that possibility and calibrate the heads, take \(P\in x\mathcal P_3\) and a constant \(Q\), matching \(P=\nu Q\) at \(r,e\). If the extra live origin occurs before \(t\), impose \(Q=0\). The compensated input is zero on the whole earlier physical prefix, and its image is zero through \(t\) by the zero diagonal. By (5), the primitive evaluations on \(r,e,t\) lie in the two-dimensional affine head space (one-dimensional with the origin, whose zero primitive forces an affine root there). The matching domain has dimension at least three (two with the origin) and projects injectively to \(P\) by \(\nu_r\ne0\). Therefore a nonzero primitive kernel exists and must have \(JP\) proportional to \(x^2(x-r)(x-e)(x-t)\) by the degree-five cap and its double initial root. Its derivatives at \(r,e\) are nonzero. This contradicts \(Q=0\) if the extra origin is there. Otherwise differentiation of the two matches gives
\[
 \frac{\nu_e}{\nu_r}=-\frac{e^2(e-t)}{r^2(r-t)} .
\tag{6}
\]

At \(e,t\) the true input \(p_0\) has zero image (at \(e\) a root, through \(t\) its diagonal is zero). Equations (4)–(5) give \(\Delta\nu_x=Jp_0(x)\) for \(x=e,t\), where
\(\Delta=p_0(d)-\gamma=d(d-r)(r/2-e)\).
If \(e=r/2\), then \(Jp_0(e)=e^3(2r-e)/12\ne0\), contradiction before dividing. If \(e=2r\), the same numerator vanishes with \(\Delta\ne0\), forcing the live head \(\nu_e=0\), impossible. Thus both excluded cases are actual guards. It follows that
\[
 V_e:=\frac{\nu_e}{\nu_r}=\frac{e^3(e-2r)}{r^3(r-2e)},\qquad
 V_t:=\frac{\nu_t}{\nu_r}=\frac{12Jp_0(t)}{r^3(2e-r)}.
\tag{7}
\]
They are nonzero by the live heads. Combining (6)–(7), with \(z=e/r,\ y=t/r\), gives \((4z-z^2-1)y=z(z+1)\). The leading factor cannot vanish: it would give \(z=0\) or \(-1\), neither a zero of that factor. The literal proper distinctness already gives \(r,e,t,r-e,r-t,e-t\ne0\). This proves the stated normalized ratio with all divisions earned.

In this physical prefix the actual \(\nu\) readings are a common nonzero multiple of \(G/m\), and each of \(r,e,t\) belongs to \(R\). Thus a next compact constraint, eliminating \(m\) from the three readings but not excluding the chart, is the affine determinant of rows
\[
              (1,r,G(r)),\quad (1,e,G(e)/V_e),\quad
                          (1,t,G(t)/V_t).
\]
It is zero: the third column is proportional to the evaluations of the same affine \(m\). The exact \(G\) in §3 and listed nonzero denominators suffice; no node signs or fixed Gaussian \(R\) hull are assumed. A further independent constraint (e.g. a fourth actual marked read) is needed to exclude these regular survivors. The active-pole branches retain only the common conclusions of §1 from this packet.

## Verification

Check the local manifest and the five pinned parent manifests and payloads. This is a written proof with inherited exact gate receipts, without numerical execution or a new unrestricted stage bound.
