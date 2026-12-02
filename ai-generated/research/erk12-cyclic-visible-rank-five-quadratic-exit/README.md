# The real visible length-five chart is impossible

**Scope.** Let a real strictly explicit eighteen-stage tableau have ordinary rooted-tree order twelve and pure sextic rank six. Assume the non-eigen, clock-noninvariant cyclic visible-stable case. Its true head cannot have length five. No extra assumption on the quartic rank, the origin coefficients, or the number of zero weights is used. This is a written exclusion.

Use one-based physical stages. Let \(E_j,F_j\) be the numerical and pure rooted grade-\(j\) spaces, \(\mathbf c\) the original abscissae, \(C=\operatorname{diag}(\mathbf c)\), and \(\boldsymbol\ell^{\mathsf T}\) the original first residual. Assume that the measured head length is \(r=5\). Then the invariant core \(U\) has dimension zero, since \(\dim U+r=5\). The [actual literal-core theorem](../erk12-native-actual-cyclic-literal-core/README.md) implies that no nonorigin stage has both \(\ell_i=0\) and \(b_i=0\). Call a site active if \(\ell_i\ne0\) and dormant living if \(\ell_i=0\) but \(b_i\ne0\). The measured head \(\mathbf w\) satisfies

$$
 F_5=\mathbf w\,\mathcal P_4(\mathbf c),\qquad
 F_6=\mathbf w\,\mathcal P_5(\mathbf c),\qquad
 b_iw_i=\ell_i P_0(c_i),
 \tag{1}
$$

where \(\mathcal P_a\) denotes scalar polynomials of degree at most \(a\) acting coordinatewise, and \(P_0\) is a nonzero constant by the [visible mask](../erk12-native-actual-cyclic-raw-dichotomy/README.md). The head is nonzero at at least seven distinct effective clocks by the genuine measured head theorem, because the core is zero. These need not all be active clocks.

Define the actual quadratic defect

$$
 \mathbf q\coloneqq2A\mathbf c-\mathbf c^{\odot2}\in F_2.
 \tag{2}
$$

It is nonzero. Indeed the second physical row can only have its origin coefficient. If \(c_2=0\), it would be the literal origin row, and [duplicate-row contraction](../../lean/RKCert/ReviewedNative/MergeEqualRows.lean) would give an ordinary order-twelve strict method with seventeen stages, violating the known field floor. Thus \(c_2\ne0\), and \(q_2=-c_2^2\) because \(c_1=0\).

## 1. The quadratic defect has a degree-two scalar trace

Each of \(\mathbf q,C\mathbf q,C^2\mathbf q,C^3\mathbf q\) belongs to \(F_5\), using the actual grade-raising clock rule. Write \(\mathbf q=\mathbf w Q(\mathbf c)\) with \(\deg Q\le4\). Since \(C\mathbf q\) is also in \(F_5\), \(XQ\) must agree on the at least seven nonzero-head clocks with a polynomial of degree at most four; the difference has degree at most five, so it vanishes identically. This gives \(\deg Q\le3\). Compare \(X^2Q\) and then \(X^3Q\) with their degree-four representations in the same way, using each improved degree bound so that the difference still has degree at most five. Thus

$$
 \mathbf q=\mathbf w Q(\mathbf c),\qquad \deg Q\le1 .
 \tag{3}
$$

This uses only the genuine grades up to five and the unpaid next clock iterate.

For every \(\mathbf v\in E_8\), \(\mathbf q\odot\mathbf v\) belongs to \(E_{10}\), on which \(\boldsymbol\ell^{\mathsf T}\) vanishes. Therefore \(\boldsymbol\ell\odot\mathbf q\) lies in the actual annihilator of \(E_8\). The [true cyclic flag](../erk12-cyclic-native-flags/ERK12WidthEighteenCyclicFlag.lean), together with the measured reverse dimensions, gives this entire annihilator as the degree-two band weighted by \(\boldsymbol\ell\); the reflected clock \(1-X\) can be replaced by \(X\) without changing degree. Hence for a polynomial \(R\) of degree at most two,

$$
 q_i=R(c_i)\quad\text{if }\ell_i\ne0,\qquad
 b_iq_i=\ell_i P_0 Q(c_i)\quad\text{at every original site}.
 \tag{4}
$$

Here the second equality follows from (1) and (3). The polynomial \(R\) is nonzero: if it vanished identically, \(b_iq_i\) would vanish at active sites by the first equality and at all other sites by the second. The visible-stable mask has \(F_5\cap\ker\operatorname{diag}(\mathbf b)=U=0\), so it would imply \(\mathbf q=0\).

## 2. A first physical dormant site has three impossible reads

Let \(D\) be the monic hull of the distinct dormant living clocks and let \(d=\deg D\). By ordinary scalar exactness and the first residual moments through degree ten, for every polynomial \(f\) of degree at most \(9-d\),

$$
 \int_0^1 R(X)D(X)f(X)\,dX
 =\sum_i b_i R(c_i)D(c_i)f(c_i)
 =\sum_i \ell_i P_0 Q(c_i)D(c_i)f(c_i)=0 .
 \tag{5}
$$

The degree bounds are \(2+d+(9-d)=11\) for the ordinary weights and \(1+d+(9-d)=10\) for the residual. The middle equality is pointwise by (4) on active sites, and elsewhere both sides vanish by dormancy or zero output weight. If \(d\le3\), taking \(f=RD\) contradicts the positive integral of the square of a nonzero real polynomial. Thus there are at least four distinct dormant clocks, without using injectivity of active clocks or a count of active sites.

Choose the first nonorigin dormant living stage \(j\) in the original physical order and put \(x\coloneqq c_j\). By (1), \(w_j=0\) since \(b_j\ne0\) and \(\ell_j=0\). Also \(w_1=0\) because \(\mathbf w\in F_5\) and all genuine pure vectors vanish at the explicit origin. If \(x=0\), the two physical stages would agree on \(F_5\) by (1) and on all scalar vectors of degree at most five, hence on all of \(E_5\). This is impossible by the [onto restriction to the entire physical clock fibre](../erk12-cyclic-native-fibres/README.md), which can give their two coordinates different values. Thus \(x\ne0\).

The actual vector

$$
 \mathbf s\coloneqq R(\mathbf c)-\mathbf q
 \tag{6}
$$

is zero at all active sites by (4). Every nonorigin residual-null site is dormant living since \(U=0\). Therefore at or before \(j\) its only possible earlier support is the origin. For each \(k=1,2,3\), the earlier origin input of \(C^k\mathbf s\) is zero, and strict triangularity gives \((AC^k\mathbf s)_j=0\). The actual differences

$$
 AC^k\mathbf s-\bigl(J(X^kR)\bigr)(\mathbf c)\in F_{k+3}\subseteq F_6
 \qquad(k=1,2,3)
 \tag{7}
$$

hold because \(C^k\mathbf q\in F_{k+2}\), \(A\) advances this by one grade, and the native primitive defect for \(X^kR\) applies at degree at most \(k+2\). Every vector of \(F_6\) vanishes at \(j\) by (1), so (7) gives

$$
 \int_0^x X^k R(X)\,dX=0\qquad(k=1,2,3).
 \tag{8}
$$

As \(x\ne0\), rescaling by \(X=xY\) changes each equation only by a nonzero scalar, even when \(x<0\). The nonzero polynomial \(R(xY)\), of degree at most two, is therefore orthogonal to every polynomial of degree at most two on \([0,1]\) with weight \(Y\). Taking that polynomial itself gives the contradiction \(\int_0^1 Y R(xY)^2\,dY=0\). This ends the \(r=5\) visible case; \(r=3,4\) are not treated here.
