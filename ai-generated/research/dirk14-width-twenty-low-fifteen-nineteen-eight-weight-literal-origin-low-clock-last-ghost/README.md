# The last ghost in the low-clock two-exterior prefix

In the real normalized width-twenty DIRK14 seven-pair chart with ranks \((12,15,19,20)\), eight ordinary nonzero weights, a weighted literal first class, and two weighted exterior singletons, write \(a=c_2,b=c_3\). In this note assume **\(c_4=0\) or \(c_4=a\)**. The case of three distinct proper clocks already at the first three ghosts is not covered.

Let \(r\) be the first non-ghost proper clock, and \(d\) the fourth exterior ghost's clock. Put \(S=a+b,p=ab\). Then:

* If the last ghost precedes the row at \(r\), or its actual tap into that row is zero, its diagonal is zero and \(d=Sp/(6p-S^2)\).
* If the last ghost is interposed at stage \(6\), with \(r=c_5\), its actual tap \(A_{65}\) is nonzero. For \(x=d/r,\ \nu=A_{66}/r\),
  \[
                    -5\nu^2+(2-4x)\nu+x^2-x=0 .
  \]
  In particular the open interval \(((3-\sqrt5)/6,(3+\sqrt5)/6)\) is forbidden for \(d/r\).

These are restrictions in the stated low-clock chart, not a full elimination or a new unrestricted stage bound.

## 1. The two affine identities

The [actual four-ghost prefix](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-four-ghost-prefix/README.md) places the first three ghosts at \(2,3,4\), and the last ghost at \(5\) or \(6\), with the first non-ghost proper raw at the other position. The [clock obstruction](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-four-ghost-clock-obstruction/README.md) gives \(a,b\ne0\) distinct and, under the present low-clock premise, \(d\notin\{0,a,b\}\). When interposed, it further gives \(d\ne r,\ S=6r/5,\ p=3r^2/10\). Let \(\mathbf g=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\) be the actual \(F_3\) head and set
\[
 \begin{aligned}
 Q(x)&\coloneqq x(x-a)(x-b),\\
 J(x)&\coloneqq\int_0^x Q(y)\,dy,\qquad
 V(x)\coloneqq\int_0^x(y+S)Q(y)\,dy,\\
 \mathbf u&\coloneqq A Q(\mathbf c)-J(\mathbf c),\qquad
 \mathbf v\coloneqq A[(x+S)Q](\mathbf c)-V(\mathbf c),\\
 U_0(x)&\coloneqq[-Sp x+(S^2-3p)x^2]/12,\qquad
 f(x)\coloneqq-Sp x^2/24+(S^2-3p)x^3/36,\qquad \eta\coloneqq(S^2-3p)/12 .
 \end{aligned}
\]
The pure vectors \(\mathbf u,\mathbf v,A\mathbf u\) are in \(F_4,F_5,F_5\), respectively. At the first three actual ghost raws, \(\mathbf u,\mathbf v\) are the negative primitives, since the respective scalar inputs are zero on their whole prefixes. \(U_0\) interpolates \(-J\) at \(0,a,b\). Thus on these three raws, the original \(C(2)\) and the definition of \(\mathbf g\) give \(A\mathbf u=f(\mathbf c)+\eta\mathbf g\), by applying the actual rows to the degree-two interpolation \(U_0\).

We earn the denominators \(a-2b,2a-b\) before making any ratio. If \(c_4=0\), then \(\mathbf g\) is the moving line on the four distinct ghost clocks, nonzero everywhere there, and \(\mathbf u=\beta C\mathbf g\). This follows as in the clock obstruction from \(F_4=\mathbf g\mathcal P_1(C)\) and \(u_4=0\); the affine coefficient cannot be zero because \(-J(a)=a^3(a-2b)/12,\ -J(b)=b^3(b-2a)/12\) cannot both vanish. Thus these two values are both nonzero. If \(c_4=a\), the line is invariant at \(a\) with \(g_2\ne g_4\). At \(b\), the true \(C(2)\) and \(g_3=0\) give \(A_{32}a(a-b)=-b^3/6\), so \((A\mathbf g)_3\ne0\) and \(F_4=\operatorname{span}\{\mathbf g,A\mathbf g\}\). If \(b=2a\), then \(u(b)=0\) would make \(\mathbf u\) proportional to \(\mathbf g\). Its equal values on the repeated \(a\) force that proportion zero, even though \(u(a)\ne0\). Hence \(b\ne2a\), \(F_4=\operatorname{span}\{\mathbf g,\mathbf u\}\), and \(F_5=\operatorname{span}\{\mathbf g,\mathbf u,C\mathbf u\}\). Because \(\mathbf v\) agrees across the repeated \(a\) while \(\mathbf g\) differs, its \(\mathbf g\)-coefficient is zero. If \(a=2b\), it would therefore have to vanish at \(a\) with \(u(a)=0\), but its actual value there is \(-V(a)=a^3b^2/30\ne0\). This earns \(a\ne2b\) too. Thus \(\Delta=2S^2-9p=(a-2b)(2a-b)\ne0\) in both cases.

In the repeated case \(A\mathbf u-\eta\mathbf g\) likewise has zero \(\mathbf g\)-coefficient, since on the repeated \(a\) its two values agree. In the zero case, dividing \(\mathbf v\) and \(A\mathbf u-\eta\mathbf g\) by \(\mathbf g\) on the four ghosts gives quadratics in the clock that vanish at zero. Dividing by \(\mathbf u/\mathbf g=\beta c\) yields affine polynomials, with the identities at zero following without division there. Thus in both cases the exact column identities are
\[
 \begin{aligned}
             \mathbf v&=w(C)\mathbf u,\qquad
             A\mathbf u=\eta\mathbf g+z(C)\mathbf u,\\
 w(x)&\coloneqq\frac{2S(5S^2-23p)+6(S^2-4p)x}{5\Delta},\\
 z(x)&\coloneqq\frac{S(S^2-3p)+3(S^2-6p)x}{6\Delta}.
 \end{aligned}
\]
The affine coefficients come from interpolation at the distinct proper \(a,b\), using the values \(-V/-J\) and \(f/-J\) respectively; the replay checks these identities directly modulo \(x^2-Sx+p\).

## 2. The original last ghost equations

Let \(\delta\) be the last ghost's actual diagonal and \(\tau\) its actual tap into the first non-ghost proper raw, interpreted as zero if that raw is later. The only earlier clocks at which \(Q\) can be nonzero are \(r\), if available; all earlier ghosts are at \(0,a,b\). At the last ghost we thus have the exact values
\[
 \begin{aligned}
 u&\coloneqq\delta Q(d)-J(d)+\tau Q(r),\\
 v&\coloneqq\delta(d+S)Q(d)-V(d)+\tau(r+S)Q(r).
 \end{aligned}
\]
The letter \(u\) here is a scalar at the specified actual row. To evaluate \(A\mathbf u\) there, replace the earlier ghost values by \(U_0\), subtract the spurious \(\tau U_0(r)\) because \(\mathbf u\) vanishes on the retained proper row, and account for the last ghost's own value with \(\delta(u-U_0(d))\). The two exact equations are therefore
\[
       0=v-w(d)u,\qquad
       0=f(d)-\tau U_0(r)+\delta(u-U_0(d))-z(d)u .
\tag{1}
\]
In the second equation the true \(\eta g_d\) cancels. Thus it applies whether the last ghost's value of \(\mathbf g\) is zero or nonzero. No higher-order simplifying condition on that ghost has been imposed.

## 3. The zero-tap and interposed eliminations

First let \(\tau=0\). Multiply the two equations in (1) by \(60\Delta\) and \(72\Delta\), respectively, and regard them as \(E_1=A\delta+B,\ E_2=C_2\delta^2+C_1\delta+C_0\). The indicated coefficients are polynomials in \(S,p,d\). Their division-free cross product is
\[
 C_2B^2-C_1AB+C_0A^2
   =2592\Delta\,d^5(d^2-Sd+p)^3
                                [d(6p-S^2)-Sp]^2 .
\]
It must be zero at an actual solution, including any leading coefficient drop. The established \(d\ne0,a,b\) and \(\Delta\ne0\) give \(d(6p-S^2)=Sp\). Since \(p\ne0\), this also earns \(S\ne0\) and \(6p-S^2\ne0\) (otherwise the relation forces both to fail together, implying \(p=0\)). After substitution \(d=Sp/(6p-S^2)\), the first equation is
\[
                  E_1=\frac{36S^2\delta p^3\Delta(4p-S^2)(5p-S^2)}
                                  {(6p-S^2)^4}.
\]
Distinct \(a,b\) give \(4p-S^2\ne0\). Except at \(S^2=5p\), we get \(\delta=0\). At that exception \(d=S\) and the second equation instead gives \(E_2=72 S^5\delta^2/25\), again \(\delta=0\). This handles the last ghost before the first proper retained row and every actual zero-tap interposition under the stated low-clock premise.

In the interposed case, use clock units \(r\), which is nonzero. The equation degrees allow this scaling even when \(r<0\); all actual entries and clocks in (1) are divided by \(r\), with the primitives and defect columns scaled by their grades. Now \(r=1\) in the formulas, \(S=6/5,p=3/10\), and \(\tau,\delta,d\) in (1) are \(A_{65}/r,\nu,x\). The two equations are affine in the tap. If they are \(a_1\tau+b_1,\ a_2\tau+b_2\) in these units, their cross product is
\[
 a_1 b_2-a_2 b_1
    =\frac{x(x-1)(10x^2-12x+3)}{500}
                                  \bigl[-5\nu^2+(2-4x)\nu+x^2-x\bigr] .
\]
The preceding distinctness \(d\notin\{0,a,b,r\}\) permits removing the outer factors. The discriminant in \(\nu\) of the remaining equation is \(4(9x^2-9x+1)\). This proves the interval exclusion over the reals, with no assumption of positive diagonal or nodes in \([0,1]\).

Finally \(\tau=0\) in this interposed case would give the earlier identity \(d=Sp/(6p-S^2)=r\) in the original units, which is already excluded. Thus the interposition genuinely reads the first retained proper row. The new-clock branch outside the forbidden interval is not classified.

## Replay

The deterministic replay checks three small sets of rational polynomial identities, including cross products without dividing by a leading coefficient and the exceptional zero-tap diagonal identity. It does not run any finite-field sweep.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
