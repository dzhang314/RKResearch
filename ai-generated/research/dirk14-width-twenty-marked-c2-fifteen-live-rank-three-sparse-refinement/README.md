# Two early-clock refinements for the fifteen-label fifth-rank-three case

**Scope.** Continue the actual marked \(C(2)\) width-20 rank-three chart of the [chronology exclusion](../dirk14-width-twenty-marked-c2-fifteen-live-rank-three-chronology/README.md). This packet refines two surviving sparse cases: all four ghosts before the first proper dirty, exactly three pooled scalar-feed labels; or the fourth ghost interposed before the second proper dirty, with exactly two pooled labels. Neither remaining whole branch is excluded. Keep the graph evaluation \(\ell\), actual fourth ghost clock \(r\), and actual first and second proper dirty clocks \(a,b\).

## 1. All-early three labels: a prescribed fourth clock and a real quartic for the first dirty clock

Let \(p\in x\mathcal P_2\) be the true prefix-zero input's nonzero scalar profile and write \(I=Jp,\ I_1=J[xp],\ H=J^2p\). The actual early fourth ghost is explicit, \(\ell(p)\ne0\), \(\ell(I)=\ell(I_1)=0\), and \(\ell((x-r)I)=0\). The two covariance tests on \((x-r)p\) also hold. If the pooled support of three labels avoided \(r\), an earlier ghost would have to share \(r\) to cancel its unit graph coefficient there, leaving at most two other physical labels. Thus the support is \(\{r,u,v\}\). The two covariance tests on \((x-r)p\) give \(p(u)=p(v)=0\). If either \(u\) or \(v\) were zero, that atom would vanish on every scalar profile used in the preceding two-label proof, yielding the same contradiction. Hence \(u,v\) are both nonzero. Scale \(p\) to \(x(x-u)(x-v)\).

The covariance on \(I\) would make \(I(u)\) and \(I(v)\) simultaneously zero if either were zero. This is impossible since \(I\) would then have double roots at both \(u,v\) and at zero, exceeding its degree. If \(I(r)=0\), the two weighted \(I\) equations similarly force both \(I(u),I(v)\) to vanish. Thus \(p(r), I(r), I(u), I(v)\) are all nonzero. Put \(s=u+v,\ t=uv\). Let \(\psi\) be the affine interpolant of \(I_1/I\) at \(u,v\). The equations \(\ell(I)=\ell(xI)=\ell(I_1)=0\) imply \(I_1(r)=\psi(r) I(r)\), since the weight at \(r\) is nonzero. Write \(Q=x^2-sx+t\). The exact arithmetic is
\[
 \psi(x)=\frac{6(s^2-4t)x-st}{5(2s^2-9t)},\qquad
 I_1(x)-\psi(x)I(x)=
         x^2 Q(x)\frac{(s^2-6t)x+st}{10(2s^2-9t)} .
\]
The guard on \(2s^2-9t\) follows from the exact nonzero resultant of \(I\) and \(Q\), \(-t^3(2s^2-9t)/144\). Since \(p(r)\ne0\), the fourth clock is \(r=-st/(s^2-6t)\); the denominator cannot be zero, as that would force \(s=0\) then \(t=0\). Also \(s\ne0\) because \(r\ne0\). The exact formula for \(I(r)\ne0\) excludes \(5s^2-24t=0\).

At the first proper dirty row the only earlier nonzero input value of \(\mathbf v\) is the fourth ghost, and all earlier \(A\mathbf v\) values are zero. Consequently the actual clean primitives require
\[
                (a-r)p(a)H(a)-I(a)(I_1(a)-rI(a))=0.
\]
After uniform scaling so \(s=1\), use \(\theta=t/s^2\) and \(y=a/s\) for the normalized variables. Exact substitution of \(r\) and removal of the nonzero factors \(a^4\) and the denominator give the quartic
\[
             (1-3\theta)y^4+(-16\theta+48\theta^2)y^3
             +(10\theta-12\theta^2)y^2-20\theta^2y+20\theta^3=0 .
\]
Reality and distinctness require \(\theta<1/4,\theta\ne0\), and the earlier guards give \(\theta\ne1/6,2/9,5/24\). The discriminant of this quartic is
\[
             -1280\theta^7(3\theta-1)(5\theta-1)(9\theta-2)
                                                     (24\theta-5)^4 .
\]
Its leading coefficient is nonzero throughout \(\theta<1/4\). On \((0,1/5)\) and on \((2/9,1/4)\) the number of real roots is constant by the nonzero discriminant; exact Sturm tests at \(1/10\) and \(6/25\), respectively, give no real roots. Therefore any real survivor has \(\theta<0\) or \(1/5\le\theta<2/9\), with \(\theta\ne5/24\). This is a necessary normalized interval, not existence on it.

## 2. Interposed two labels: the first two dirty rows must distinguish both genuine grade-six heads

Use the established normalized special shape \(a=1,\ r=7/8\), with first three ghost clocks \(r,u,v\) where \(u,v\) are the roots of \(x^2-\tfrac65 x+\tfrac3{10}\). The true \(\mathbf h=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\) is supported at the two \(r\) rows with equal nonzero values. Write \(\mathbf k=A\mathbf h\). The first proper ghost sees only the origin and itself; at the next, whose clock \(u\) or \(v\) differs, \(C(2)\) and zero \(\mathbf h\) force a nonzero tap into that first proper ghost, hence a nonzero \(\mathbf k\). Therefore \(F_4=\operatorname{span}(\mathbf h,\mathbf k)\). On the first three ghosts the true \(A\mathbf v\) is zero and its grade-four defect is in \(F_4\). The values \(\mathbf k_u,\mathbf k_v\) are thus \(\kappa I(u),\kappa I(v)\) for one nonzero \(\kappa\), since \(I\ne0\) at both roots. It follows \(F_5=\operatorname{span}(\mathbf h,\mathbf k,C\mathbf k)\) by the independent reads at the two distinct live \(\mathbf k\)-clocks and the first live \(\mathbf h\)-clock.

On dirty rows \(A\mathbf h\) and \(A\mathbf k\) vanish. The genuine sixth pure traces there are consequently spanned by
\[
                \boldsymbol\rho=A\mathbf c^{\odot5}-\mathbf c^{\odot6}/6,
                 \qquad \mathbf W=A(C\mathbf k)/\kappa .
\]
Indeed through grade six a pure product or clock mark of a lower pure vector is still supported on the ghost space; a new pure extension is \(AF_5\) or the scalar primitive defect of degree five. This follows by applying the unary extension and rooted-product rules to lower scalar profiles plus their pure differences; the two other \(AF_5\) directions vanish on dirties. The \(AF_5\) direction in the display can be read as \(A(C-rI)\mathbf k/\kappa\) because \(A\mathbf k=0\) there. Thus only the two taps to \(u,v\) contribute, with donor values \((u-r)I(u),(v-r)I(v)\).

The scalar row at \(a=1\) is exact through degree four and sees just \(0,u,v\), since \(a\) is explicit and its first \(r\)-tap is zero from \(A\mathbf h(a)=0\). At \(b\) the two \(r\)-ghost taps cancel for scalar data, so its scalar quadrature on \(0,u,v,1,b\) is exact through degree four. All five labels in that quadrature are distinct by the prior \(b\) guards. The arithmetic therefore uses **the unique actual** quadrature weights, not freely chosen controls. The \(W\) values may be found by integrating the degree-two interpolation of its donors with zero at the origin for \(a\), and the degree-four interpolation with additional zeros at \(1,b\) for \(b\). The degree-five residuals \(\rho(1),\rho(b)\) are negatives of the integrals of the corresponding monic nodal degree-five polynomials \((x-1)^2p\) and \((x-1)(x-b)p\), respectively. The exact expressions give
\[
               \det\begin{pmatrix}\rho(1)&W(1)\\\rho(b)&W(b)\end{pmatrix}
                =\frac{b^3(b-1)^3(b-3/4)^2}{24000(b-u)(b-v)} .
\]
On the first two actual dirty proper rows, the true \(F_6\) trace has rank two, because the two nonzero heads are at distinct clocks and span \(\mathbf w\mathcal P_1\). Thus this determinant is nonzero and the actual second proper dirty clock is not \(3a/4\) in original units. This only prices the actual degree-six first-two rank, not all the higher order conditions of a candidate.

## Replay

Both exact modes check the quartic arithmetic and the quadrature determinant. The fast mode constructs the unique interpolation by two-root polynomial inversion, and the direct mode uses explicit Lagrange integrals at both roots. No numerical root fitting or native Lean certification is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
