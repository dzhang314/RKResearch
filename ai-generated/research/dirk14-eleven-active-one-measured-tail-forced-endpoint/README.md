# A single interposed measured stage must be the endpoint

**Theorem.** Retain the degree-five discrepancy, the original nine-row quartic \(p\), and the eleven pairwise distinct active rough abscissae of the [four-row criterion](../dirk14-eleven-active-quartic-four-row-tail-rank-barrier/README.md). Here “active rough” means \(b_i f_i\ne0\); the criterion uses no sign restriction. Suppose the method is a real twenty-stage DIRK of order fourteen, the through-eight stage span \(E_8\) has dimension at least seventeen, and its last five stages consist of four active rough stages and one additional stage \(m\) with \(b_m\ne0\), \(f_m=0\). Then **\(c_m=1\) and the entire \(m\)-th column of \(A\) vanishes**. Thus this stage may be moved to the final position without changing the method. The five abscissae need not be assumed distinct from each other except for the four rough abscissae, which are already distinct.

This is a fixed-quartic support theorem. In particular, merely interleaving a nonendpoint measured stage between the last active rough stages cannot overcome the order-fourteen barrier. No assumption of a terminal rough abscissa at 1, a positive weight, or a global adjoint condition is made.

## Two independent inputs on the final five rows

The subspace of \(E_8\) vanishing on the first fifteen physical rows has dimension at least two. Its restrictions to the four remaining rough rows span at most one dimension: on all eleven rough abscissae it is a polynomial of degree at most seven, and vanishes at seven earlier rough abscissae, by the four-row criterion. Therefore the coordinate vector \(\mathbf e_m\) lies in \(E_8\). There also exists an independent vector \(\mathbf v\in E_8\) that vanishes on those fifteen rows and at \(m\); its rough polynomial is a nonzero multiple of the seven earlier rough nodes' hull.

Write \(Y_i=1-c_i\), \(\theta=Y_m\), and \(\pi(Y)=p(1-Y)\). On either input \(\mathbf u\), order fourteen gives the six native identities
\[
   \sum b_iY_i^j(A\mathbf u)_i=\frac{1}{j+1}\sum b_i Y_i^{j+1}\mathbf u_i,\quad 0\le j\le5 .
\]
For \(\mathbf e_m\) the right side is \(b_m\int_0^\theta t^jdt\). On the eleven rough sites \(A\mathbf e_m\) has degree at most eight.

If \(m\) is the first of the last five, the preceding four-rough theorem already excludes the method. If two or more of the last four rough rows precede \(m\), the rough polynomial of \(A\mathbf e_m\) has nine zeros and is identically zero. The displayed identities for \(j=0,1\) then force \(a_{mm}=\theta=0\).

It remains to consider **exactly one** preceding rough row within the final five. For \(\theta\ne0\) rescale to coordinates \(x=Y/\theta\), so the measured stage lies at 1. Write \(t\) for the first of the final four rough abscissae in these coordinates and \(J\) for the monic hull of the other three. Let \(\widehat\pi(x)=\pi(\theta x)\). On the rough support \(A\mathbf e_m\) is a multiple of the polynomial of its eight preceding rough zeros. Multiplication by the actual weights, proportional to \(1/(\widehat\pi_i H'_{\rm eleven}(x_i))\), therefore gives a multiple of \(1/(\widehat\pi_i J'(x_i))\) on the three later rough sites. The six native identities become one quadrature identity for every \(g\in P_5\):
\[
  \int_0^1 g(x)dx=d\,g(1)+\kappa\sum_{J(r)=0}\frac{g(r)}{\widehat\pi(r)J'(r)} .
\]
The constants absorb nonzero scale factors. The three-node term cannot vanish identically since the integral is not a one-point endpoint evaluation.

For \(g=\widehat\pi\) and \(g=x\widehat\pi\) the three-node term vanishes. Subtraction gives \(\int_0^\theta(\theta-u)\pi(u)\,du=0\). Apart from \(\theta=0\), this quartic equation has exactly two real roots, one near \(0.26072638\) and the other near \(1.19452943\). In both cases \(\widehat\pi(1)\ne0\). This fixes \(d=\int_0^1\widehat\pi/\widehat\pi(1)\). Applying the same quadrature identity to \(J,xJ,x^2J\) determines \(J\) uniquely from the moments \(1/(j+1)-d\). The replay certifies the nonsingular three-by-three determinant in both cases.

## The independent rough input makes both clocks impossible

For \(\mathbf v\), the input on the rough sites is the seven-node hull; its output there is that hull times an affine function. Define, for \(j\le6\),
\[
 \mu_j(t)=\sum_{r\in\{t\}\cup Z(J)}
   \frac{r^j}{\widehat\pi(r)[(x-t)J(x)]'(r)} .
\]
The unknown output at \(m\) adds a constant to the moments since its scaled abscissa is 1. Thus \(\beta\mu_j+\gamma\mu_{j+1}+\eta=\mu_{j+1}/(j+1)\), \(0\le j\le5\), for some constants. This argument alone can admit spurious real solutions: the abscissa and \(J\) must simultaneously obey the independently proved \(\mathbf e_m\) equations.

Let \(D_j(t)=\widehat\pi(t)\mu_j(t)\). Partial fractions give the following cubic polynomial, with no evaluation at a pole:
\[
 D_j(t)=\sum_{\widehat\pi(r)=0}
  \frac{r^j}{\widehat\pi'(r)J(r)}\,\frac{\widehat\pi(t)}{t-r}.
\]
The four roots of \(\widehat\pi\) are simple, and none is a root of the recovered \(J\). The rational identity follows by summing residues at all roots of \(\widehat\pi(x)(x-t)J(x)\); there is no residue at infinity for \(j\le6\).

Eliminating \(\eta\) by taking consecutive differences, form the rows
\[
 (D_{j+1}-D_j,\ D_{j+2}-D_{j+1},\ D_{j+2}/(j+2)-D_{j+1}/(j+1)).
\]
The three-by-three determinants from rows \(j=0,1,2\) and \(j=1,2,3\) must both vanish. They are divisible by \(\widehat\pi(t)\): at each of its four roots the \(D_j\) are proportional to \(t^j\), making the first two columns proportional. Their nominal degree nine also drops to at most eight. Indeed for \(j\le5\) the leading coefficient of \(D_j\) is a common constant times \(1/(j+1)-d\), from the three-site quadrature as \(t\) tends to infinity. The sequence \(v_j=1/(j+1)-d\) satisfies \(v_{j+1}/(j+1)=(1-d)v_j-v_{j+1}+\text{constant}\). Consequently the degree-nine determinant vanishes. This uses only moments \(j\le5\) and precisely the two indicated minors.

After division there are two quartics in the one unknown \(t\). Their monic resultant lies in \((-2.557,-2.555)10^8\) for the first \(\theta\), and in \((-1.225,-1.223)10^{-9}\) for the second. Since the original rough stage has \(\widehat\pi(t)\ne0\), neither choice permits a method. This proves \(\theta=0\) in all surviving cases.

For \(\theta=0\) the six native moments of \(A\mathbf e_m\) vanish. If the five support abscissae are distinct, the first five moments and nonzero weights force \(A\mathbf e_m=0\). Even if \(m\) shares its abscissa with a rough stage, the conclusion holds. With at least two preceding rough rows the rough polynomial has already vanished. With exactly one, its restriction to the three later rough sites is a single multiple of the eight-node hull; at least two of their abscissae are unshared, so the zero pooled moments force this multiple to vanish. The measured weight then gives \(a_{mm}=0\). Earlier rows cannot use this column by triangularity. Permuting this unused stage to the end preserves lower triangularity, the output, and all elementary weights.

The replay pins the four-row theorem and the [sharpened original-core coefficients](../dirk14-eleven-active-rough-weight-physical-order-eleven/README.md). Only the latter's original nine-row quartic, not its particular new stages, enters this argument. The two roots are sign-isolated; after dividing them out the remaining quadratic has strictly negative discriminant. Gaussian cubics, partial-fraction polynomials, and both final resultants use outward real balls. No Lean export or global width exclusion is claimed.
