# Order-nine strict SDIRK with A- or L-stability needs eleven sequential layers

An order-nine strict SDIRK method over the reals needs at least **eleven sequential layers** if it is A-stable. There is an L-stable rational method with exact order nine and eleven layers (488 physical stages). Consequently eleven is the minimum for either stability requirement, without a bound on the total stage count. The lower bound even counts only dependency paths ending at a stage with nonzero output weight. Here a path of length \(d\) has \(d+1\) layers.

The [compact follow-up](../sdirk-nine-stable-depth-compact/README.md) gives **37-stage real-algebraic** and **47-stage rational** witnesses for the same L-stable function, still at the optimal eleven layers. The 488-stage realization below is retained as the initial construction.

For comparison, without a stability requirement the [minimum is eight layers](../strict-sdirk-depth-over-rings/README.md#order-nine), attained by the 13-stage order-nine method. This result does not determine the stable minimum **stage count**. It is a written proof with exact arithmetic replays, not a Lean formalization.

## Lower bound: rule out every rational function from ten or fewer layers

Write \(A=\gamma I+N\), with \(\gamma\ne0\) and \(N\) strictly lower triangular. If every path ending at a stage with nonzero output weight has at most \(m\) vertices, then \(\mathbf b^\mathsf T\!N^j\mathbf1=0\) for \(j\ge m\), by expansion over paths. The scalar stability function is therefore
\[
 R(z)=1+\sum_{j=0}^{m-1}
    (\mathbf b^\mathsf T\!N^j\mathbf1)
    \left(\frac{z}{1-\gamma z}\right)^{j+1}.
\tag{1}
\]
If \(\gamma<0\), A-stability forces the pole at \(1/\gamma\) to be removable. Then \(R\) is a polynomial, and boundedness on the negative real axis would make it constant, in conflict with \(R'(0)=1\). Thus \(\gamma>0\).

If \(m\le10\), put \(u\coloneqq\gamma z\) and \(r\coloneqq1/\gamma>0\). Equation (1) has the form \(P(u)/(1-u)^{10}\), with numerator degree at most ten. The chain order conditions impose
\[
 [u^j]P(u)=[u^j](1-u)^{10}e^{ru},\qquad 0\le j\le9.
\tag{2}
\]
The remaining coefficient \(k\coloneqq[u^{10}]P(u)\) lies in \([-1,1]\) by boundedness on the negative real axis as \(u\to-\infty\). On the imaginary axis, A-stability requires
\[
 (1+y)^{10}-P(i\sqrt y)P(-i\sqrt y)\ \ge0\qquad(y>0).
\tag{3}
\]
The repeated-pole reduction concerns scalar stability; see [Kennedy and Carpenter's DIRK review](https://ntrs.nasa.gov/citations/20160005923) for classical background.

The exact certificate in **lower.js** shows that for each admissible pair \((r,k)\), (3) is strictly negative at one of 25 specified positive rational values of \(y\). Here is how its bounds cover the unbounded parameter rectangle. For \(y=a/b\) the code multiplies (3) by \((9!)^2b^{10}\) and computes \(c(r)+\ell(r)k+vk^2\), with \(v<0\). At \(y=4\), the value at \(k=1\) has a factor of \(r\), with strictly negative quotient on \([0,1/256]\). The derivative in \(k\) is positive at \(k=1\) throughout that interval, so by concavity the value at \(k=1\) bounds all smaller \(k\). At \(y=1\), both polynomials \(c\pm\ell\), expanded about \(r=128\), have all coefficients strictly negative; dropping \(vk^2\) gives a strict upper bound for the tail.

On \([1/256,128]\), the certificate translates both coefficient polynomials to each dyadic \(r\)-interval and bounds a translated polynomial on \([-1,1]\) by its constant term plus or minus the sum of the absolute values of its other coefficients. For each dyadic \(k\)-interval it bounds the product \(\ell k\) by the maximum over the four corners of the two intervals and bounds \(vk^2\) using the closest point to zero. It accepts each rectangle only with a strictly negative upper bound for some \(y\). Exact bisection covers the entire range, with 100 accepted \(r\)-intervals and full \(k\)-coverage for each. All coefficient and interval operations that certify signs use integers.

## Upper bound: construct the scalar function, then realize it as a tableau

Take \(r=83/10\) and \(\gamma=10/83\). In (2) replace the denominator exponent ten by eleven, keep the prescription for \(0\le j\le9\), and set \(P_{10}=3,\ P_{11}=0\). The order-ten Taylor coefficient of \(P(u)/(1-u)^{11}\) differs from that of \(e^{ru}\) by a number in \((15,16)\).

Let \(H(y)\coloneqq (1+y)^{11}-P(i\sqrt y)P(-i\sqrt y)\). The exact computation in **upper.js** shows that the coefficients of degrees zero through four vanish and that the coefficients of \(H(y)/y^5\), in ascending degree, are bounded below by \(31,13,-47,-10,150,2,1\). Since \(2y^3\le y^2+y^4\) on \(y\ge0\),
\[
 H(y)/y^5\ \ge\ 31-52y^2+145y^4+13y+2y^5+y^6 \qquad (y>0).
\]
The quadratic \(31-52Y+145Y^2\) is positive because \(4\cdot31\cdot145>52^2\). Thus the imaginary-axis bound holds. The sole possible pole is to the right of that axis, and the function tends to zero at infinity. The maximum modulus principle on left semicircles gives A-stability, and the zero limit gives L-stability.

For the tableau, use one stage for each of the 486 rooted trees through order nine and one for each of the chains of orders ten and eleven. Sort the stages by tree order. Set \(N_{tv}\) to the multiplicity of \(v\) as a root branch of \(t\), and \(A=(10/83)I+N\). Each strict dependency increases tree height. The longest chain stage has height ten, so there are at most eleven layers.

Solve the linear system in \(\mathbf b\) prescribing the elementary weight \(1/t!\) for the first 486 trees and the coefficients \([z^{10}]R(z),[z^{11}]R(z)\) for the other two. The [tree-interpolation proof](../strict-sdirk-depth-over-rings/README.md#construction) applies: the stage set is closed under taking ancestor-closed rooted subtrees and contracting edges. For \(N\), the weight matrix counts parent-child-preserving maps and factors through their image into triangular surjection and injection matrices with nonzero diagonals. Moving to \(A\) adds only combinations of lower-order rows, by edge contraction. Hence the linear system has a unique rational solution. Its scalar stability function has denominator dividing \((1-\gamma z)^{11}\), numerator degree at most eleven, and agrees with the prescribed function through degree eleven. The difference has identically zero numerator. This gives the desired L-stable tableau, and the nonzero tenth-chain defect proves exact order nine. **modular.js** is a separate check of the original rooted conditions and resulting stability numerator in two prime fields; invertibility and all real stability claims are proved above, not inferred from modular tests.

## General scalar-to-tableau realization

Over the reals, fix \(p\ge3\), \(m\ge p-1\), and \(\gamma\ne0\). Every rational function \(P(\gamma z)/(1-\gamma z)^m\) with \(\deg P\le m\) that matches \(e^z\) through degree \(p\) is the stability function of a strict SDIRK tableau of **exact** order \(p\) and at most \(m\) layers. Use the trees of order at most \(p\) and height at most \(m-1\), the chains through order \(m\), and the order-\((p+1)\) bush. This set is still closed under the two operations used for invertibility. Prescribe ordinary order on the included trees, the desired series coefficients on added chains of order greater than \(p\), and zero elementary weight on the added bush to witness exactness. The stability function agrees through degree \(m\), which determines its numerator. If \(m=p-1\), this also supplies the sole missing order-\(p\) condition (the longest chain).

Conversely, (1) puts every order-\(p\) tableau with at most \(m\) layers in this rational family. The [unrestricted depth lower bound](../strict-sdirk-depth-over-rings/README.md) already rules out \(m<p-1\). Thus when total width is unrestricted, imposing a condition that depends only on the stability function is exactly a repeated-pole rational approximation problem. This equivalence does not preserve a prescribed number of physical stages.

## Replay

Run from this directory with Node.js:

    sha256sum -c SHA256SUMS
    set -o pipefail
    for name in lower upper modular; do
      node "$name.js" | diff -u "$name.expected.txt" -
    done
