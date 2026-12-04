# One true square removes the nonuniform fifth trace in both nonlocalized reverse bands

Consider the original real strictly explicit order-16 width-26 chart with \(f_8=10\), zero first reverse seed, actual \(\dim L_6=7\), and seed-supported \(P=E_8^\perp\). There are seventeen physical quadratic seed sites on at least fifteen numerical seed clocks. In the polynomial and divided reverse bands **every actual fifth seed trace is a uniform ordinary polynomial of degree at most five**. In particular, neither of these bands can have a nonzero fifth seed trace and empty uniform fifth trace. This deduction needs no chronology or number of living offseed sites.

The original high seed-supported empty-uniform branch has a nonzero fifth trace by the [actual fifth ingress](../erk16-real-rank-seven-seed-only-eighteen-empty-uniform-only/README.md#3-no-uniform-fifth-trace-at-most-eighteen). Combined with the [localized exclusion](../erk16-real-rank-seven-seventeen-localized-empty-uniform-closed/README.md), the result below removes the entire seventeen-site empty-uniform branch. A positive uniform fifth trace and other rank/support charts remain.

## 1. The paid square and the signed interpolation

Write \(x_i=c_i\) for original numerical clocks of the physical seed sites and \(\mathbf d\) for the quadratic reverse seed. Choose an actual \(\mathbf w\in F_5\) and let \(W\) be its seed restriction. The genuine tree product gives \(\mathbf w^{\odot2}\in E_{10}\), because the two grades add to ten when the roots of the two trees are identified. The same paid square pairing for the real localized surplus is used in [the original fourth-grade row proof](../erk16-real-rank-seven-seventeen-third-trace-fixed/README.md#5-shape-of-the-actual-quadratic-labels). Every row of \(L_4\) annihilates \(E_{10}\), by the [genuine reverse order pairing](../erk16-real-fourth-reverse-surplus-localized/README.md#3-the-actual-extra-is-a-localized-signed-row). In particular it annihilates this square irrespective of the actual number or weights of living sites.

A signed row nonzero at each physical seed and annihilating the ordinary powers through degree fifteen forces all seventeen numerical seed labels distinct: if there were at most sixteen labels, the ordinary Vandermonde would force each signed pool to vanish, impossible because seventeen physical sites on at least fifteen labels have a singleton. For these seventeen distinct real clocks put
\[
                         D(X)=\prod_{i\text{ seed}}(X-x_i).
\]
Their moment-nullspace for degrees zero through fifteen is one-dimensional and consists of nonzero scalar multiples of \(1/D'(x_i)\). This follows by comparing the degree-sixteen coefficient in Lagrange interpolation. In particular \(\sum_i p(x_i)/D'(x_i)\) is the leading coefficient at degree sixteen for any \(\deg p\le16\). These are ordinary scalar calculations on the original seed sites.

## 2. Polynomial band: one forbidden leading coefficient

The [actual early-surplus classification](../erk16-real-rank-seven-four-to-fourteen-labels-excluded/README.md#1-the-early-surplus-gives-one-of-three-exact-bands), together with the [actual bound](../erk16-real-reverse-surplus-by-grade-four/README.md), places the first surplus at an actual \(\tau\le4\). In the polynomial band the first extra lies in \(D_{\tau+1}\setminus D_\tau\). The true rank then gives \(L_\tau=D_{\tau+1}\), and the actual clock mark and the next paid rank force \(L_{j+1}=D_{j+2}\) at each step through six. In particular \(L_4=D_5\) and
\[
                  \mathbf d\odot\mathbf c^{\odot4}\in L_4,
                  \qquad P=D_7 .
\tag{1}
\]
The genuine quadratic product of \(\mathbf w\in F_5\) gives \(\mathbf d\odot\mathbf w\in P\), so \(W\) is a polynomial of degree at most six. Suppose its degree is six.

The signed moments of \(\mathbf d\) vanish through degree fourteen since the first seven true polynomial marks lie in \(P=E_8^\perp\). Also \(\mathbf d\odot\mathbf c^{\odot7}\in P+CP\subset E_7^\perp\), and the actual grade-seven trace of \(C^2\mathbf w\) is \(X^2W\). Pairing these two rows gives \(\sum_i d_i x_i^9W(x_i)=0\). Its leading term with the already paid moments proves the signed moment of degree fifteen, as in the [seventeen-clock calculation](../erk16-real-rank-seven-seventeen-third-trace-fixed/README.md#5-shape-of-the-actual-quadratic-labels). Therefore \(d_i=\kappa/D'(x_i)\), \(\kappa\ne0\), by Section 1.

Now evaluate (1) on the genuine square of \(\mathbf w\). Its value is
\[
                     \kappa\sum_i\frac{x_i^4W(x_i)^2}{D'(x_i)} .
\]
The polynomial \(X^4 W(X)^2\) has degree sixteen, and the value is \(\kappa\) times the square of the nonzero leading coefficient of \(W\), not zero. This contradicts the genuine \(L_4\)-versus-\(E_{10}\) orthogonality. Thus \(W\) has degree at most five. No cubic product or later-grade approximation is needed.

## 3. Divided band: one forbidden pole residue

In the divided band the [same early-surplus classification](../erk16-real-rank-seven-four-to-fourteen-labels-excluded/README.md#1-the-early-surplus-gives-one-of-three-exact-bands) starts from a true extra \(\mathbf h_0\in L_\tau\). Its correction is \(\mathbf g=(\mathbf h_0-\mathbf d Q_0(\mathbf c))/r\) for a nonzero coefficient \(r\) and \(\deg Q_0\le\tau-1\), after changing the reflected variable to the ordinary clock. Thus the correction subtracts a member of \(D_\tau\subset L_\tau\); after a possible overall sign choice we have
\[
             \mathbf g\in L_\tau\subset L_4,\qquad
             \mathbf d=(C-\xi I)\mathbf g,\qquad
             P=\mathbf g\,\mathbb R[X]_{\le6}(\mathbf c).
\tag{2}
\]
The real denominator clock \(\xi\) is **outside every numerical seed clock**. Since \(P\) is seed-supported, so is \(\mathbf g\). All its physical seed entries are nonzero. The genuine product \(\mathbf d\odot\mathbf w\in P\) now gives \(W(X)=J(X)/(X-\xi)\) on seeds, with \(\deg J\le6\). It suffices to rule out \(J(\xi)\ne0\).

As in the [seventeen-clock calculation](../erk16-real-rank-seven-seventeen-third-trace-fixed/README.md#5-shape-of-the-actual-quadratic-labels), the signed moments of \(\mathbf g\) vanish through fourteen by its first seven true marks in \(P\). Its true pairing with \(\mathbf w\) gives \(\sum_i g_iJ(x_i)/(x_i-\xi)=0\). Divide \(J\) by \(X-\xi\); the polynomial part has degree at most five and pairs to zero. Under \(J(\xi)\ne0\) this proves \(\sum_i g_i/(x_i-\xi)=0\). The relation \(x_i=\xi+(x_i-\xi)\) inductively gives signed moments through degree fifteen for \(\widetilde g_i=g_i/(x_i-\xi)\), using the moments of \(\mathbf g\) through degree fourteen. Section 1 therefore gives seventeen distinct numerical clocks and
\[
                                 g_i=\kappa(x_i-\xi)/D'(x_i),\qquad \kappa\ne0 .
\]
In particular \(D(\xi)\ne0\).

Evaluate the true early row \(\mathbf g\in L_4\) on the genuine square. It gives
\[
                     \kappa\sum_i\frac{J(x_i)^2}{(x_i-\xi)D'(x_i)}
                                   =-\frac{\kappa J(\xi)^2}{D(\xi)}\ne0 .
\]
Indeed the polynomial part after division of \(J^2\) by \(X-\xi\) has degree at most eleven and is killed by the signed interpolation. The remaining pole uses \(\sum_i 1/[(\xi-x_i)D'(x_i)]=1/D(\xi)\), the Lagrange formula for the constant one evaluated outside the seed clocks. This again contradicts orthogonality to \(E_{10}\). Thus \(J(\xi)=0\), and \(W\) is an ordinary polynomial of degree at most five. The proof uses no unearned nonzero ordinary weights or additional exact arithmetic.

This is a grade-paid mathematical exclusion, not an end-to-end Lean theorem and not an unconditional stage-bound improvement.
