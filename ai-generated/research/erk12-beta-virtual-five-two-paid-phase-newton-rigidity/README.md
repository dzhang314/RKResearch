# Backward-five rigidity for the genuine two-mode first-Beta chart

The **moving** regular signed \(H,K\) chart from the [exact two-mode entrance](../erk12-beta-virtual-five-two-paid-phase/README.md) cannot reach true first-Beta eleven. Unlike the [fixed last-pair calculation](../erk12-beta-virtual-five-two-paid-phase-fixed-tail/README.md), this needs no numerical choice of the last clocks and also handles local receiver rank drops. It is a scoped architectural obstruction, **not** a real order-twelve stage lower bound.

The assumptions are the following. The chart has the actual through-five ingress, fixed pole and actual size-six modes, and full rank thirteen in its grade-six profile model. The twelve aggregate raw sites \(0,e,x\) and the nine live ordinary precursor sites are distinct and avoid the pole. The nine degree-thirteen quadrature cardinals come from the six nonzero disjoint reference atoms as in the [exact lower-order fixture](../erk12-beta-virtual-five-two-paid-phase-nine/README.md); in particular the last five physical precursor rows are distinct live ordinary rows, with no clock at 1 or at a reference atom. All raw family rows are affine in their parameter; the terminal ordinary stage at 1, if used, has \(bA=p\). Changing the earlier bank or making the last-five suffix repeated, nonordinary, or dead is outside this conclusion.

## Rigid causal action extracted from true rooted order

As in the fixed-tail proof, true first-Beta eleven gives
\[
   (p C^j) A-pT_{j+1}(C)\big|_{\mathcal{V}_{10-j}}=0,
   \qquad T_{j+1}(X)=\frac{\int_X^1 (1-u)u^j\,du}{1-X}.
\]
Here \(C\) denotes entrywise clock multiplication and \(\mathcal{V}_n\) denotes the actual rooted-profile space through size \(n\). Put \(S=pA-pT_1(C)\). Since \(S\) kills through ten, attaching an actual unary child and \(j\) leaves shows that \((SC^j)A\) kills \(\mathcal{V}_{9-j}\), including \(j=3\). For any annihilator of \(\mathcal{V}_n\) with \(6\le n\le 10\), actual grade-six rank makes the five rough axes vanish and tests both raw \(H,K\) modes. Barycentric aggregation on twelve raw sites and the pure clock moments through \(n-1\) bound the numerator degree by \(11-n\). The \(H\) moment (polynomial degree at most ten) forces the physical family first moment to match the continued rational value of \(K(e)\); the \(K\) test then forces the numerator's factor \(X-\zeta\). The single remaining family \(\Theta\) coordinate has no ordinary entries. This is the same elementary argument as in the fixed-tail proof and still applies at \(n=6\).

The true \(S\) numerator is therefore proportional to \(X-\zeta\). Its ratio on ordinary live sites, \(r(c_i)=S_i/p_i\), is forced by the degree-thirteen reference-cardinal ratio:
\[
 r(X)=\kappa\frac{J(X)}{D(X)},\qquad
 J(X)=H(X)/X,\qquad
 D(X)=(X-\zeta)(1-X)(X-x).
\]
The last column gives \(r(t)=-T_1(t)\ne0\), fixing nonzero \(\kappa\). The reference, pole and clock guards ensure that this ratio is finite and nonzero at all last five nodes. The identities in the rest of the proof do not require any specific coefficient of \(J\) or \(D\); the degrees only matter at the final contradiction.

List the last five ordinary nodes in **backward chronological order** \(\xi_0=t,\xi_1,\ldots,\xi_4\). On their value vectors define the physical ratio-conjugated row action
\[
       (\mathcal{L}g)_i=\frac{\sum_{h<i}S_h A_{h,i}g(\xi_h)}{S_i}.
\]
The \(A_{h,i}\) in this formula denotes the physical tap **from the row at** \(\xi_h\) **to the donor at** \(\xi_i\); since the chronology has been reversed, \(h<i\). No row outside this suffix contributes. Put \(q_k(X)=\prod_{h<k}(X-\xi_h)\). Because \((S q_k(C))A\) kills through \(9-k\), its residual numerator law implies \(\mathcal{L}q_k\) coincides on the suffix with a polynomial of degree at most \(k+1\) for \(k\le3\). By causality that polynomial vanishes at \(\xi_0,\ldots,\xi_k\), so it is \(\sigma_k q_{k+1}\) for some real \(\sigma_k\). Also \(\mathcal{L}q_4=0\) on all five sites. This uses no assumption that any transfer coefficient is nonzero.

The adjoints of \(p C^j\), divided by \(S\), say that \(\mathcal{L}(X^j/r)-T_{j+1}/r\) agrees on these sites with a polynomial of degree at most \(j\). Comparing Newton coefficients of index \(k>j\), \(k\le4\), gives
\[
 \sigma_{k-1}[X^j/r;\xi_0,\ldots,\xi_{k-1}]
       =[T_{j+1}/r;\xi_0,\ldots,\xi_k] .
\]
All divided differences here are their usual exact sums at distinct sites.

## The transfer forces either a collision or one of two constant profiles

To see the rigidity without introducing algebraic pole roots, set \(U_j=(-1)^{k-1}[X^j/r;\xi_0,\ldots,\xi_{k-1}]\) and \(W_j=(-1)^k[X^j/r;\xi_0,\ldots,\xi_k]\), with \(a=\xi_k\). Direct deletion in the divided-difference sum gives \(U_j=aW_j-W_{j+1}\). Since
\[
          T_{j+1}(X)=\frac{1-X}{(j+1)(j+2)}
                       \sum_{l=0}^j(l+1)X^l,
\]
subtracting successive Newton tests yields
\[
 W_j-W_{j+1}=\sigma B_j,\qquad
 B_j=(j+2)W_{j+1}-((j+2)a+j)W_j+j a W_{j-1},\qquad
 \sigma=\sigma_{k-1}.
\]
Terms multiplied by \(j=0\) are omitted. For a further new site \(z=\xi_{k+1}\) and transfer \(\tau=\sigma_k\), deletion at \(z\) in two successive tests gives the linear system in \(\tau,w=\tau z\)
\[
 \big((j+3)W_{j+1}-(j+1)W_j\big)\tau
       -\big((j+2)W_j-j W_{j-1}\big)w=W_j-W_{j+1}
                 \quad(0\le j<k).
\]
In particular take \(k=2\), so \(a=\xi_2,z=\xi_3\), and \(W\) comes from the first three backward sites. The vector \(W_0,W_1,W_2\) is nonzero: its defining Vandermonde matrix is invertible and the nonzero evaluations of \(1/r\) are multiplied only by nonzero nodal denominators. In the next two-equation system the first two coefficients evaluated at \((\tau,w)=(1,a)\) become \((1-\sigma)B_j\). Thus if \(\sigma\ne1\) and the system is invertible, its unique answer is \((\sigma/(1-\sigma),a\sigma/(1-\sigma))\). If \(\sigma\ne0\), this forces the forbidden collision \(z=a\).

For completeness here are all singular cases. The earlier two rows in the equation with \(B_j\) read
\[
 \begin{split}
 (1+2\sigma a)W_0-(1+2\sigma)W_1&=0,\\
 (1+\sigma(3a+1))W_1-(1+3\sigma)W_2-\sigma a W_0&=0 .
 \end{split}
\]
Away from \(\sigma=-1/2,-1/3\), they imply \(W_0\ne0\) and give determinant
\[
     \frac{-12W_0^2\sigma^2(a-1)^2(\sigma-1)}
                  {(2\sigma+1)^2(3\sigma+1)}
\]
in the next system. Thus only \(0,1,-1/2,-1/3\) remain.

- At \(\sigma=-1/2\), these rows yield \(W_0=0\), \(W_2=(3a-1)W_1\), so \(W_1\ne0\). The actual determinant is \(-9W_1^2\), and the collision conclusion applies.
- At \(\sigma=1\), the two columns of the next system are proportional, and the necessary right-hand-side difference \((W_1-W_2)-a(W_0-W_1)\) is \(W_0(a-1)^2/6\ne0\). Thus the system itself is inconsistent.
- At \(\sigma=0\), \(W_0=W_1=W_2\). The order-two divided differences of \(g=(1-X)/r\) and \(Xg\) both vanish on the first three sites, so its interpolating polynomial there is constant. As \(r(t)=-T_1(t)\), this constant is \(-2\). The same property propagates to the fourth **and fifth** sites. Indeed, whenever it holds on the previous \(k\ge3\) sites, their moments for \(1/r\) satisfy \(U_j=U_0\ne0\) for \(j\le k-1\) (evaluate \(1/r=-2/(1-X)\) at them, then use the divided difference of a simple pole). The \(j=0\) linear test for the new pair forces its transfer to be zero because the new clock is not 1. The \(j=0\) Newton test now says the new divided difference of \(T_1/r\) vanishes, hence its prior constant value is maintained.
- At \(\sigma=-1/3\), the earlier two equations force \(W_0=W_1=0\) (their remaining factor is \(2(a-1)^2\)), so the divided differences of \(1/r\) and \(X/r\) say \(r\) is constant on the first three sites. If \(r\) is constant on the previous \(k\ge3\) sites, their highest divided difference of \(1/r\) is zero. The \(j=0\) Newton test then makes \(T_1/r\) still affine with the same coefficients at the new site. Because its clock is not 1, the ratio stays constant. This also propagates through the fifth site.

Thus on five distinct nonendpoint sites with live ratios, any such true causal suffix has **either \(r=-T_1\) identically on those sites, or constant \(r\)**. Earlier rank drops and zero transfer values are covered by this dichotomy.

On the actual ratio \(\kappa J/D\), constant \(r\) would give five distinct roots of the nonzero quartic \(\kappa J-r(t)D\). The profile \(r=-T_1\) would instead give five distinct roots of \(\kappa J+T_1D\), a degree-at-most-four polynomial nonzero because its value at \(\zeta\) is \(\kappa J(\zeta)\ne0\). Both are impossible. No upper bound is changed.

## Replay

Run with Python 3 and SymPy:

~~~sh
python3 -B check.py
sha256sum -c MANIFEST.sha256
~~~

The script independently checks the determinant factorization, every algebraic exceptional case, the deletion identity on symbolic distinct samples, and the nonzero quartic guards. The passage from actual rooted adjoints to the causal Newton action and the two constant-profile propagations are given in the proof above.
