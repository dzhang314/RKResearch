# The sixth head shares the first nonzero clean clock

> **Scope correction:** The grade-three cyclic generator used below must be assumed or proved separately. The historical form of this argument does not handle the tilted grade-three line. See the [erratum](../erk16-seven-silent-grade-three-generator-erratum/README.md).

In the [seven-silent real ERK16 residue](../erk16-seven-silent-exact-six-head-pools/README.md), let \(a\) be the clock of the first nonzero clean read, and \(x_1,\ldots,x_6\) the six preceding distinct head clocks in physical order. Then
\[
                                a=x_6 .
\tag{1}
\]
Moreover the next nonzero clean clock different from \(a\) must be preceded by a seventh distinct head clock. Thus the first nonzero clean read is not the first occurrence of its numerical clock. This does not exclude the remaining repeated-clock chart.

## 1. Two exact Hermite functionals

Use \(g_j=P(x_j)\ne0\) with \(\deg P=4\), and let \(\mu_j=\kappa/\Lambda_6'(x_j)\) be the nonzero pooled coefficients at the first clean read, where \(\Lambda_m(X)=\prod_{j\le m}(X-x_j)\). Put \(k_j=x_j^2/g_j\). The exact top Newton argument on the first six heads, with scalar inputs \(X^m\), \(1\le m\le5\), gives the functional
\[
 \sum_{j=1}^6
 \frac{x_j^2H(x_j)-t(x_j-x_6)(X^2H)'(x_j)}
                              {g_j\Lambda_6'(x_j)}=0,
                                     \qquad\deg H\le4.
\tag{2}
\]
This is the \(n=6\) case of the [actual one-axis chronology argument](../erk16-three-label-seven-silent-one-axis-chronology/README.md#4-seven-earlier-heads-would-force-the-quartic-degree-to-drop). It does not require a seventh head. As there, \(t\ne0\): otherwise all \(k_j\) would be equal by value interpolation, which either vanishes at a zero clock and forces all \(k_j=0\), or makes the quartic agree with a quadratic at six distinct points.

The exact first-clean scalar primitives of degrees \(1,\ldots,6\), together with the six nonzero pools, give
\[
               \sum_{j=1}^6\frac{(X^2 H)'(x_j)}
                       {g_j\Lambda_6'(x_j)}
                     -\frac{\lambda a^2}{\kappa}H(a)=0,
                                      \qquad\deg H\le5 .
\tag{3}
\]
Here \(\lambda a^2\ne0\) is the actual reduced output of the scaled primitive and \(\kappa\ne0\). All earlier clean scalar inputs vanish for these degrees by the choice of this read.

Write \(B\) for the polynomial numerator of (2) of degree at most five over \(\Lambda_5^2(X-x_6)\), using the simple-pole coefficient representation. The [coefficient comparison](../erk16-low-label-forward-three-invariant-hermite/README.md#2-what-two-consecutive-hermite-tests-force) gives
\[
\begin{aligned}
 B(x_j)&=-t k_j\Lambda_6'(x_j)&& (j\le5),\\
 B(x_6)&=k_6\Lambda_6'(x_6),\\
 \frac{B'(x_j)}{B(x_j)}
   &=\frac{\Lambda_6''(x_j)}{\Lambda_6'(x_j)}
                +\frac2{x_j}-\frac{1+1/t}{x_j-x_6}
                        &&(j\le5,\ k_j\ne0).
\end{aligned}
\tag{4}
\]
At any double site with \(k_j=0\) both \(B(x_j)\) and \(B'(x_j)\) are zero.

## 2. A fresh clean clock is impossible

First assume \(a\) distinct from all head clocks. The annihilator in (3) has a numerator \(D\) of degree at most six over \(\Lambda_6^2(X-a)\): there are thirteen jet coordinates against six tests, and the seven possible numerator coefficients give linearly independent residue functionals. At a double head its derivative coefficient gives
\[
 D(x_j)=k_j\Lambda_6'(x_j)(x_j-a).
\tag{5}
\]
For \(k_j\ne0\), the ratio of its value and derivative coefficients is \(2/x_j\); equivalently
\[
       \frac{D'(x_j)}{D(x_j)}
          =\frac2{x_j}+\frac{\Lambda_6''(x_j)}{\Lambda_6'(x_j)}
                                     +\frac1{x_j-a}.
\tag{6}
\]
At a zero head both the value and derivative of \(D\) vanish. At the simple site \(a\), (3) requires \(D(a)/\Lambda_6(a)^2=-\lambda a^2/\kappa\ne0\).

Compare (4)–(5) at the first five heads. The numerator difference has degree at most six and vanishes there, so
\[
                        D=-\frac{X-a}{t}B+L\Lambda_5,
                                     \qquad\deg L\le1 .
\tag{7}
\]
At a nonzero one of the first five heads, subtract the ratios (4), (6) and differentiate (7); the additional term is
\(L(x_j)/[(x_j-a)k_j(x_j-x_6)]\).
This gives \(L(x_j)=(1+1/t)k_j(x_j-a)\). Evaluation of (7) at \(x_6\) gives the same formula there. If any of the first five clocks is zero, the two numerators have double zeros there, so \(L(0)=0\); if \(x_6=0\), the sixth value yields \(L(0)=0\) as well. Therefore
\[
                    L(x_j)P(x_j)=(1+1/t)x_j^2(x_j-a)
                                   \qquad(1\le j\le6).
\tag{8}
\]
The difference has degree at most five and vanishes at six distinct nodes, hence it is identically zero. As \(P\) is genuinely quartic, this forces \(L=0\) and \(t=-1\). But (7) would make \(D(a)=0\), contradicting the clean simple coefficient. A fresh clock is impossible.

## 3. A repeated clock must be the sixth

Suppose now \(a=x_k\) for some \(k\). The simple value in (3) is at a double head, so the numerator \(D\) has degree at most five over \(\Lambda_6^2\) (twelve jet coordinates against six tests). At every head \(D(x_j)=k_j\Lambda_6'(x_j)\) from the derivative coefficient. Consequently
\[
                                  D=-B/t+\gamma\Lambda_5 .
\tag{9}
\]
For a nonzero \(j\le5\) other than \(k\), compare ratios exactly as before, with the factor \(X-a\) absent. This gives \(\gamma=(1+1/t)k_j\). The sixth value gives this same equality at \(j=6\), even if \(k=6\). A zero head among \(j\ne k\) gives \(\gamma=0\) by the double zero if \(j\le5\), and by the value if \(j=6\). Thus at the five clocks with \(j\ne k\),
\[
                             \gamma P(x_j)=(1+1/t)x_j^2 .
\]
Again the degree bound (four here) gives a polynomial identity. Hence \(\gamma=0\), \(t=-1\), and \(D=B\). If \(k\le5\), the ratio of value coefficient to derivative coefficient at this double site in (3) has an additional nonzero contribution
\(-\lambda a^2\Lambda_6'(a)/(\kappa k_k)\), compared with the ordinary \(2/a\). With \(t=-1\) the \(B\)-ratio in (4) has no such term. Since \(D=B\), this is impossible. Thus \(k=6\), establishing (1).

## 4. There must be another head before the next new clean clock

Let \(b\notin\{0,a\}\) be the next distinct nonzero clean clock. If no new head clock preceded its read, the actual clean pure identities through \(C^4\mathbf w\) would give head pools \(\kappa_b/\Lambda_6'(x_j)\) on the same six clocks. Here \(\kappa_b=0\) is allowed. Every earlier nonzero clean input is at \(a\), with one aggregate coefficient \(\eta\). For \(m=1,\ldots,6\), compare the ordinary scalar primitive at \(b\) with that at \(a\), using the same head pools. After dividing each clean equation by its nonzero \(\lambda\), the two scalar constants \(\sigma,\eta'\) independent of \(m\) satisfy
\[
                           b^{m+1}=\sigma a^{m+1}
                                               +(m+1)\eta' a^m .
\]
Divide by \(a^m\) and take a second difference in \(m\). It forces \(a(b/a)^{m+1}(b/a-1)^2=0\), contrary to \(b/a\notin\{0,1\}\). A new head clock must therefore occur before the next distinct clean read.

This is a chronological statement about the actual seven-silent residual, not a complete width-25 exclusion.
