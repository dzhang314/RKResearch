# Two scalar moment identities exclude the late silent singleton resonance

**Scoped theorem.** In the real marked width-20 order-14 \(C(2)\) tableau of the [silent singleton analysis](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-silent-fifth-resonance/README.md), there cannot be at least five dirties before the proper clean. Together with the [early-clean exclusion](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-silent-early-clean-exclusion/README.md), this excludes the entire thirteen-singleton, two-clean, silent \(F_5\subset K,\ f_5=3\) case. The theorem does not address tableaux with fewer than two nonterminal weighted clean rows.

The late-resonance proof pays the actual first five distinct nonzero dirty clocks \(z_1,\ldots,z_5\), the fixed \(P=D/(x-r)\) with \(D=L_7'/56\) and \(r\) a proper fixed Lobatto root, and \(P(z_i)\ne0\) for every such clock. The four- and five-node recurrences in that proof have the same nonzero endpoint \(d=z_5\), with reciprocal parameters \(\sigma=1/\eta\) and \(\sigma+1\), respectively, where \(\eta\ne0,-1\). The physical prefix, not a numerical sorting of its clocks, defines these nodes.

## 1. The four-node recurrence rules out all exceptional positive integers

Put \(t_i=z_i/d\), so \(t_5=1\). Define the two monic hulls and the actual scaled moments
\begin{equation}
 \begin{aligned}
 U(t)&\coloneqq\prod_{i=1}^4(t-t_i),&
 V(t)&\coloneqq(t-1)U(t),\\
 m_j&\coloneqq
    \sum_{i=1}^4\frac{t_i^{j+1}}{P(dt_i)U'(t_i)},&
 n_j&\coloneqq
    \sum_{i=1}^5\frac{t_i^{j+1}}{P(dt_i)V'(t_i)} .
 \end{aligned}
\end{equation}
The two proved recurrences, after dilation, are
\begin{equation}
 (j+2-\sigma)m_{j+1}=(j+2)m_j,\qquad
 (j+1-\sigma)n_{j+1}=(j+2)n_j,\qquad 0\le j\le5 .
\end{equation}
All four and all five weights in these definitions are nonzero. Also \(\sigma\ne0,-1\).

If \(\sigma=5,6,7\), the first recurrence forces \(m_{\sigma-2}=0\), and then \(m_0,\ldots,m_3=0\) by backward substitution. This is impossible by the four distinct nodes and their nonzero weights.

For \(\sigma=k\in\{1,2,3,4\}\), the same recurrence makes \(m_j\) a common nonzero multiple of the falling factorial \((j+1)(j)\cdots(j+2-k)\) through \(j=6\). For \(k=1\) this follows forward from \(m_0\); for the other three integers the initial entries vanish and the first remaining entry determines them all. The common multiple is nonzero by Vandermonde. Thus on polynomials \(\varphi\) of degree at most six the four-node sum is a nonzero multiple of \((t\varphi)^{(k)}(1)\). Taking \(\varphi=U h\) for \(h\in\mathcal P_2\) makes the sum zero. For \(k=1,2\), \(h=(t-1)^k\) would give \(U(1)=0\), impossible. For \(k=3\), \(h=1,t-1,(t-1)^2\) forces derivatives one through three of \(tU\) at one to vanish, so \(tU\) has the form
\[
             \mathrm{const}+\beta(t-1)^4+(t-1)^5 .
\]
For \(k=4\) the same tests give derivatives two through four zero, and the form is
\[
             \mathrm{const}+\beta(t-1)+(t-1)^5 .
\]
In either case the derivative has at most two distinct real zeros, whereas the five distinct real roots of \(tU\) require four by Rolle's theorem. These cases are impossible as well.

## 2. The actual sixth four-node moment supplies the seventh five-node moment

Since \(\sigma\notin\{1,\ldots,7\}\), every recurrence denominator is nonzero. The first four weights have \(m_0\ne0\), since otherwise \(m_0,\ldots,m_3\) would vanish. Also \(n_0\ne0\), either by the same argument or by the relation below. At the four nodes one has \(V'(t_i)=(t_i-1)U'(t_i)\); at the fifth the factor \(t_i-1\) vanishes. Therefore the moment relation
\[
                           m_j=n_{j+1}-n_j
\]
is exact for every \(j\), not only through the recurrence order. In particular \(m_0/n_0=(1+\sigma)/(1-\sigma)\).

Write \((b)_j=b(b+1)\cdots(b+j-1)\) for the rising factorial, with \((b)_0=1\). The two recurrences give
\[
   m_j/m_0=(2)_j/(2-\sigma)_j,\qquad
   n_j/n_0=(2)_j/(1-\sigma)_j,\qquad 0\le j\le6.
\]
Now the exact relation \(n_7=n_6+m_6\) extends the second formula to \(j=7\): the difference of the two consecutive proposed five-node moments is precisely \((1+\sigma)/(1-\sigma)\) times the corresponding proposed four-node moment. No seventh-degree scalar stage primitive is assumed.

Let \(\mathcal M\) be the actual normalized five-node functional whose monomial values are \(n_j/n_0\). Multiplying the node weights by \(P(dt_i)\) leaves \(t_i/V'(t_i)\) times the common normalization. By interpolation at five distinct nodes, \(\sum_i t_i^j/V'(t_i)=0\) for \(0\le j\le3\). Hence
\[
             \mathcal M(P(dt))=\mathcal M(tP(dt))=\mathcal M(t^2P(dt))=0 .
\]
Their degrees are at most seven, all paid. Since \(D(dt)=(dt-r)P(dt)\), it follows that
\[
                           \mathcal M(D(dt))=\mathcal M(tD(dt))=0 .
\]

## 3. A repeated zero forces the endpoint and a positive integral

The explicit coefficients of \(D\) are
\[
 D(x)=1-27x+225x^2-825x^3+1485x^4-1287x^5+429x^6
     =\sum_{j=0}^6\frac{(-6)_j(9)_j}{(2)_j j!}\,x^j .
\]
Define
\begin{equation}
 Q(x)\coloneqq\sum_{j=0}^6
        \frac{(-6)_j(9)_j}{(2-\sigma)_j j!}\,x^j .
\end{equation}
Multiplying the two moment equations for \(D\) by \(1-\sigma\) gives respectively
\[
       dQ'(d)+(1-\sigma)Q(d)=0,\qquad dQ'(d)+2Q(d)=0 .
\]
Indeed, ratios of the consecutive rising factorials convert the first moment to the coefficient multiplier \(j+1-\sigma\) and the second to \(j+2\). As \(\sigma\ne-1\) and \(d\ne0\), \(Q(d)=Q'(d)=0\).

The coefficients of \(Q\) satisfy
\[
        x(1-x)Q''+(2-\sigma-4x)Q'+54Q=0 .
\]
This follows by equating two consecutive coefficients in its defining sum. If \(d\ne0,1\) were a root of multiplicity at least two, the first term would have strictly lower vanishing order there than either of the others, a contradiction. Thus \(d=1\).

At one the two coefficients give
\[
 Q(1)=\frac{(-7-\sigma)_6}{(2-\sigma)_6},\qquad
 Q'(1)=-\frac{54}{2-\sigma}\frac{(-7-\sigma)_5}{(3-\sigma)_5}.
\]
For completeness, these finite evaluations follow from
\(\sum_j(-1)^j\binom{k}{j}(b)_j/(c)_j=(c-b)_k/(c)_k\): Pascal's identity gives the induction by subtracting \(b/c\) times the preceding sum with both \(b,c\) increased by one. Thus the simultaneous zero forces \(\sigma=-7,-6,-5,-4\) or \(-3\).

Write \(k=-\sigma-3\in\{0,\ldots,4\}\). At this parameter, the normalized moments \((2)_j/(1-\sigma)_j\) through degree seven are exactly those of the positive measure proportional to \(t(1-t)^{k+1}dt\) on \([0,1]\), by integration by parts. Since \(d=1\), the first \(P\)-moment condition would require
\[
                     \int_0^1 t(1-t)P(t)(1-t)^k\,dt=0 .
\]
But \(D\) is orthogonal to \(\mathcal P_5\) for \(t(1-t)dt\), either by integration by parts from \(D=L_7'/56\) or by integrating its displayed coefficients. The difference between \(P(t)(1-t)^k\) and \((1-r)^kP(t)\) is \(D\) times a polynomial of degree at most three (or zero); their weighted integrals are equal. Also \(P^2-P(r)P\) is \(D\) times a polynomial of degree at most four. Thus the above integral equals
\[
                  \frac{(1-r)^k}{P(r)}
                        \int_0^1 t(1-t)P(t)^2\,dt ,
\]
which is nonzero since \(r\in(0,1)\) is a simple root of \(D\). This contradicts the actual scalar moment. The late chronology is therefore impossible.

## Replay

The fast path verifies the finite coefficient identities implementing the elementary proof. The direct path additionally verifies an independent elimination of just the three \(P\)-moments by exact characteristic-zero first resultants and their degree-preserving fixed-root reductions. Neither path numerically searches for tableaux, nor supplies a new standalone Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
