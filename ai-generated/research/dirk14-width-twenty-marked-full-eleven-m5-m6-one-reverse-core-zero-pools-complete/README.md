# Complete zero-pool exclusion for both later width-twenty M5/M6 doubles at one reverse core

**Theorem (real, scoped).** No original real ordinary lower triangular Runge–Kutta tableau of order fourteen and width twenty has original rank tuple
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11})
     \in\{(13,15,16,18,19,20),(13,15,17,18,19,20)\},
\]
one-dimensional maximal reverse invariant core, and all numerical pools of its escaping reverse head zero. This closes the zero-pool slice, not the live-pool slice or the unrestricted 20–21 stage interval.

The new part closes every remaining nine-clock \(M_5\) interposition. The moment recurrences at two actual successive new extra/clean labels force their clocks equal, contrary to the physical distinctness. Only six possible resonances require exact fixed-node arithmetic.

## 1. Original remaining case and diagonals at distinct extras

The [zero-pool ingress](../dirk14-width-twenty-marked-full-eleven-m5-m6-one-reverse-core-zero-pools/README.md) already excludes the whole \(M_6\) double and all \(M_5\) cases except an eight-clock case and the nine-clock \(C(2)\) local-cubic pole. The [eight-clock completion](../dirk14-width-twenty-marked-full-eleven-m5-one-reverse-core-zero-eight-complete/README.md) excludes the former. Work only in the nine-clock case.

Use the [uninterrupted first-five proof](../dirk14-width-twenty-marked-full-eleven-m5-one-reverse-core-nine-clean-five/README.md) and the [uninterrupted sixth exclusion](../dirk14-width-twenty-marked-full-eleven-m5-one-reverse-core-nine-uninterrupted-six-stop/README.md). In the true reflected chronological projection by \(d\), write \(X,T,\beta,q\) for the clock, triangular operator, ordinary base and grade-five head, with grades equal to rooted sizes minus one. The first retained row is the literal terminal at zero, with nonzero base and zero head. The first five proper interior clean rows are distinct \(t_1,\ldots,t_5\), literally uninterrupted; the sixth clean proper clock is the remaining root of \(D=L_7'/56\). There is at least one actual extra between fifth and sixth. All these extras are unweighted, with nonzero \(q\), and their clocks differ from \(t_1,\ldots,t_5\).

For a scalar \(p\in x\mathcal P_4\) and a genuine mark \(qR\), \(\deg R\le2\), the commutator of \(Y=\beta p+qR\) lies in \(q\mathcal P_4\). This is the paid degree-five scalar commutator plus the true two-grade advance \(M_5\to M_6\to M_7^0\) for the mark; the omitted \(d\) correction begins in \(M_4\). Choose the unique anchored \(p\) matching \(\beta p+qR=0\) on the first five proper rows. The input vanishes also on the literal zero row. Then the commutator vanishes at all five earlier distinct proper clocks, hence is identically zero. At a first nonzero input it equals minus the square of the diagonal times that input; that row must have zero diagonal.

Take \(R=1\). This proves that the first actual extra, at \(e_1\), is explicit (zero diagonal). If a second distinct extra label appears before sixth, let \(e_2\) be its first such physical row. Taking \(R=x-e_1\) makes every strictly preceding extra input zero and its own input nonzero, so its diagonal is also zero. If instead there is only one distinct extra label before sixth, let \(e_2\) be the sixth proper clean row. The [sixth peer theorem](../dirk14-width-twenty-marked-full-eleven-m5-one-reverse-core-nine-sixth-peer/README.md) proves that this sixth is explicit and that \(e_1\) is not its own clock. Thus always
\[
 e_1\ne e_2,\qquad e_1,e_2\notin\{t_1,\ldots,t_5\},
\]
and all physical interpositions before the \(e_2\)-row have label \(e_1\). Multiple raw extras at \(e_1\) need not be compressed.

## 2. The two exact moments from the actual next rows

Put \(Jp(x)=\int_0^x p(t)\,dt\), \(V_5(x)=\prod_{i=1}^5(x-t_i)\), and
\[
            u_i=\frac{\beta_i}{q_i V_5'(t_i)},\qquad
            v_i=\frac{u_i}{e_1-t_i},\qquad
            \ell(p)=\sum_{i=1}^5 u_i p(t_i).
\]
All \(u_i,v_i\) are nonzero. For any anchored \(p\in x\mathcal P_5\), there is a degree-three mark \(R\) matching \(\beta p+qR=0\) at the first five proper rows exactly when \(\ell(p)=0\). Indeed \(R(t_i)=-\beta_i p(t_i)/q_i\), whose degree-four interpolant must have top coefficient zero.

The true grade-six primitive discrepancy for such a matched input is \(q S\) with \(\deg S\le4\) after subtraction of \(\beta Jp\). At the first five proper clocks its values are \(S(t_i)=-\beta_i Jp(t_i)/q_i\), fixing \(S\) by interpolation. At the first extra \(e_1\), all incoming prior inputs vanish, its diagonal is zero, and its base is zero. Hence \(S(e_1)=0\). Cardinal interpolation at \(e_1\) and the nonzero functional \(\ell\) give, for all anchored \(p\) of degree at most six,
\[
                 \sum_{i=1}^5 v_i Jp(t_i)=\gamma\ell(p)
                         \quad\hbox{for some real }\gamma .
\tag{1}
\]

At the actual \(e_2\)-row the previously nonzero inputs, if any, are \(q_j R(e_1)\) on its preceding extras, and its diagonal is zero. Its output is a fixed scalar multiple of \(R(e_1)\). Thus
\[
                    S(e_2)=\Theta R(e_1)-h_*Jp(e_2),
\]
where \(h_*=0\) if \(e_2\) is another extra and \(h_*=\beta_2/q_2\) if this is the proper sixth clean row (here the subscript \(2\) refers to the endpoint). The same degree-four interpolation for \(S\), and the degree-three interpolation for \(R\), show, on \(\ker\ell\),
\[
     \sum_{i=1}^5\frac{u_i}{e_2-t_i}Jp(t_i)
            -\frac{h_*}{V_5(e_2)}Jp(e_2)
                 =\theta\sum_{i=1}^5 v_i p(t_i)
\tag{2}
\]
with some fixed scalar \(\theta\). This uses ordinary scalar interpolation, not any assumed quotient preservation after a second core is removed.

Use \(u_i/(e_2-t_i)=v_i+(e_2-e_1)v_i/(t_i-e_2)\). Subtract (1) from (2), extend off \(\ker\ell\) by a multiple of \(\ell\), and divide by \(e_2-e_1\ne0\). Put \(w_i=v_i/(t_i-e_2)\) at the first five labels and \(w_*=-h_*/[(e_2-e_1)V_5(e_2)]\) at \(e_2\). The two functionals on the right are linear combinations of \(\sum v_i p(t_i)\) and \(\sum v_i t_i p(t_i)\). Therefore for \(1\le k\le6\), applying both relations to \(p=x^k\) gives
\[
\begin{gathered}
 m_{k+1}(1+(k+1)\gamma)=(k+1)\alpha m_k,\qquad \alpha=\gamma e_1,\\
 M_{k+1}=(k+1)(a m_k+b m_{k+1}),\qquad
 m_k=M_{k+1}-e_2 M_k,\\
 m_k=\sum_{i=1}^5 v_i t_i^k,\qquad
 M_k=\sum_{i=1}^5 w_i t_i^k+w_*e_2^k .
\end{gathered}
\tag{3}
\]
The third equality follows directly from the definition of \(w_i\), including cancellation of the added \(e_2\) coordinate. These statements require neither positive physical weights nor a sign for either extra clock.

## 3. The nonresonant compatibility forces equal clocks

First \(\alpha\ne0\). Otherwise the first recurrence kills at least five of \(m_2,\ldots,m_7\), since at most one factor \(1+(k+1)\gamma\) can vanish. Five independent positive-clock power evaluations would then kill the nonzero vector \(v\). For completeness, the generalized Vandermonde on five distinct positive nodes and five distinct nonnegative integral exponents is invertible: a nonzero linear combination of five monomials has at most four distinct positive zeros, by induction using division by its smallest power and Rolle's theorem.

Suppose all \(1+j\gamma\) for \(2\le j\le7\) are nonzero. Then all \(m_1,\ldots,m_7\) are nonzero, since \(m_1=0\) would annihilate the first five ordinary positive-clock powers. In the consecutive compatibility
\[
                   e_2M_{k+1}+m_{k+1}=M_{k+2}
\]
for \(k=1,\ldots,5\), substitute the first two recurrences and set \(z=k+1\). Dividing by \(z m_k\) and clearing \((1+\gamma z)(1+\gamma(z+1))\) gives
\[
\begin{aligned}
0={}& e_2\bigl[a+(a\gamma+b\alpha)z\bigr](1+\gamma(z+1))
                  +\alpha(1+\gamma(z+1))\\
   &\quad-\alpha(z+1)\bigl[a+(a\gamma+b\alpha)(z+1)\bigr].
\end{aligned}
\]
This polynomial has degree at most two and vanishes at the five distinct integers \(2,\ldots,6\), so is identically zero. Its quadratic coefficient is \((\gamma e_2-\alpha)(\gamma a+\alpha b)\). If \(\gamma a+\alpha b=0\), the remaining polynomial is
\[
               (e_2a+\alpha)(1+\gamma(z+1))-\alpha a(z+1).
\]
Its value at \(-1\) gives \(e_2a+\alpha=0\); then \(\alpha a=0\), contradicting \(\alpha\ne0\). Otherwise \(\alpha=\gamma e_2\). But \(\alpha=\gamma e_1\ne0\), contradicting \(e_1\ne e_2\). This argument also covers a genuine extra at reflected zero; it never divides by \(e_2\).

## 4. The six resonances are fixed-mesh impossible

If \(\gamma=-1/j\) for \(j=2,\ldots,7\), the primary recurrence alone gives a nonzero nullvector \(v\) of the \(6\times5\) matrix
\[
 \left[(1+(k+1)\gamma)t_i^{k+1}
                    -(k+1)\alpha t_i^k\right]_{1\le k\le6,\ 1\le i\le5}.
\]
The five \(t_i\) are five of the six proper roots of \(D\). At each of two split places, the maximal minors in \(\alpha\) have gcd one in all 36 roles (six choices of omitted sixth clock, six resonances); a degree-five leading minor coefficient is a unit in every role. The degree bound is five by size. The leading unit makes any common algebraic root \(\alpha\) integral at the good place; reducing the six distinct fixed roots injectively would give a common residual root, contrary to gcd one. No original tableau parameter is directly reduced without this integrality argument.

So there is no extra before sixth, while the uninterrupted-six theorem requires an extra. This excludes the entire remaining nine-clock case and completes the claimed zero-pool join.

## Replay

The direct pins give the original zero-pool and eight-clock reductions, the paid sixth diagonal and mate guard, and the uninterrupted-six exclusion. Both exact modes run the two resonant minor calculations. The nonresonant moment argument is mathematical as written; no whole-tableau Lean-native or unrestricted stage-bound claim is made.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
