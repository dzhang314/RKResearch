# A short exact commutative-ring stage obstruction

This strengthens and shortens the exact corollary of the absolute-output-path theorem (a0758db9, Section 7). No ordered field or residue-field reduction is needed.

**Theorem.** Let \(p\ge5\), and let \((A,\mathbf b)\) be an explicit tableau over a nonzero commutative unital ring. If
\[
 t!\,\mathbf b^T\boldsymbol\Phi_t(A)=1
\]
for all rooted trees with weight vector \(A^r C^j A^k\mathbf1\), where \(C=\operatorname{diag}(A\mathbf1)\), \(0\le j\le3\) and \(p-3\le r+j+k+1\le p\), then the tableau has at least \(p+1\) stages.

This is only a linear-sized subset of the order conditions: at most \(16p\) vectors before accounting for repetitions. The stage bound itself is not new; the small sufficient set and the proof architecture are the point.

**Proof.** The order-\(p\) chain excludes fewer than \(p\) stages. Suppose there are exactly \(p\). Set \(\mathbf c=A\mathbf1\). Strict lower triangularity gives
\[
 p!\,\mathbf b^T\!A^{p-1}\mathbf1
 =p!\,b_p a_{p,p-1}\cdots a_{3,2}a_{2,1}=1.
 \tag{1}
\]
Every factor of a product which is a unit in a commutative ring is a unit. Thus \(p!\), each integer \(1,\ldots,p\), and \(c_2=a_{2,1}\) are units.

We show that \(c_4,\ldots,c_p\) all equal 1. This will force a tall-chain moment supported only on the final two stages to be zero, contrary to its order condition.

For a window \(i,\ldots,m\) with \(m=i+2\) or \(m=i+3\), set
\[
 \boldsymbol\beta^T\coloneqq p!\,\mathbf b^T\!A^{p-m},
 \qquad
 \mathbf e\coloneqq A^{i-1}\mathbf1 .
 \tag{2}
\]
The row vanishes after \(m\), and the vector before \(i\). Let \(a=c_i,\ d=c_m\), and for a length-three gap also \(b=c_{i+1}\). Let \(F(t)=t-a\) for \(m=i+2\), and \(F(t)=(t-a)(t-b)\) for \(m=i+3\). Consider
\[
 \begin{aligned}
 P&=\boldsymbol\beta^T\!A^{m-i}\mathbf e,&
 Q&=\boldsymbol\beta^T(C-dI)F(C)\mathbf e,\\
 J&=\boldsymbol\beta^T\!A F(C)\mathbf e,&
 L&=\boldsymbol\beta^T(C-dI)A^{m-i-1}\mathbf e.
 \end{aligned}
\]
These four scalars satisfy \(PQ=JL\): \(P\) consists of the unique adjacent path from \(i\) to \(m\); \(J\) of the last edge from \(m-1\) to \(m\); \(L\) of the path from \(i\) to \(m-1\); and \(Q\) of the single stage \(m-1\). The input/output masking factors and path factors on the two sides are identical. This is an unconditional identity, including vanishing factors.

The assumed tree conditions give \(P=1\) and determine \(Q,J,L\) by expansion. Indeed for \(n=r+j+k+1\),
\[
 p!\,\mathbf b^T\!A^r C^j A^k\mathbf1
  =\frac{p!}{n!}\prod_{q=1}^{j}(k+q);
 \tag{3}
\]
the right side is an integer, because the tree factorial is \(n!k!/(j+k)!\), so no division in the coefficient ring is required. The largest polynomial degree in the window is three, and every expanded term has order between \(p-3\) and \(p\).

The resulting exact target differences \(JL-Q\) are
\[
 \begin{cases}
 p\,a(d-1), &m=i+2,\\
 -p(d-1)[2(p-1)ab-i(a+b)], &m=i+3.
 \end{cases}
 \tag{4}
\]
These follow directly from (3) (and agree with the normalized scalar identities in the preceding theorem, setting all \(\sigma=1\) and \(\gamma(x)=x\)). Because \(PQ=JL\) and \(P=1\), both differences vanish. The first gives \(c_i(c_{i+2}-1)=0\) by cancellation of the unit \(p\). In a length-three gap the middle clock already satisfies \(b(d-1)=0\); substituting this into the second difference leaves \(pi a(d-1)=0\). Cancel \(p,i\) to obtain \(c_i(c_{i+3}-1)=0\).

Taking \(i=2\), the unit \(c_2\) forces \(c_4=c_5=1\). The distance-two identity then inductively gives \(c_j=1\) for all \(j\ge4\).

Now \(A^{p-2}\mathbf1\) has zero components before stage \(p-1\). As \(p\ge5\), both remaining stages have abscissa 1. Therefore
\[
 p!\,\mathbf b^T(C-I)A^{p-2}\mathbf1=0.
 \tag{5}
\]
But (3), applied at orders \(p\) and \(p-1\), assigns (5) the value \((p-1)-p=-1\). Since the ring is nonzero, this is a contradiction. \(\square\)

The proof needs neither the second spine family, the endpoint classification, nor the quantitative rational correction identities. It reduces to the tall-chain support lemma and a rank-one window minor. The earlier exact replay verifies the factorial formula and both identities (4). This addendum is a written ring-general proof, not yet a native Lean certificate.
