# Real DIRK14 width 19: the first forward row, and a distinct chronological hull test

**Scoped exact refinement, not an exclusion.** Use only the unsaturated \(f_5=3\), invisible \(k=1,z_{\rm core}=2\), nonzero-pool width-19 DIRK14 placement with four off-pole heads strictly between the fifth and sixth proper reverse clean classes, both complementary classes later there. This is §5 of the [finite grade-nine locator](../dirk14-m5-unsaturated-invisible-five-clean-exclusion/README.md). We show that two early scalar primitives and a third origin-tap contact are *consequences* of the fixed Lobatto fit and the terminal hull identity, so they are not independent polynomial exclusions. We give instead the exact third-debut test on the early quartic hull and a pole-parameterized formula for that hull when the actual \(Q\) is quintic. We do not claim that the full finite locus fails this test.

## 1. Three actual early tests and why their linear elimination is dependent

Write \(D=L_7'/56\), \(G=xD\), and use the same \(\alpha=1-z\), anchored reflected \(p_X=y\prod_{r\in X}(y-r)\), \(I=Jp_X\) as in the [six-clean refund](../dirk14-m5-unsaturated-invisible-grade-eight/README.md), §§2–3. All assertions here use exact real ordinary class weights \(\beta_i\) at the fixed eight Lobatto nodes, not a sign condition on physical taps. Let \(x_i\) range over the six proper clean knots. Normalize the known degree-at-most-five \(Q\) and actual quartic reverse error \(R(x)=R_4(1-x)\) with the same ratio scale, so that the six fixed scalar contacts are
\[
              R(x_i)=\beta_i G'(x_i)\,I(1-x_i)Q(x_i),\qquad Q(x_i)\ne0 . \tag{1}
\]
Let \(\Omega\) be the monic cubic hull of the three other off-pole heads, whose first forward representatives are before \(\alpha\), and put \(W=(x-\tau)Z\) for a nonzero multiple \(Z\) of \(\Omega\) chosen to satisfy \(G+P S_{\rm term}=R Z\). Here \(Q=(x-\tau)P\); all common scales are absorbed in \(S_{\rm term},Z\). The true head hull relation is
\[
               R W-Q S_{\rm term}=(x-\tau)G,\qquad
                      \deg W=4,\quad \deg S_{\rm term}\le3 .        \tag{2}
\]
The known zero actual \(\alpha\) diagonal and exact model through grades six/seven give \(J[xW](\alpha)=J[x^2 W](\alpha)=0\), as in the finite locator. Also let \(t_0\) be the total incoming tap on the literal clean origin class at the first proper forward clean row \(\alpha\). The true grade-five clean input \(\Theta\) is zero at every earlier dirty class and agrees with \(Q(c)\) on clean. Thus its grade-six exact clean scalar row gives \(JQ(\alpha)=t_0 Q(0)\). The scalar input \(W(c)\), of degree four, is zero at the three earlier off-pole labels and the two complementary classes. The \(h\)-mask total tap is zero by the actual \(Ah=v\) row, and the literal current diagonal is zero. Hence \(JW(\alpha)=t_0 W(0)\). Eliminating the tap without division gives
\[
                       Q(0)JW(\alpha)-W(0)JQ(\alpha)=0 .          \tag{3}
\]

In fact all three contacts follow just from (1)–(2). Evaluate (2) on the six \(D\)-roots and use \(Q(x_i)\ne0\):
\[
                   S_{\rm term}(x_i)=\beta_i G'(x_i)I(1-x_i)W(x_i).
\]
As \(\deg S_{\rm term}\le3\), the two leading divided differences \(\sum_i x_i^j S_{\rm term}(x_i)/D'(x_i)\), \(j=0,1\), vanish. Since \(G'(x_i)=x_i D'(x_i)\), these are exactly \(\sum_i\beta_i x_i^j I(1-x_i)W(x_i)=0\) for \(j=1,2\) after reindexing. The two endpoints may be included by the factor \(x^j\) and \(I(0)=0\). The fixed Lobatto rule integrates the resulting products (degrees \(12,13\)); integration by parts gives the integral \(\int_0^1 J[x^jW](x)\,p_X(1-x)\,dx\), also degree at most 13. On the Lobatto grid its only possible nonzero term is \(\beta_\alpha p_X(z) J[x^jW](\alpha)\); the origin primitive is anchored and the other nodes are roots of \(p_X(1-x)\). Its fixed prefactor is nonzero. This proves both primitive contacts without the forward chronology.

Likewise the degree-five \(D\)-cardinals at \(0\), with \(D(0)=1\), give
\[
 \begin{aligned}
  S_{\rm term}(0)&=-\sum_i\beta_i I(1-x_i)W(x_i),\\
  R(0)&=-\sum_i\beta_i I(1-x_i)Q(x_i).
 \end{aligned}
\]
For \(f=W,Q\), applying the same quadrature and integration by parts with \(Jf\) gives
\[
       -\sum_i\beta_i I(1-x_i)f(x_i)
       =-\beta_\alpha p_X(z)Jf(\alpha)+\beta_0 I(1)f(0).
\]
Here the missing origin term is retained explicitly, and the missing terminal term is zero. Both integrands have degree at most twelve. Evaluating (2) at \(0\) gives \(R(0)W(0)=Q(0)S_{\rm term}(0)\), so the shared \(\beta_0 I(1)Q(0)W(0)\) term cancels and gives (3). This answers why the apparent next physical scalar constraints gave zero augmented minors even with the origin row. It is not the invalid grade-eight \(D_1=D_0\) equality.

## 2. A closed polynomial formula for the early quartic in the quintic chart

The real moment kernel for \(\deg W\le4\) and \(J[xW](\alpha)=J[x^2W](\alpha)=0\) is three-dimensional. For \(j=2,3,4\), use the basis
\[
 T_j(x)=x^j-\frac{12j}{(j+2)(j+3)}\alpha^{j-1}x+
                       \frac{6(j-1)}{(j+2)(j+3)}\alpha^j .
\]
Both moment identities follow by integration of monomials, and the fixed \(2\times2\) moment matrix on \(1,x\) has nonzero determinant. Define the two linear forms on this basis by the origin contact \(L_Q(W)=Q(0)JW(\alpha)-W(0)JQ(\alpha)\) and evaluation \(V_\tau(W)=W(\tau)\).

If \(\deg Q=5\) and the actual real \(Q,R\) are coprime, these two forms are independent. To see this, for a vector \(W\) in their common kernel define the unique degree-at-most-five \(S\) interpolating \(\beta_i G'(x_i)I(1-x_i)W(x_i)\) at the six nodes. Reversing the two leading divided-difference calculations in §1 gives \(\deg S\le3\). The fixed origin calculation and \(L_Q(W)=0\) give \(R(0)W(0)=Q(0)S(0)\). Thus \(R W-QS\) is divisible by \(G\), with quotient degree at most one. At \(\tau\), both \(W,Q\) vanish and \(G(\tau)\ne0\), so that quotient is a multiple of \(x-\tau\). Sending \(W\) to this scalar is an injection: zero implies \(RW=QS\), hence \(Q\mid W\) since \(Q,R\) are coprime, and \(\deg W<5\). The common kernel therefore has dimension exactly one. Its coefficient vector in the \(T_j\) basis is, projectively, the **nonzero** cross product
\[
        (L_Q(T_2),L_Q(T_3),L_Q(T_4))
                 \ \times\ (T_2(\tau),T_3(\tau),T_4(\tau)).       \tag{4}
\]
Thus no moving inverse is needed just to construct the quartic up to common scale. This proof does not discard lower-degree \(Q\) as impossible; in that case use the real hull formula of the previous packet instead. A reduction modulo a prime of (4) may lose rank or degree. Such a reduction must not be used to exclude actual real coefficients without additional guards.

## 3. An independent chronological condition on the four early labels

On this placement the [no early forward origin collision](../dirk14-m5-four-head-origin-collision/README.md) excludes zero at any of the three earlier off-pole clocks; \(\tau\ne0\) by \(G(\tau)\ne0\). Before the first proper clean row \(\alpha\), the true chronological \(h\)-line quotient therefore has exactly four distinct nonzero scalar-base labels: the three \(\Omega\) roots and \(\tau\). The nonzero mask components are removed in the quotient as in the [actual unsaturated third-debut law](../dirk14-m5-unsaturated-zero-pool-exclusion/README.md), §3; both real complementary amplitudes at \(\tau\) and any repeats are retained. That law depends on \(F_5=\mathbb Rh\oplus v\mathcal P_1\) and the precise primitives/commutators through grade five, not on the zero-pool assumption that was used later in that source to put the labels on a fixed grid.

Let \(a,b,c\) be the labels of the first three distinct proper debuts and \(t\) the fourth label, all distinct. The law is
\[
                       c(a^2+b^2-4ab)+ab(a+b)=0 .
\]
Write \(W(x)=w_4x^4+\cdots+w_0\), \(w_4\ne0\), and compute
\[
  U=-w_3-w_4(c+t),\qquad V=w_2-(c+t)U-w_4ct,\qquad
                  H_W(c,t)=c(U^2-6w_4 V)+U V .
\]
For four actual roots these are \(U=w_4(a+b),V=w_4ab\), so \(H_W(c,t)=0\) is the same law times \(w_4^2\). Use the polynomial deleted-root quotient
\[
       W_t(X)=\sum_{i=1}^4 w_i\sum_{j=0}^{i-1} X^{i-1-j}t^j ;
\]
for \(W(t)=0\), this is exactly \(W(X)/(X-t)\). Thus every actual chronological quartet must satisfy the denominator-free test
\[
   \operatorname{Res}_t\!\left(W(t),\,\operatorname{Res}_c(W_t(c),H_W(c,t))\right)=0.
                                                                    \tag{5}
\]
For monic \(W\) this is the product of the twelve oriented third/fourth choices. One can implement it as the norm of \(H_W\) first in the degree-three algebra for \(c\) over the degree-four \(t\) algebra, then in \(t\). Formula (5) is necessary for any chronological order, so forbidding signs or sorting clock *values* is unnecessary.

This condition is not a tautology from the pair of early scalar moments even among four distinct positive real labels. At \(\alpha=1\) take
\[
       W=(x-\tfrac13)(x-\tfrac23)(x^2-\tfrac{78}{77}x+\tfrac6{77}) .
\]
Its last two roots are \((39\pm\sqrt{1059})/77\), real, distinct, positive, and different from the first two. Direct integration verifies both moments, but the twelve-factor product is the nonzero exact rational
\[
                         -\frac{499129281184274744587681792}
                                {698474856919871534764854452487773607}.
\]
The replay independently computes it by arithmetic in the quadratic algebra, not a numerical root test. This example does **not** establish independence after imposing all the spectral equations, or assert an admissible RK prefix. The next certified test would specialize (5) in the actual finite \((A,S,\tau)\) locus with the true rank, leading and residue guards; none of the eliminated scalar linear minors gives that test.

## Replay

~~~sh
python3 -B replay.py
lean -j1 ChronologicalHull.lean
sha256sum -c SHA256SUMS
~~~

Lean checks the scalar origin cancellation and the quartic root-pair reduction. The fixed Jacobi, sign/logical chronology, and spectral specialization are mathematical, not a native full tableau exclusion.
