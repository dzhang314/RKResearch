# In the real three-quadratic-clock case the transpose, not just the primitive, creates the reverse excess

**Theorem.** Let a real strictly explicit 25-stage Runge–Kutta tableau satisfy the rooted order conditions through order sixteen. Assume \(\dim F_8=9\), the first reverse seed is zero, and \(\dim L_6=7\). Suppose the nonzero entries of the quadratic seed \(\mathbf d=2A^{\mathsf T}Y\mathbf b-Y^2\mathbf b\), with \(Y=\operatorname{diag}(\mathbf1-A\mathbf1)\), have exactly three numerical clock labels. Then
\[
           A^{\mathsf T}(Y\mathbf d)
                       \notin U\coloneqq\operatorname{span}\{\mathbf d,Y\mathbf d,Y^2\mathbf d\}.
                                                                                \tag{1}
\]
There is no restriction on the three labels, including whether one is zero, or on the signs or multiplicities of the stage weights. This excludes the entire scalar-only way for \(L_3/U\) to arise in this chart; the transpose-generated alternative is not excluded.

## 1. The paid fifth primitive fixes the one remaining early slope

Suppose \(N(Y\mathbf d)\in U\) with \(N=A^{\mathsf T}\). Use the [actual fourth-entry reduction](../erk16-width25-eighth-nine-three-quadratic-labels-fourth-entry-clocks/README.md). In its normalized notation, \(X=Y/r,\ T=N/r\), the first head clock is one, and \(\boldsymbol\delta\) is the reflected ordinary weight after subtracting its three calibrated seed contributions. The head \(\mathbf H\) and \(\boldsymbol\delta\) vanish at and after the first completed seed fibre, with \(\delta_i=0\) at clock zero everywhere. The reduction gives on the original physical stages
\[
 \begin{split}
 T\mathbf H&=\kappa(X-I)\mathbf H,\\
 T\boldsymbol\delta&=X\boldsymbol\delta/2-G(X)\mathbf H,\qquad
 T(X\boldsymbol\delta)=X^2\boldsymbol\delta/3-\tfrac23G(X)\mathbf H,\\
 T(X^2\boldsymbol\delta)&=X^3\boldsymbol\delta/4+(c-\xi G(X))\mathbf H .
 \end{split}                                                                  \tag{2}
\]
The distinct actual head clocks in reversed physical order begin \(1,p,v\), all nonzero, with \(G\) affine, \(G(1)=1/2\), and \(G(p)=\kappa(3/2-p)\). The actual values of \(\delta_i/H_i\) at the first sites of \(1,p\) are \(1,\kappa/p\), respectively, and the reduction proves
\[
 \begin{gathered}
 \kappa\notin\{0,1,p\},\quad \kappa p\ne1,\quad
 D\coloneqq p(\kappa-1)^2+2\kappa(p-1)^2\ne0,\quad
 v=\frac{p(\kappa-1)(\kappa p-1)}{D},\\
 T((X-I)\mathbf H)=\lambda(p-1)(X-I)(X-pI)\mathbf H,\qquad
 \lambda(p-1)J=p(\kappa-1),\qquad
 J\coloneqq3p(\kappa-1)+2(p-\kappa)v\ne0 .
 \end{gathered}                                                               \tag{3}
\]
All distinct-clock assertions concern actual physical head sites, not roots of an abstract polynomial equation.

The paid scalar primitive of input degree four in \(Y\) belongs to \(L_4\) by the [original primitive law](../erk-native-paid-primitive-and-physical-reverse-port/RKPaidReversePrimitiveFlag.lean). Thus, in the same normalization,
\[
                        T(X^3\boldsymbol\delta)=X^4\boldsymbol\delta/5+W(X)\mathbf H
                                                                                \tag{4}
\]
for an affine \(W\). Indeed the original residual, \(5N(Y^3\mathbf w)-Y^4\mathbf w\), is in \(U+\operatorname{span}(\mathbf h,Y\mathbf h)\). Subtract its three seed references as in (2), using that the incoming \(\boldsymbol\delta\)-values are zero at all reference sites. The incoming seed difference is an affine multiple of \(\mathbf h\) by the same Vandermonde calibration. No additional reverse-rank or ordinary order hypothesis is used.

At the first sites of clocks \(1,p\) the incoming values in (4) give
\(W(1)=-1/5,\ W(p)=\kappa(p-1)-\kappa p^3/5\). At the first site of \(v\), there are only two earlier head clocks; if a variable \(x\) denotes its clock, the normalized incoming contributions from \(p,1\) are respectively
\[
 \begin{gathered}
 S(x)\coloneqq\lambda(x-1)(x-p),\qquad B(x)\coloneqq\kappa(x-1)-S(x),\\
 M(x)\coloneqq B(x)+(\kappa/p)S(x)+G(x).
 \end{gathered}                                                               \tag{5}
\]
Here \(M(x)=x\delta_i/(2H_i)\) by the first equation for \(\boldsymbol\delta\) in (2). After dividing by \(H_i\), (4) therefore requires
\[
                   B(x)+\kappa p^2 S(x)-\tfrac25x^3 M(x)-W(x)=0
                             \qquad(x=v).
\]
Divide its left side at \(x=v\) by \((v-1)(v-p)\) and use (3). Exact polynomial arithmetic gives
\[
            \frac{2\kappa(p-1)(\kappa p^2-2\kappa p+2p-1)}
                 {\,5[3D+2(p-\kappa)(\kappa p-1)]\,}.                         \tag{6}
\]
The denominator bracket is nonzero because \(J=p(\kappa-1)[3D+2(p-\kappa)(\kappa p-1)]/D\ne0\). Thus \(\kappa p^2-2\kappa p+2p-1=0\). In particular \(p\ne2\) (the equation would give \(3=0\)), and
\[
                           \kappa=\frac{1-2p}{p(p-2)} .                         \tag{7}
\]

## 2. There must be a fourth distinct head clock, but the original reads rule it out

The head represents the nonzero class in the original [cyclic decomposition](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md) and thus has at least seven nonzero numerical clock components modulo \(U\). Each such component needs at least one actual nonzero \(\mathbf H\)-entry at that clock, so there is a **first physical occurrence of a fourth distinct head clock** \(x\).

For the following formulas put \(a_0\coloneqq p^2-4p+1\), \(b_0\coloneqq5p^2-14p+5\). The identities in (3) and (7) give
\[
 \begin{gathered}
 D=-\frac{3(p-1)^2 a_0}{p(p-2)^2},\qquad
 v=-\frac{p(p+1)}{a_0},\qquad
 J=-\frac{(p-1)(p+1)b_0}{(p-2)a_0},\\
 \lambda=\frac{a_0}{(p-1)b_0},\qquad
 \eta\coloneqq\left.\frac{\delta_i}{H_i}\right|_{\text{first site of }v}
       =\frac{2M(v)}{v}
       =-\frac{a_0^3}{p^2(p-2)(p+1)b_0},\qquad
 c=\frac{1-2p}{12},\quad \xi=\frac{2-p}{3}.
 \end{gathered}                                                               \tag{8}
\]
In particular \(a_0\ne0\) by \(D\ne0\), \(p+1\ne0\) by \(v\ne0\), and \(b_0\ne0\) by \(J\ne0\). Also \(2p-1\ne0\) by \(\kappa\ne0\). The last two constants follow from the input-degree-three primitive at the first site of \(p\), namely \(\xi\{1/2-G(p)\}=[1-\kappa(p-2)^2]/4\), and \(c=\xi/2-1/4\); \(1/2-G(p)\ne0\) because the slope of \(G\) is nonzero.

At the first original sites of \(1,p,v\), all earlier head entries have one of the clocks \(1,p\). Also \(T(X^2\mathbf H)\) is a polynomial of degree at most three times \(\mathbf H\) on the original stage space: it is in \(L_6\) by the true flag, and vanishes at all the seed references. Hence \(T((X-I)(X-pI)\mathbf H)\) is a cubic times \(\mathbf H\) and its multiplier vanishes at \(1,p,v\). Indeed the input is zero on all preceding physical head sites at each of those first occurrences. Thus, at or before the first fourth clock in reversed chronology, when the only preceding head clocks are \(1,p,v\), their normalized incoming contributions at a site of current clock \(x\) are
\[
 \begin{gathered}
 P(x)\coloneqq(x-1)(x-p)(x-v),\quad V\coloneqq m P(x),\\
 S\coloneqq\lambda(x-1)(x-p)-\frac{v-1}{p-1}V,\qquad
 B\coloneqq\kappa(x-1)-S-V .
 \end{gathered}                                                               \tag{9}
\]
Here \(m\) is a fixed real scalar: the cubic coefficient divided by \((v-1)(v-p)\). These formulas for the incoming values before division have a common factor \(H_i\), including when \(H_i=0\). They use respectively the paid \(T((X-I)(X-pI)\mathbf H)\), \(T((X-I)\mathbf H)\), and \(T\mathbf H\) identities rather than a hypothetical stage table. On every preceding head site of clock \(1,p,v\) the ratios \(\delta_i/H_i\) are exactly \(1,\kappa/p,\eta\); on every preceding non-head site \(\delta_i=0\). This follows by backwards induction using (9), because \(V=0\) at any of the three repeat clocks and where \(H_i=0\), and the first equation for \(\boldsymbol\delta\) in (2) then recovers the calibrated ratio (or zero; at clock zero \(\delta_i=0\) already). This induction does not assume distinct physical rows.

Now divide by \(H_i\ne0\) at the actual fourth head site. Define
\[
 M\coloneqq B+(\kappa/p)S+\eta V+G(x)=x\delta_i/(2H_i).
\]
The two remaining primitive identities in (2) require
\[
 \begin{split}
 R_1&\coloneqq B+\kappa S+\eta v V-\tfrac23x M+\tfrac23G(x)=0,\\
 R_2&\coloneqq B+\kappa p S+\eta v^2 V-\tfrac12x^2 M-c+\xi G(x)=0.
 \end{split}                                                                  \tag{10}
\]
This does not divide by \(x\); thus the fourth clock may be zero in the computation. Both residuals are affine in \(m\). With \(r_j=R_j/P(x)\), an exact coefficient calculation using (7)–(9) gives
\[
 (\partial_m r_1)\,r_2|_{m=0}-(\partial_m r_2)\,r_1|_{m=0}
    =\frac{(p-1)^2(2p-1)(p^2-p+1)a_0}{2p^3(p-2)b_0^2}\,(x-v).               \tag{11}
\]
Here \(p^2-p+1=(p-1/2)^2+3/4>0\) over the reals. All other prefactors are nonzero by the earned guards, including \(a_0,b_0\). Because the actual \(x\) differs from \(1,p,v\), \(P(x)\ne0\) and the left side must vanish by (10); the right side forces \(x=v\), contradiction. This proves (1).

**Replay.** Run `python replay.py` with SymPy 1.14 (exact rational polynomial operations only). The replay clears denominators and checks (6), (8), and (11) by coefficient equality. It does not assume existence of any numerical tableau or solve for approximate roots. The structural result is a written theorem; the protected transport arm and the unconditional stage bound are unchanged.
