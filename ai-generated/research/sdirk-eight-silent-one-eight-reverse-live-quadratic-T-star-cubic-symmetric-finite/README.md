# Full cubic-star symmetric pair: finite diagonal and literal residual tests

This is a finite restriction, not a chart-wide exclusion. Consider strict ten-stage SDIRK8 over a characteristic-zero field in the one-defect nine-distinct chart. Physical first has the sole nonzero quadratic defect and is ordinarily and reversely silent; physical eighth is the only other ordinarily silent stage and is actually reverse-live. The front is star, both actual fourth and fifth amplitudes are nonzero, and the four early actual amplitudes are cubic \(h_i=H_4(c_i/\gamma)\) for \(2\le i\le 5\). Here \(\deg T=2\), \(S=(X-\rho)\ell_4+\eta\ell_3\), and \(\eta\ne0\). The \(\ell_j\) are shifted monic Legendre polynomials. No early Gauss contact, actual \(h_6\ne0\), or positivity is assumed.

Unlike the smaller exact exclusions [zero actual sixth coefficient](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-sixth-coefficient-zero/README.md) and [centered actual pair](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-centered-pair/README.md), both elementary symmetric coordinates of the actual fourth/fifth pair are **not** fixed a priori.

## True pair, five shape rows and independent sixth row

Let \(a=\gamma(2+2t), b=\gamma(2-2t)\), \(2t^2=1\). Let \(q=c_4=\gamma s,\ q_5=c_5=\gamma y,\ x=1-\gamma,\ c=x-\gamma u\), where \(u^3-4u^2-u+2=0,\ k=1+2u-u^2\ne0,\ 2h(c)=k h(x)\) and \(b_9=b_{10}\ne0\). The paid actual fifth gives \(D(y)=D(s)\) for
\[
 D(Y)=d_2Y^2+d_1Y+d_0,\qquad
 \ell_4(\gamma Y)-L(Y)H_4(Y)=(Y^2-4Y+2)D(Y),\quad L(Y)=l_0+l_1Y .
\]
As \(y\ne s\) and \(\gcd(d_2,d_1)=1\), \(d_2\ne0\) and \(d_2(s+y)+d_1=0\). Only the sum is fixed. Write
\[
 \theta=d_2\gamma^2sy,\qquad Q_h(X)=d_2X^2+\gamma d_1 X+\theta=d_2(X-q)(X-q_5),\qquad
 \gamma^2 D(s)=\gamma^2d_0-\theta\ne0.
\]
Do not divide by \(\theta\), by an early Gauss value, or by a candidate shape pivot.

Use all five logical rows of the [four-earlier-clock shape pencil](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-sixth-coefficient-zero/README.md#five-rows-on-the-genuine-homogeneous-shape) with this new free \(\theta\). Let \(B=(X-a)(X-b),\ B_x=B(x),\ U=2(X-3\gamma)S\bmod B,\ K=8\gamma^3H_4(X/\gamma)\), and
\[
 z=\gamma T(x)/S(x),\qquad F=B_x U+B(zS(x)-U(x))=\gamma B_x T.
\]
The first three rows are the true rear ratio \(kF(c)-2B_x zS(c)=0\) and the two pseudo-remainder coefficients of \((KF-8\gamma^4B_x S)/B\) modulo \(Q_h\). The exact cofactor has a true scale \(D_*=(\gamma T)^2\ell_4+S R\), \(\deg R\le3\). Write \(R_0=-4(X-3\gamma)^2 S\ell_4\bmod B\), and determine the affine \((R-R_0)/B\) by the two coefficients of multiplication by \(K^2\) modulo \(Q_h\), padded by \(d_2^7\). Its determinant \(H_*\ne0\) in the original field because both actual middle amplitudes are nonzero and the roots are distinct. Use the adjugate to get \(R_H=H_* R\) **without division**. The two signed rear nodal conditions are \(R_H(x)+H_*z^2 S(x)\ell_4(x)=0,\ k^2 R_H(c)+4H_*z^2 S(c)\ell_4(c)=0\).

The sixth shape row is a different true constraint, from the actual signed terminal derivative. Put \(J_e=S(e)\ell_4'(e)-S'(e)\ell_4(e)\). Since \(b_9=b_{10}\) and the paid ordinary signed relation holds, \(kF(x)D_*'(c)-2F(c)D_*'(x)=0\). Differentiate the polynomial cofactor, not a nodewise ratio. Substituting the actual rear nodal values and canceling the true \(zS(x)S(c)/k\ne0\) gives the row
\[
 4H_*B_x z^2(J_c-J_x)
 +4H_*z\bigl(kF'(c)\ell_4(c)-2F'(x)\ell_4(x)\bigr)
 +B_x\bigl(k^2 R_H'(c)-4R_H'(x)\bigr)=0 .
\]
Every row is linear in the three homogeneous shape coordinates \((1,\rho,\eta)\) on \((X\ell_4,-\ell_4,\ell_3)\) at fixed \(\gamma,\theta,z\), and all genuine maximal minors vanish, including on a shape rank drop.

## Exact two-level projection and degree-240 bound

The replay computes all needed \(z\)-parents over \(\mathbb Q(u)[\gamma,\theta,z]\). Row and minor divisions multiply back exactly. The only removed factors are \(\gamma,d_2\), the verified \(d_2\)-deflation of \(H_*\), genuine \(B(x),B(c),Q_h(x),Q_h(c)\) or \(D_h=\gamma^2d_0-\theta\). The optional discriminant and \(\operatorname{Res}(B,Q_h)\) are true distinct-clock guards, not assumed units after reduction. Pair the first maximal minor (zero-based rows \(0,1,2\)) with the companions listed in the replay. For companions \((1,2,3),(1,2,4),(1,2,5),(0,1,3),(0,1,4),(0,1,5),(0,3,4)\) the retained \(z\)-projections in \((\gamma,\theta)\) have exact degree pairs
\[
 (93,8),(116,10),(142,14),(125,10),(125,10),(174,16),(167,16).
\]
A dropped degree in a specialized ratio at an actual \(\gamma,\theta\) does not invalidate necessity of the original fixed-size determinant.

For each outer projection take the nominal \(\theta\)-resultant. Each Sylvester determinant term picks \(m\) coefficients of the first degree-\(n\) parent and \(n\) of the second degree-\(m\) parent, and the sum of their \(\theta\)-indices is exactly \(nm\). The replay uses this to maximize the sum of the exact \(\gamma\) coefficient degrees. The five proved upper degrees are \(1378,1766,1450,2056,2710\), all attained in the matched reduction \(p=977,\ u=754\), a simple place of the irreducible rational gap cubic. All rational denominators reduce.

In characteristic zero the first degree-1378 determinant has the exact factor \(\gamma^{112}\). To certify this without storing the enormous polynomial, homogeneously put \(\theta=\gamma^2 V\). Extract weights 12 and 16 from degree \(8\) and \(10\) parents; the resultant scale guarantees 88 original powers of \(\gamma\). For the remaining 24, use the exact Sylvester matrix over \(\mathbb Q(u)[\![\gamma]\!]/(\gamma^{24})\). At each pivot choose a smallest remaining valuation, divide only its unit part in the truncated series ring, and reduce the tracked precision by the pivot valuation. All arithmetic there is exact over the rational gap field. The final scalar is zero at the remaining precision, giving the needed valuation lower bound. No other outer factor is removed. In particular an apparent early/tail-collision factor at a different prime is **not** removed from the characteristic-zero determinant.

The exact degree-1266 deflation has degree 1266 and nonzero constant at the chosen place. So any actual \(\gamma\) is algebraic over \(\mathbb Q(u)\), integral there, and reduces to a nonzero element. The four untouched companion reductions lower the common degrees \(1266,570,438,330,240\). In particular the exact common \(\gamma\)-gcd has degree at most **240**: a monic divisor of unit-leading integral parents has integral coefficients, so its full degree would appear in the common reduction. In every retained reduced \(\gamma\) field at least one \(\theta\)-parent retains full degree. All common \(\theta\) factors and multiplicities are checked. Thus actual \(\theta\) is algebraic and integral too. Ratio integrality is separately tested by a full-leading exact ratio minor **in each field**, not asserted where it fails.

## Actual sixth: a quadratic after the true four-clock cancellation

Let \(N_4=BQ_h/d_2\) be the monic product of the four actual early clocks. The cubic head reads give the exact polynomial division
\[
  \gamma B_x S(X)-H_4(X/\gamma)F(X)=N_4(X)J(X),\qquad\deg J\le1 .
\]
At the actual physical sixth \(V=c_6,\ v=V/\gamma\), the paid cubic-star geometry gives
\[
 E(v)h_6=M(v),\qquad E(v)H_4(v)-M(v)=9d_2 N_4(V)/\gamma^4 .
\]
Multiply by the true \(F(V)\), combine with the head equality, and cancel \(N_4(V)\ne0\) from true physical chronology **before** reduction. This gives the actual quadratic
\[
                      \gamma^4 E(v) J(V)+9d_2 F(V)=0.
\]
There is no division by \(T(V),h_6\), or a reduced clock difference. Also the actual signed ordinal bracket \(h_6 R(V)+\gamma^2T(V)\ell_4(V)=0\) holds when \(T(V)=0\): the original signed ordinary barycentric equation then gives true \(h_6=0\). Thus \(B_x M(v)R_H(V)+\gamma E(v)H_* F(V)\ell_4(V)=0\) is paid even at a shared hole. Neither equation constrains a prospective physical seventh as if it were sixth.

At a reduced rank-two kernel the projective shape is algebraic (the exact kernel is one-dimensional) and can be scaled with integral coordinates and one unit. If the reduced cofactor \(\widehat D=H_*F^2\ell_4+B_x^2 S R_H\) loses scale, it is **not** treated as a degree-eight polynomial. Independently set \(D_8=D_6(X^2+mX+n)\), where \(D_6=N_4(X-x)(X-c)\) is monic and already paid. Use the true linear equations in \(m,n,\mu'\)
\[
 B(S,D_8)=\mu'F^2,\qquad kF(x)D_8'(c)-2F(c)D_8'(x)=0 .
\]
Here \(B(U,V)=U W_V-V W_U\) in this display is the integral divided-difference Bézout form, not the separate early quadratic \(B(X)\). The first equation is the ordinary signed moment identity with a changed constant scale. A rank-three reduced coefficient subsystem makes the actual \(m,n,\mu'\) integral before testing any extra row. This is a legitimate monic residual recovery even when \(\widehat D\) is zero after reduction; when the subsystem loses rank it yields no such claim.

## Genuine grade-five regular test

The saturated dimensions give \(F_5=\operatorname{Ann}(W_2)\) of dimension six. The first axis belongs to \(F_5\). The rows \(b,bC,bC^2,bM\) span \(W_2\) by paid reverse duality. Consequently \(\ell_3(\boldsymbol c),\ell_4(\boldsymbol c),\ell_5(\boldsymbol c)\) lie in \(F_5\): their ordinary pairings use moments through order seven, and \(bM\) annihilates \(E_5\). The actual \(\boldsymbol h,C\boldsymbol h,C^2\boldsymbol h\) are also pure through this grade. The pure-four columns \(A'\boldsymbol h,\boldsymbol\tau_4,\ell_4(\boldsymbol c),C\boldsymbol h\) are carried to \(F_5\) by \(A'\). Any six of these pure columns therefore have zero determinant on physical rows \(2,\ldots,7\), with no need to prove one proposed pure basis independent.

Only on an integral, nondegenerate reduced literal orientation do we reconstruct rows 2–7. In normalized clocks \(Y=c_i/\gamma\), choose the first entry of \(\boldsymbol h\) zero by subtracting its first-axis component. The actual first-column tap in later rows is \(2h_i\). After removing that tap and the unit diagonal the true predecessor moments are \(Y-1-2h_i,\ Y^2/2-Y-2h_i,\ Y^3/3-Y^2-4h_i/3,\ \tau_{4,i}+Y^4/4-Y^3-2h_i\). The \(A'\boldsymbol h\) predecessor moment is \((A'\boldsymbol h)_i-h_i\). The actual star graph provides
\[
 m_i=(\ell_4(\gamma Y)-L(Y)h_i)/(4D(s)),\qquad
 (A'\boldsymbol h)_i=h_i+m_i,\qquad \tau_{4,i}=2Yh_i+m_i.
\]
Use a full leading subsystem for each literal row and test every remaining moment; a lost pivot is not an exclusion. The two possible first-star signs, both actual middle orientations and both actual sixth/seventh orientations in their common quadratic residue extension are retained. True amplitude quotients are only taken when their reduced denominators are units. This recipe defines a reusable grade-five test independently of whether a given local field can be reconstructed.

Run `python3 sixth_local.py` with `python-flint==0.9.0`. The [portable Init mirrors](../../lean/RKCert/ReviewedNative/SDIRK8StarCubicFullPairCleared.lean) check the actual sixth pad cancellation and signed ordinary hole case on Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The physical flag, exact projection and full finite fiber computations are source-level. The numerical strict SDIRK8 interval is still **10–11**.


## Exact finite census and remaining gates

The full reduced degree-240 common diagonal has 35 factors, each with one reduced \(\theta\) root (with multiplicity retained). The complete replay accounts for these as follows; weights count the diagonal-factor degree times its multiplicity.

| Outcome at the chosen place | Fields | Weight |
| --- | ---: | ---: |
| Empty true ratio gcd with a full-degree ratio parent | 4 | 18 |
| Inconsistent monic nodal linear recovery after a full rank-three reduced subsystem | 9 | 40 |
| Lost ratio leading degree at a reduced \(H_*=0\) fiber | 12 | 135 |
| Reduced shape rank below two at \(D_h=0\) | 5 | 18 |
| Remaining reduced \(Q_h(x)=0\) collision | 2 | 2 |
| Remaining regular monic-recovery rank drops | 3 | 27 |

For the last three fields (degrees \(1,7,19\)), the paid sixth quadratic retains full degree, but the candidate reduced cofactor does not give both missing clocks. The code also tries each actual integral \(V\) root: append the true monic row \(V m+n=-V^2\) to the recovery system, using \(D_6(V)\ne0\) in the original chronology. Both roots in each of those three fields still give rank loss. Thus the grade-five procedure is a usable **next** test, not an already successful grade-five exclusion of these three fields. There are **22** unresolved fields, including all 19 singular fields listed above. None is discarded merely because a true original guard reduces to zero. A natural next repair for the 12 lost \(H_*\) fibers is to reconstruct the same cubic cofactor from the four fixed ordinary pegs \(a,b,x,c\), then enforce genuine signed middle amplitudes as extra rows, avoiding the middle-head determinant in the ratio parents.
