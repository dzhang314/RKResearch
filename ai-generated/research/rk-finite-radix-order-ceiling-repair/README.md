# Finite-radix coefficients: exact-order ceiling and a controlled order-two repair

Status: coefficient-domain corollaries of the existing factorial-unit existence theorem, plus a direct exact repair and small rational replay, independently peer audited. This result distinguishes the ring of all finite radix coefficients from one fixed floating-point mantissa format.

## 1. Sharp order ceiling in any integer radix

For an integer radix \(B\ge2\), the ring of coefficients with finite radix-\(B\) expansions is
\[
                     R_B\coloneqq\mathbb Z[1/B].
\tag{1}
\]
There is no restriction on mantissa length or exponent here. Let \(\ell\) be the least prime which does not divide \(B\).

**Corollary.** The possible positive exact RK orders over \(R_B\), with unrestricted stage count, are precisely
\[
                              1\le p<\ell .
\tag{2}
\]
This holds for explicit RK, lower triangular RK, and strict SDIRK.

Necessity follows from the tall-tree equation
\[
                      p!\,\mathbf b^\top\! A^{p-1}\mathbf1=1 ,
\]
so \(p!\) must be a unit. An integer \(n\ne0\) is a unit in \(R_B\) exactly when every prime factor divides \(B\): the inverse condition is equivalent to \(n a=B^k\) for some integer \(a\) and \(k\ge0\). Thus \(p!\) is a unit exactly for \(p<\ell\).

Sufficiency is already established in this repository's [factorial-unit Euler extrapolation theorem](../exact-order-over-rings/EULER-EXTRAPOLATION.md). Its explicit construction uses at most \(1+p(p-1)/2\) stages, with all entries in \(\mathbb Z[1/p!]\subseteq R_B\). The [prescribed common diagonal theorem](../exact-order-over-rings/PRESCRIBED-COMMON-DIAGONAL.md) gives exact order \(p\) with any common diagonal in that ring; taking the unit diagonal \(1\) proves the strict SDIRK assertion. At the maximal admissible order \(p=\ell-1\), the uncorrected layer construction in that proof already has exact order, since the next condition is arithmetically impossible, so its \(p(p+1)/2\) stages suffice as an existence bound. These are not new optimal stage-count claims, nor a new proof of Euler extrapolation.

For example:

| Radix \(B\) | Maximum exact order |
|---:|---:|
| 2 | 2 |
| 3 | 1 |
| 6 | 4 |
| 10 | 2 |
| 30 | 6 |
| 210 | 10 |

Thus changing from binary to ordinary decimal finite coefficients does not by itself remove the order-three obstruction.

## 2. A one-stage order-two repair

Let \((A,\mathbf b)\) be any real explicit tableau satisfying at least the order-two equations. Approximate its coefficients by arbitrary dyadic coefficients \((\widehat A,\widehat{\mathbf b})\), preserving the strict lower triangular structure. Set \(\widehat{\mathbf c}=\widehat A\mathbf1\) and define the two exact dyadic deficits
\[
       e_1\coloneqq1-\widehat{\mathbf b}^{\top}\mathbf1,\qquad
       e_2\coloneqq\tfrac12-\widehat{\mathbf b}^{\top}
                                      \widehat{\mathbf c}.
\tag{3}
\]
Append one last stage with its only nonzero entry \(a_{s+1,1}=1\) and give it output weight \(e_2\). Replace the first output weight by
\(\widehat b_1+e_1-e_2\), leaving all other entries unchanged.

The first original stage has clock zero and the new stage clock one. The change to the total output sum is \(e_1\), and the change to its first clock moment is \(e_2\). Thus both order-two equations hold exactly in the dyadic ring. By (2), the repaired binary tableau has exact order two.

As the approximations converge to the original real tableau, the deficits tend to zero. The repaired tableaux converge entrywise to the original tableau augmented by the same extra row and zero extra output weight. That augmented tableau realizes exactly the original method. All elementary weights of every fixed tree therefore converge, by their polynomial dependence on the coefficients. In particular a nominal order-three or higher method can be approached arbitrarily closely by dyadic tableaux whose first failed grade is exactly three. The arithmetic obstruction to exact higher order does not impose a nonzero residual magnitude floor independent of the coefficient precision.

One extra stage is optimal as a **uniform** assertion for binary coefficients. For a two-stage exact-order-two dyadic tableau, the equation \(2b_2a_{21}=1\) forces \(a_{21}\) to be a dyadic unit, hence a signed integer power of two. Such stage entries cannot approach the Ralston2 abscissa \(2/3\); the positive dyadic units do not accumulate at any positive finite point. Therefore not every real two-stage order-two tableau is a limit of exact-order-two dyadic tableaux with the same two stages.

The repair (3) also works in any even radix, since its ring contains \(1/2\). The repaired tableau then has at least order two (not necessarily exact order two if the radix allows higher orders). This is not a fixed-mantissa rounding algorithm: the exact deficits can require additional significant bits, and independent round-to-nearest need not carry out this correction.

## 3. Nonnegative bounded-clock version

The one-stage assertion can preserve nonnegativity when the original real tableau has nonnegative entries and output weights and \(0\le c_i\le1\).

Choose the approximate nonnegative stage coefficients by rounding downward in successively finer radix meshes. Then all approximate clocks still lie in \([0,1]\). Choose the nonorigin output weights \(i>1\) downward as well; write them and the clocks temporarily as \(\widehat b_i,\widehat c_i\). We have
\[
      \sum_{i>1}\widehat b_i\widehat c_i\le\tfrac12,\qquad
      \sum_{i>1}\widehat b_i(1-\widehat c_i)
                                  \longrightarrow\tfrac12-b_1
                                  \le\tfrac12 .
\]
If the second approximate sum exceeds \(1/2\), multiply all the nonorigin output weights by a nonnegative finite radix scalar at most one, tending to one, so the second sum is at most \(1/2\). For example choose that scalar by rounding \(1/(2\sum_{i>1}\widehat b_i(1-\widehat c_i))\) downward in the progressively finer mesh. This preserves the first inequality.

Now set the origin and added output weights to
\[
 \begin{split}
 \widehat b_1&=\tfrac12-\sum_{i>1}\widehat b_i(1-\widehat c_i),\\
 \widehat b_{s+1}&=\tfrac12-\sum_{i>1}\widehat b_i\widehat c_i.
 \end{split}
\tag{4}
\]
Both are nonnegative, their sum together with the nonorigin weights is one, and the new stage of clock one makes the first moment exactly \(1/2\). The origin weight converges to \(b_1\), the new one to zero, and all other coefficients converge as before. This includes the case \(b_1=0\); strict positivity of every weight is not claimed.

The companion script checks 24 exact binary repairs of six rational tableaux on progressively finer meshes, including signed and higher-order examples, and 16 additional nonnegative repairs with the clock guard. The zero-first-weight control exercises the scaling in (4). These are exact arithmetic illustrations, not a rerun of any numerical ODE experiment. No claim of native Lean verification is made for the repair.
