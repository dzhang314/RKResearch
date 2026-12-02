# Real DIRK14 width 19: neither two nor three heads in the last invisible interval

Use precisely the real literal-terminal-one C(2), full-\(E_{11}\) escaping invisible \(M_5\) affine-pole chart of the [physical pole proof](../dirk14-m5-one-reverse-two-forward-invisible-pole/README.md), with \(k=1,z=2,\ f_5=4,\ F_4\ne U_f,\ d\in U_r\), and nonzero pooled \(q\). By the [first-five exclusion](../dirk14-m5-invisible-very-late-first-five/README.md), the remaining chronology has both complementary exceptional classes strictly after the sixth weighted nonzero clean class in reverse-last order, and no off-pole head before the fifth such class. Here the number \(t\) of off-pole head classes strictly between the fifth and sixth can only be \(0,1,4\). This is neither a proof excluding those three cases nor a new unrestricted bound.

## 1. Exact mixed read through all intervening heads

Use the true reverse class matrix \(N'=\pi N E\), the actual covector sums \(\beta=\pi b,\ W=\pi q\), and \(y=1-c\), as in the [signed quotient proof](../dirk14-m5-invisible-class-reflected-contacts/README.md). In this order \(\beta\) is nonzero exactly on the eight clean classes, including the terminal at \(y=0\) and the original origin at \(y=1\), which is last. The six proper weighted clean clocks are the six distinct roots of \(D=L_7'/56\). The two exceptional classes and the seven off-pole head classes have zero \(\beta\) but \(W\ne0\); the \(h\)-mask and literal terminal have \(W=0\). One literal class can have a signed physical duplicate. All assertions below refer to the reverse-last class chronology and preserve the original signed reads.

Let \(X\) be the first five weighted nonzero clean clocks, \(F(y)=\prod_{r\in X}(y-r)\), \(I=J[yF]\), and \(Jf(y)=\int_0^y f\). On a clean class \(r\in X\) set \(\rho_r=\beta_r/W(r)\ne0\). The true projected error of \(yF\) at grade seven is \(-W R\), \(\deg R\le4\). The weighted input \(\beta\, yF\) is zero throughout the class prefix ending with the last class strictly before the sixth weighted nonzero clean. It follows that
\[
 R(r)=\rho_r I(r)\quad(r\in X),\qquad R(\xi)=0
 \quad\text{for each of the \(t\) intervening off-pole head clocks \(\xi\)}.
\]
Here \(I(r)\ne0\) for all five fixed knots (checked in the replay), so \(R\ne0\) and no intervening head shares any knot of \(X\). The \(t\) head clocks are distinct by the actual chart, so \(t\le4\). Set \(M(y)=\prod_\xi(y-\xi)\) and write \(R=M Q\), \(\deg Q\le4-t\). Define
\[
                  \ell_r=Q(r)/I(r)=\rho_r/M(r)\ne0.
\]

For any \(k\) used below, take \(f=y^k M\), and let \(p\) be the polynomial of degree at most five through \(p(0)=0,\ p(r)=r^k/\ell_r\) at all knots \(X\). The two actual input columns \(W f\) and \(\beta p\) agree through this whole prefix. At the \(t\) head classes this uses \(M=0\), at every weighted clean it uses the actual ratio \(\rho_r\), at the terminal it uses \(p(0)=0\), and a possible mask class contributes zero to both. Neither exceptional class is within the prefix. Thus the actual difference
\[
               Z=N'(W f)-\big(N'(\beta p)-\beta Jp\big)
\]
equals \(\beta Jp\) through that prefix. Its second term is in \(W\mathcal P_3\) at actual reflected grade six. If \(\deg f\le2\), its first term is in \(W\mathcal P_3\) by \(M_5\to M_6\); if \(\deg f\le3\), it is in \(W\mathcal P_4\) by \(M_6\to M_7^0\). These statements survive the signed insertion correction: the difference between \(\pi\)-lifting a class covector and its actual witness in the reverse flag lies in \(U_r=\mathbb R d\), whose advance lies in \(M_4\), not beyond either claimed cap. The class terminal cut holds by the original terminal column, not by a weight sign.

At the \(t\) head classes \(Z=0\) and \(W\ne0\). The polynomial of \(Z/W\) is thus divisible by \(M\). At the five weighted clean classes the values of the quotient are exactly \(\ell_r Jp(r)\), with polynomial degree at most \(3-t\) if \(\deg f\le2\), or \(4-t\) if \(\deg f\le3\). Therefore, if \(t=2\), the paid pairs \((k,m)\) below are \((0,0),(0,1),(0,2),(1,0),(1,1)\); if \(t=3\), the pairs \((0,0),(0,1)\) already suffice. For each such pair the necessary identity is
\[
                         \sum_{r\in X}\frac{r^m\ell_r Jp(r)}{F'(r)}=0.
\]
This is the order-four leading divided difference for the five nodes; the extra \(y^m\) still leaves degree at most three.

With \(C_j\) the anchored cardinal at \(j\) on \(\{0\}\cup X\), and \(\Pi=\prod_{r\in X}\ell_r\), the identity becomes the following homogeneous quintic in the coefficients of \(Q\):
\[
 \mathcal G_{k,m}
 =\sum_{i,j\in X}\frac{i^m JC_j(i)j^k}{F'(i)}
          \ell_i\prod_{\substack{r\in X\\r\ne j}}\ell_r=0.             \tag{1}
\]
Here \(p=\sum_j C_j j^k/\ell_j\); the denominator clearing uses precisely the actual nonzero product \(\Pi\). These formulas introduce no head clock, pole, physical weight or unknown tableau coefficient apart from the projective coefficients of \(Q\).

## 2. Two-head exact dimension certificate

For \(t=2\), \(Q\) has degree at most two, so its projective coordinates have dimension two. Its five linear forms \(\ell_r\) have no triple intersection: the three-row determinant is a nonzero scaled Vandermonde. Their ten pair intersections are distinct, and all five quintics (1) vanish at each since every term retains at least one of the two zero factors.

Evaluation at these ten points has rank ten in homogeneous degree seven. In fact at the pair \((i,j)\) the product of the three other lines is nonzero there and vanishes at all other pair intersections. Raise to degree seven by multiplying by a power of any coordinate nonzero at that point. The simultaneous vanishing space therefore has dimension \(36-10=26\) in characteristic zero. All 30 degree-seven monomial multiples of the five quintics lie in this space. The fixed replay reports rank 26 for their coefficient rows at both split primes for each of the six possible five-node sets (their order does not enter (1)). A nonzero rank minor gives characteristic-zero rank at least 26; the independent exact evaluation bounds it above by 26. The row span thus contains \(\Pi\ell_{r_1}^2\), which vanishes at all ten points but is nonzero at any actual method fit. This is a contradiction, without inferring characteristic-zero saturation from a modular ideal membership test.

## 3. Three-head binary resultant

For \(t=3\), \(Q\) has degree at most one. The two quintics (1) for \((0,0),(0,1)\) are homogeneous in two unknowns. The replay checks that each has nonzero coefficient on the fifth power of the linear coefficient of \(Q\), and that the two affine quintics (constant coefficient of \(Q\) set to one) have nonzero degree-five Sylvester resultant. These conditions exclude the chart at infinity and every finite parameter, respectively. Because the two formal degrees are fixed and the checked scalar determinant is nonzero, this is an exact characteristic-zero projective exclusion.

## Replay

Run `python3 -B replay.py`, `lean -j1 HeadBetween.lean`, and `sha256sum -c SHA256SUMS`. The replay only reduces the fixed Lobatto algebraic data at primes \(202751,202987\), at both of which \(D\) has six distinct nonendpoint roots. Each true five-node set reduces to one of the six checked sets via a prime of the finite splitting field. All denominators (fixed knot differences and nonzero \(I(r)\)) are units in these reductions; no unknown method clock or parameter is reduced. The product of the three-line guards, selected rank minor pivot products, two binary leading coefficients and the binary resultant is respectively
\[
 (153973,136784,195848,168363,197796),\qquad
 (198795,2897,126927,8024,134992)
\]
at the two listed primes. The portable module-style Lean sources verify the indicated scalar factorizations and cancellations, not the whole physical quotient argument or the finite census.
