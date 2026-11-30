# The fixed endpoint-corrected anchor fails the first size-seven compatibility

This is a sharp obstruction to extending the **fixed first twelve rows and fixed low response model** of `erk12-beta-endpoint-corrected-mode`, even with an arbitrary later distinct real mesh. It is not an obstruction to moving the early anchor, changing the old axes, removing the endpoint correction, or allowing a different scalar count.

Assume a real strict 20-stage ordinary order-twelve extension with the same six zero ordinary weights on the old axes, fourteen distinct effective scalar sites including 0 and the terminal one, the same true size-five response \(X^5+\eta H\), and the same actual size-six form \(X^6+H(A+BX)+D\mathcal B\), with \(\mathcal B=k/F\) off the terminal and \(\mathcal B_{20}=k(1)/F(1)-\gamma/b_{20}\), \(\gamma\ne0\), \(b_{20}\ne0\). The actual first-twelve rank-12 V6 rows and the nonzero coefficient D of some size-six input are fixed. Later size-seven and higher behavior, output weights and clocks are otherwise arbitrary. The old B6 contrast minor is the literal one in the separate quadratic rank-lock packet.

## A first-19 rank condition forced by original order twelve

On V11 the actual bushes and one live size-five contrast with added leaves give the entire scalar numerator space through degree 12, since \(F P_{\le10}+hP_{\le5}=P_{\le12}\). The six old axes are in the space by the actual old contrast argument: five B6-null axes from rank-12 V6, and the sixth from the independent \(E_1,E_2\) old reads. This gives rank 19 on all 20 rows. The normalized unary parent of an actual size-six state with nonzero D gives a distinct terminal mass on top of its rational numerator. That terminal mass lies outside the degree-12 scalar span at 14 distinct effective sites (the unique scalar annihilator has live terminal entry). So true V11 has rank 20 without assumptions on any higher shape.

Order twelve forces \(bA=p=b(1-C)\), by the unary tree, the leaf added at the root, and full V11, and hence \(p_{20}=0\). An additional original unary parent shows that \(pA-\tfrac12p(1-C)\) annihilates true V10 and is supported on the first 19 rows. If that V10 rank were 19 the difference would be the zero vector, impossible at the last live position of p. Thus its rank is at most 18. But at first 19 the same old six axes and actual pure/size-five contrast powers already give \(F P_{\le9}+hP_{\le4}=P_{\le11}\) on 13 distinct scalar sites, hence rank at least 18. Its unique null is exactly the rational cardinal row with entries \(F(c_i)/N_{13}'(c_i)\) on the scalar sites and zero on old axes.

For any true input \(g\in V7\), put \(G=Ag\). The original unary parent of each input tree, with zero, one or two additional leaves, lies in V10. Thus the unique row annihilates \(G,CG,C^2G\). Interpolate the first-19 scalar values of \(FG\) by a polynomial of degree at most 12. The three cardinal zeros remove its degree-twelve, degree-eleven and degree-ten coefficients consecutively. Therefore every true size-seven response uses a polynomial numerator \(Q\) of degree at most nine on the first 19 scalar sites, whatever higher-row fitting is attempted.

## Two necessary cubics for the first mesh clock

Take an actual size-seven shape and subtract its exact first-twelve decoder from the true V6 inputs, obtaining g that vanishes on all first twelve columns. The decoder is an exact solution because the original physical rank is 12. Then \(Ag\) vanishes through those rows and in the first subsequent row (which has no later donors). If that row has clock r, the first six fixed effective sites (0 and the five early clocks) give nodal \(Z_6\); the unknown numerator must be
\[
 Q(X)=Z_6(X)(X-r)L(X),\qquad \deg L\le2.
\]

Order twelve requires four adjoint moments on this g, for \(j=0,\ldots,3\):
\[
 (pC^j)Ag=\ell_j(g),\qquad
 \ell_j(\Phi_\tau)=1/[n(n+j+1)(n+j+2)]\quad(n=|\tau|).
\]
Indeed the two ordinary parents with j and j+1 appended leaves yield the two terms of \((bC^j-bC^{j+1})A\) and have size at most twelve. Effective pure moments and the genuine H-leakage moments of order twelve determine the unique rational numerator functional through degree thirteen, because \(F P_{\le11}+hP_{\le6}=P_{\le13}\); it is exactly the fixed seven-reference \(\mu_F\). The polynomial \((1-X)X^j Q\) has degree at most thirteen, hence the four moment columns on the unknown coefficients of L are
\[
 M_{j,k}(r)=\sum_{a\ \mathrm{interior}} q_a(1-a)Z_6(a)a^{j+k}(a-r)/F(a),
 \quad j=0,\ldots,3,\quad k=0,1,2.
\]
The reference origin has \(Z_6(0)=0\) and the reference endpoint has multiplier \(1-a=0\). Thus this matrix depends on the early anchor and r only; it is not an assumption that other tail weights or clocks agree with the starter.

For each g, the 4-by-4 augmented determinant \(\det[M(r),\ell(g)]\) is a polynomial of degree at most three that must vanish. The exact replay enumerates all 48 original size-seven inputs, makes their actual first-twelve-zero residuals, and finds two genuinely cubic equations with a Sylvester determinant in \((-2.83,-2.82)10^{-65}\). The two underlying roots are the six-leaf bush and the root of three leaves and a three-bush. Both cubics' leading coefficients and the resultant are certified away from zero by outward exact intervals. Thus they share no root, even over the complex numbers. No first new clock supports all four required reads for this fixed anchor.

~~~sh
python3 -B v7_gate.py
sha256sum -c MANIFEST.sha256
~~~

The interval checks certify nonzero coefficients/pivots, not numerical agreement of order conditions. The required degree, rank and chronology are proved from original tree profiles above. The starter's ordinary-order-eight result is separate and unaffected.

## A reusable two-Hankel form of the first mesh gate

There is also a direct scalar dual that avoids building the 48 residuals when moving the early anchor. For this form additionally require that the actual old grade-five \(E_1\) row is independent of the true grade-five leakage vector \(\eta\). This is separately checked exactly for the fixed anchor. It supplies the sixth old axis already in V7. The effective V7 numerator space is \(F P_{\le6}+k P_{\le2}=P_{\le8}\): the two pure H columns come from a size-five root-child with zero or one additional leaf, and a nonzero size-six coefficient supplies k on the prefix. Thus V7 there has rank 15, and the true first-twelve-zero subspace projects isomorphically to all \(Z_6 q/F\) with \(q\in P_{\le2}\). The first-twelve physical V6 rank is still 12.

Let \(\Omega\) be the five-atom linear functional with weights \(q_a(1-a)Z_6(a)/F(a)\) at a. For \(T_j=(1-X)\sum_{i=0}^j(i+1)X^i/((j+1)(j+2))\), the four ordinary targets are \(S_{jk}=\Omega(T_j X^k)\), for \(j=0,\ldots,3\), \(k=0,1,2\). This follows from the exact original adjoint identity \(\ell_j(g)=pT_j(C)g\) and the rational numerator degree bound thirteen. The continuation needs \(\mathrm{im}\,S\subseteq\mathrm{im}\,M(r)\). If the 3-by-3 moment block of \((1-X)\Omega\) is invertible, solve the unique monic cubic G orthogonal to degrees through two for that functional. Then \(S\) has rank three. The coefficients of
\[
 L=2G-(1-X)G'
\]
span its one-dimensional left null, because \(\sum_j [X^j]L\, T_j=(1-X)G\), by differentiation and the common upper boundary at one. Hence \(S\subseteq M(r)\) requires
\[
 m_{j+1}=r m_j\ (j=0,1,2),\qquad m_j=\Omega(X^jL).
\]
For live \(m_0\), this gives two independent scalar tests \(m_0m_2-m_1^2=m_0m_3-m_1m_2=0\) and determines the clock \(r=m_1/m_0\). Both tests are separated on the fixed anchor by `dual.py`. This excludes the anchor independently of the cubic Sylvester calculation, but not moving anchors satisfying these moment equations. Even when they vanish, the next actual causal rows are additional restrictions.
