# The final off-centre diagonal factor: two square tests and a clean-node cubic

**Theorem.** Over a characteristic-zero field, an order-eight lower triangular tableau of at most ten stages with common nonzero diagonal cannot attain doubled placement 3 or 5 in the eight-edge cover when there is no nine-edge strict dependency path ending at an individually nonzero output weight. This is an alternative exact proof of the [previously known 3/5 result](../sdirk-eight-depth-eight-double-three-five-impossible/README.md), organized around the two consecutive singleton stages. It does not address placements 1, 4, 6 or 7, or a nine-edge path. No assertion that a fixed cover is the graph of true reverse heights is required.

The [rank-two carrier](../sdirk-eight-depth-eight-adjacent-singleton-rank-pencils/README.md) and [same-point cubic minors](../sdirk-eight-depth-eight-offcentre-common-cubic-phases/README.md) give three possible irreducible factors for the actual nonzero diagonal \(g\). Two vanish only when the physical two-hop slope would be zero, which [has been excluded](../sdirk-eight-depth-eight-offcentre-two-zero-slopes/README.md). It remains to exclude the degree-150 factor \(G\). We first determine every possible specialization of the two ratios. We then get a contradiction from the square of the long-side defect when that square is paid; in the one case where it is not paid, two clean short rows give a different quadrature contradiction.

## 1. Recover the actual short and long ratios at either complete place

Write \(x\) for the opening on the side whose fixed label 3 is doubled (short) and \(y\) for the other opening (long). Work in the abstract field \(K=\mathbb Q[g]/G\), identified via the actual diagonal. At each \((p,\bar g)\) in the table below, the primitive \(G\bmod p\) has full degree 150 and the specified root is simple. It lifts to a root in \(\mathbb Z_p\), giving an embedding of \(K\), regardless of the original characteristic-zero embedding. The original two \(x\)-polynomials \(P,S\) have their full respective degrees 18 and 36 at \(\bar g\); their complete residue gcd is \(X-\bar x\). In particular \(x\) is algebraic over \(K\), and integral at *every* extension of this place, since one original operand has unit leading coefficient. Every possible residue is the stated \(\bar x\), including in the algebraic closure of the residue field. With this \(x\) the three original \(y\)-polynomials \(M,J,L\) all have full degree three and their complete gcd is \(Y-\bar y\). The same argument applies to every actual \(y\). No original free tableau entry is presumed integral. These two places give independent proofs of the same original obstruction; the argument does not identify a physical real embedding with a preselected numerical conjugate.

| \(p,\bar g,\bar x,\bar y\) | \(D\) | five long clocks | five endpoint products | long square |
|:---|---:|:---|:---|---:|
|73,64,35,6|12|64,10,29,72,11|44,10,69,30,3|34|
|83,45,53,16|46|45,18,74,41,37|6,9,61,5,41|47|

Here \(D=W(N^2)\) uses the unscaled integral (no \(8!\) factor). It is a unit at each place. In short chronological word order, in which the operators in a word act successively from left to right, put \(a=W(NCN)/D\), \(b=W(NNC)/D\). By the original singleton-clock equations these are the actual short clocks at labels 4 and 5, so the five actual long singleton clocks are \(c=(g,g(1+y),g(1+2y),1-b,1-a)\). All five are integral with pairwise unit differences. This is the rank-pencil route to these places; no ordinary third-row product or global Legendre condition was entered as a premise.

## 2. The long-side physical square

Let \(N_\ell,C_\ell,z\) be the actual long-side strict matrix, clock and initial vector (ones or the original individual weights, after reversal). Transpose the short third-grade column \(N_s V_x\) to obtain \(R_4\), supported on just the first five long sites. Put \(R_j=R_4N_\ell^{4-j}\), supported through long label \(j\). For \(k=0,\ldots,j\) the values \(R_j C_\ell^k z\) are paid since \(3+(4-j)+k\le7\). The unit Vandermonde solves for \(w_j(i)=R_j(i)z_i\) individually. The diagonal products \(w_j(j)\) are the five nonzero entries in the table. Thus all five original \(z_i\) are nonzero, even in the signed direction, though the separate weights need not be valuation units. Normalize the taps on this block only by \(\widehat N_{ij}=(N_\ell)_{ij}z_j/z_i\). Then \(w_j\widehat N=w_{j-1}\): the unit pivots solve all the taps using integral data.

The genuine normalized defect at site \(i\) is \(d_i=gc_i+\sum_{k<i}\widehat N_{ik}c_k-c_i^2/2\). The \(w_4\)-pairing with \(d\) is zero; its pairing with the pointwise square of these five entries is 34 or 47. If forward 5 is doubled, the long side is ordinary: its quadratic defect squared is an ordinary grade-four zero-profile feature, so its pairing with the true short row of grade three must vanish. If forward 3 is doubled and \(B d_f\ne0\), with \(B=\operatorname{diag}(b)\) and \(d_f\) the true ordinary defect, use the [detected transported square](../sdirk-eight-depth-seven-double-one-two-detected-square/README.md). Namely \(B d_f=\alpha d'\) with \(\alpha\ne0\) and \(B(d_f^2)/\alpha^2\) is a signed grade-four zero-profile feature. On each of our five live sites it equals \((d'_i)^2/b_i=b_i d_i^2\). Its pairing with the ordinary short column therefore also gives the tested sum, a contradiction. This does not assert a signed Hadamard-product rule in general.

## 3. Ordinary short, undetected: every live third row has a clean clock

Assume instead that forward 3 is doubled and \(B d_f=0\). Every site with nonzero individual ordinary weight is clean, meaning that its ordinary quadratic defect vanishes. Normalize \(n=N_s/g,\ H=C_s/g-I\) and \(d=(I+n)(I+H)\mathbf1-(I+H)^2\mathbf1/2\), so \(d_f=g^2d\). Write \(\beta=1+2x-x^2\) and \(k=4x-\beta(2-x)\). The [initial singleton feed](../sdirk-eight-saturated-signed-reverse-heights/README.md) gives the tap \(a_2=n_{21}=2x(3x-2)/k\). The factors \(x,\beta,k\) are all units at each selected place. The first three actual shifts are \(0,x,2x\); their \(n^2\mathbf1\) values are \(0,0,a_2x\). Their defects
\[
 d_0=\tfrac12,\qquad d_1=\tfrac12\beta,\qquad
 d_2=\tfrac12+2x-2x^2+a_2x
\]
are individually nonzero at each place, so all three original output weights there vanish.

A live ordinary third row with shift \(r\) and normalized taps \(p_0,p_1,p_2\) has \(d_i=0\). The true identity \(Hd=\beta nd\) gives \((nd)_i=0\), because \(\beta\ne0\). Combining these two equations with the row sum \(\sum p_i=r\) gives
\[
 x(p_1+2p_2)=v(r),\qquad (d_1-d_0)p_1+(d_2-d_0)p_2=-r/2,\qquad
 v(r)=-(1+2r-r^2)/2 .
\]
The determinant \(x^2(a_2-x)\), respectively 56 and 23, is a unit independent of \(r\). Write \(p_1(r),p_2(r)\) for this unique solution. The [actual cubic identity](../sdirk-eight-cubic-physical-identities-native/README.md) in shifted form \(2nH^2\mathbf1=n^3\mathbf1+Hn^2\mathbf1\) now gives a single necessary clean-row cubic
\[
 B_3(r)=2x^2p_1(r)+(8x^2-a_2x)p_2(r)-r\,v(r)=0.
\]
Its leading coefficient is \(-1/2\); all its coefficients are integral at either place, so *all* its roots are integral. No divisions by the third weight, its clock or any \(r\)-dependent determinant occurred. Nothing is imposed on a third row with zero weight.

Besides the two possible short third rows, every possible live clock is among the five late clocks \(1-c_i\). Set \(P_5(T)=\prod_i(T-(1-c_i))\) and \(\mu_j=\int_0^1T^jP_5(T)\,dT\), \(0\le j\le2\). Choose \(r,s\) among the roots of \(B_3\) so that every live short third row is represented. If only one occurs we may repeat it, and if none occurs choose arbitrary roots in an algebraic extension. Roots may also coincide when both rows are live. The monic degree-seven polynomial
\[
  P_5(T)\,(T-g(1+r))(T-g(1+s))
\]
vanishes at every live original stage. Exact ordinary quadrature through degree seven therefore forces
\[
  \mu_2-g(2+r+s)\mu_1+g^2(1+r)(1+s)\mu_0=0 .
\]
It is only this polynomial equality, with integral coefficients and integral clean roots, that needs to be reduced. No original individual weight needs to reduce at either place.

| \(p\) | \(B_3\) coefficients, ascending | \((\mu_0,\mu_1,\mu_2)\) | nested resultant | multiplication determinant |
|---:|:---|:---|---:|---:|
|73|20,56,54,36|42,7,68|71|18|
|83|32,54,52,41|27,26,32|21|16|

The nested resultant eliminates both clean clocks without dividing by the slope of the bilinear equation. Equivalently, multiplication by its left side is invertible in the **whole nine-dimensional algebra** \(\mathbb F_p[r,s]/(B_3(r),B_3(s))\). Thus no pair of roots, including a repeated root, can meet the required equation. This excludes the undetected case and finishes both placements.

## Exact controls and scope

From this directory with python-flint:
~~~
python3 -B certify.py | cmp - original-exact.txt
python3 -B direct.py | cmp - direct-exact.txt
~~~
The original route uses the prior integer equations, integrates the degree-capped marked profiles, solves each supported Vandermonde and computes the two padded resultants. The independent direct route rebuilds both complete short projection polynomials by interpolation of literal padded \(6\times6\) determinants. At their actual common short root it rebuilds all three original cubics. It uses Lagrange cardinal reads, a simultaneous five-column linear solve, a separate ordinary three-tap solve at every residue clock and degree-seven quadrature at eight unrelated nodes. Its last check is the full \(9\times9\) multiplication matrix, not a search for prime-field roots. Both agree with the [place archive](places.json). These are original scalar and written physical proofs, not a new end-to-end Lean theorem.
