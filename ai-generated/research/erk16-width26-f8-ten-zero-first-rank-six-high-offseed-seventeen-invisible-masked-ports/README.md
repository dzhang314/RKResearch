# Stopped primitive constraints with the actual invisible error profiles

Use the [invisible five-clock high offseed residue](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-quintic-invisible-profile/README.md) at real order sixteen and original width 26. Let \(L\) be the five original individually living offseed stages, in physical order. Their five clocks are distinct, the terminal clock is one, and the monic quintic \(J\) is relatively prime to the clock hull \(H=\prod_{i\in L}(X-c_i)\). Put
\[
                     M_i\coloneqq\int_0^1 J(X)\frac{H(X)}{X-c_i}\,dX .
\tag{1}
\]
Then \(M_i=b_iJ(c_i)H'(c_i)\ne0\), by the actual effective quadrature through degree ten against \(J\). If \(\mathbf h\in E_8^\perp\) is its actual offseed generator, the established barycentric profile is \(h_i/b_i=\kappa/M_i\), with one nonzero scalar \(\kappa\). No clock is assumed to be ordered numerically among the others.

## 1. Pay the genuine degree-seven and degree-eight primitive errors

For a real polynomial \(R\), define left and right discrepancies on the actual living offseed submatrix by
\[
\begin{split}
 {\cal L}_R(i)&\coloneqq
       \sum_{\substack{k\in L\\ k<i}}a_{ik}J(c_k)R(c_k)
           -\int_0^{c_i}JR,\\
 {\cal R}_R(i)&\coloneqq
       b_i^{-1}\sum_{\substack{k\in L\\ k>i}}a_{ki}b_kJ(c_k)R(c_k)
           -\int_{c_i}^1 JR .
\end{split}\tag{2}
\]
For \(r=\deg R\le3\), take the genuine \(F_5\) seed lift \(\mathbf w\) of \(J\). The vector \(R(C)(J(\mathbf c)-\mathbf w)\) is seed-zero, with the effective values \(J(c_i)R(c_i)\) at the living offseed sites. Subtracting the genuine silent axes in \(K\) does not change its \(A\)-read at \(L\), since \(AK\subset F_6\) and these sites are quiet there. The difference between the forward scalar advance and its primitive is in \(F_{6+r}\), and \(A R(C)\mathbf w\in F_{6+r}\) independently. Thus \(\mathbf b\odot{\cal L}_R\) on \(L\) is the offsite restriction of a genuine \(\mathbf b\odot F_{6+r}\) row.

For the right discrepancy, the genuine scalar reverse discrepancy for degree \(5+r\) is in the terminal-zero part \(T_{9-r}\) of \(E_{9-r}^\perp\), by \(5+r+(9-r)+2=16\) and actual strictness at the unit terminal. The pointwise ordinary seed fit for \(\mathbf w\) gives \(\mathbf b\odot R(C)\mathbf w=\mathbf d\odot (R P_J)(\mathbf c)\) with \(\deg P_J\le3\). For \(r\le1\) its reverse advance is in \(ND_5\subset D_6\); for \(r=2,3\) it is in the true \(ND_6\subset T_7\) or \(ND_7\subset T_6\), respectively. Subtracting that advance proves that \(\mathbf b\odot{\cal R}_R\) on \(L\) is a true \(T_{9-r}\) projection. For \(r=0,1\) the weighted left discrepancies vanish by the invisible \(F_7\) proof, and the right discrepancies vanish because the scalar reverse rows of input degree at most six are in \(D_6=L_6\) at that horizon. These scalar statements are linear in the polynomial input; no claim is made at degree four.

If the literal origin is in \(L\), the announced offsite profiles give
\[
\begin{array}{c|c|c}
\deg R& (M_i{\cal L}_R(i))_{i\in L}& (M_i{\cal R}_R(i))_{i\in L}\\ \hline
0,1&0&0\\
2&\text{constant times }c_i&\text{constant times }(1-c_i)\\
3&c_i\text{ times an affine function of }c_i&
  (1-c_i)\text{ times an affine function of }c_i .
\end{array}\tag{3}
\]
In particular the grade-nine forward row has no original origin component, because every actual pure vector vanishes at that origin. Its offsite projection in \(E_6^\perp\) is therefore in \(\operatorname{span}(C\mathbf h,C^2\mathbf h)\). This explains the left extra factor without assuming a quiet grade-eight or grade-nine row. In the seed-origin case the first two right entries still hold, and the degree-two forward entry in (3) is merely affine, without the factor \(c_i\).

## 2. Quadratic and cubic masks in the literal live-origin branch

Write the physical clock order as \(0,a,c,b,1\). The entries \(a,c,b\) are nonzero and nonunit. In addition to the ordinary stopped moments
\[
                        \int_0^a XJ=0,\qquad
                        \int_b^1(1-X)J=0,
\tag{4}
\]
the following two common values are forced:
\[
\begin{split}
  \frac{M_a}{a}\int_0^a X^2J
       &=\frac{M_c}{c}\int_0^c X(X-a)J,\\
  \frac{M_b}{1-b}\int_b^1 X(1-X)J
       &=\frac{M_c}{1-c}\int_c^1 (1-X)(X-b)J .
\end{split}\tag{5}
\]
For the first equality take the two displayed monic quadratics at their respective physical stages. They mask all earlier living inputs, and the error coefficients in (3) are equal because the quadratics differ by a lower degree polynomial. For the second equality both masks have leading coefficient \(-1\) and kill all actual later living inputs at their referenced stages. The reciprocal denominators are nonzero by the physical distinctness.

For the common left cubic \(R_{\rm l}=X(X-a)(X-c)\), the three numbers
\[
                         \frac{M_i}{i}\int_0^i J R_{\rm l},
                         \qquad i=a,c,b,
\tag{6}
\]
are evaluations of one affine function at the three displayed clocks. Every earlier living input is masked at the three respective rows. Likewise with \(R_{\rm r}=(1-X)(X-b)(X-c)\), the numbers
\[
                         \frac{M_i}{1-i}\int_i^1 J R_{\rm r},
                         \qquad i=a,c,b,
\tag{7}
\]
are evaluations of an affine function at those clocks, because all later living inputs are masked. These conditions can equivalently be written as vanishing divided differences after clearing only the nonzero factors \(a c b(1-a)(1-c)(1-b)\).

In the literal seed-origin branch write the first three living offseed clocks as \(a,c,e\). There is no earlier living source at numerical zero, since \(J(0)=0\) and \(J,H\) are relatively prime. The common degree-two mask \(R=(X-a)(X-c)\) kills all earlier live sources at these three rows; the values \(M_i\int_0^i JR\) for \(i=a,c,e\) must therefore be affine in \(i\). This is a valid additional equation even in the late repeated-zero seed case, without dividing by that numerical seed clock.

The conditions are obtained from actual physical chronology, not from a polynomial model of the order conditions. They are necessary conditions and do not yet exclude either remaining invisible case.