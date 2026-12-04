# Exact higher reverse flags and local extras in the invisible quintic

Use the [invisible five-clock residue](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-quintic-invisible-profile/README.md) of the original real order-sixteen, width-26, zero-first, rank-six, high-label seventeen-seed offseed chart. With \(D_j=\mathbf d\,\mathbb R[X]_{\le j-1}(\mathbf c)\), the full higher annihilators are exactly
\[
 E_9^\perp=D_5,\quad E_{10}^\perp=D_4,\quad E_{11}^\perp=D_3,\quad
 E_{12}^\perp=D_2,\quad E_{13}^\perp=D_1,\quad E_{14}^\perp=0 .
\]
These describe the remaining invisible case and do not exclude it.

Let \(\mathbf w\in F_5\) be an actual \(J\) lift, and put \(\mathbf f=J(\mathbf c)-\mathbf w\). The original extra row \(\mathbf h\in E_8^\perp=P\) has the live offseed profile \(h_iJ(c_i)=\kappa/H'(c_i)\) on the five distinct stations, with \(\kappa\ne0\); the exact profile proof also gives \(h_i=0\) on all silent offseed axes and \(J,H\) coprime. The seed-zero vector \(C^4\mathbf f\) belongs to \(E_9\). The top-coefficient evaluation of degree-four Lagrange interpolation on \(H\) gives
\[
                             \mathbf h^\mathsf T C^4\mathbf f=\kappa\ne0 .
\]
Every \(D_6\) row is seed-supported and annihilates this vector. Thus \(E_9^\perp\subset P=D_6+\mathbb R\mathbf h\) has no offseed component. It contains \(D_5\) by the genuine quadratic reverse budget. If it also had rank six it would be \(D_6\), but \(C E_9^\perp\subset E_8^\perp\) would then put the new independent seed monomial \(\mathbf d\odot\mathbf c^{\odot6}\) into \(P\). This is impossible: the entire seed-supported part of \(P\) is \(D_6\). Thus \(E_9^\perp=D_5\) exactly. Repeat the same argument at each next grade: \(E_{j+1}^\perp\subset E_j^\perp=D_{14-j}\), contains \(D_{13-j}\) by the true budget, and cannot contain the one remaining top monomial because of its actual clock mark. Independence of these seed monomials follows from the original at least fifteen numerical seed labels.

In the genuine nonuniform-extra alternative, \(\mathbf b\odot\mathbf v\in E_9^\perp=D_5\) since \(\mathbf v\in F_6\). Normalize \((C-\eta I)\mathbf v=\gamma\mathbf w+\mathbf k\) as in the [physical pole separation](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-one-extra-poles/README.md). In the truly divided case, \(\gamma J(\eta)\ne0\), there is no seed at \(\eta\). On seed the ordinary fits \(b_iJ(c_i)=d_i P_J(c_i)\), \(b_i v_i=d_iP_v(c_i)\) therefore compare as \((X-\eta)P_v=\gamma P_J\) (degrees at most five, separated by the seed labels). In particular \(P_J(\eta)=0\).

There is also a sharper count when the normalized extra is actually localized, \(\gamma=0\). As \(K\) is invariant, subtract its clock components outside \(\eta\) to replace \(\mathbf v\) by a true eigenvector supported on the physical \(\eta\)-block: the \(\eta\) component of \((C-\eta I)\mathbf v\) is already literally zero. The ordinary polynomial fit \(P_v\) vanishes on all other seed labels and therefore vanishes identically. Every physical site where \(v_i\ne0\) is ordinarily silent, including any offseed coordinate. On the seed block, the actual signed equations
\[
                           \sum_i d_i v_i=\sum_i d_i v_i^2=0
\]
are both paid, since \(\mathbf v\in F_6\), \(\mathbf v^{\odot2}\in F_{12}\), and \(\mathbf d\) annihilates \(E_{13}\). If the localized support has exactly two nonzero seed entries, these equations force equal nonzero values, opposite signed weights, and a literal two-coordinate indicator up to scale after subtracting silent offseed axes. In particular if \(n=15\) there cannot be only two physical seed sites at the localized clock: then their entire numerical signed pool would vanish, leaving at most fourteen nonzero signed pools and contradicting the true degree-thirteen signed moments by Vandermonde (not all pools can vanish on seventeen physical sites). Thus a localized actual eigenvector at \(n=15\) needs all three available coincident seed sites at its clock, whereas \(n=17\) is already excluded for any localized seed residual. This last sharpening is only asserted for the truly localized normalized case \(\gamma=0\), not for a polynomial-plus-localized affine carrier.
