# A two-defect moment rank obstruction for the virtual-six two-copy head

A real width-19 precursor with this exact **honest-through-five ordinary ingress** cannot attain true first-Beta eleven. The conclusion allows any number of zero ordinary weights, either chronology for the two family copies, and genuine late transmission. It is separate from, and does not use, the signed \(H,K\) four-pole or adjacent-tail rigidity results. It does not constrain a different old bank or an ordinary stage with a released actual incoming size-five shape.

The assumptions are the original eight old rows of the [two-family stage-rank entrance](../erk12-beta-virtual-six-two-family-entrance/README.md), up to a nonzero common scale \(e\ne1\); the origin, seven rough old rows, two actual family copies at \(e\), and nine ordinary rows at distinct real clocks different from \(0,e,1\). The family copies have their original affine difference on actual incoming size-six shapes (an actual height-preserving null tap is allowed, as in the [literal transmitting copy](../erk12-beta-virtual-six-late-transmission/README.md)). The nine ordinary rows and both family copies are honest through incoming size five. The actual first two ordinary primitive defects and the family slope are independent as rows on the actual incoming size-six shapes. These ranks hold on the exact displayed entrance. No positivity or nonzero assumption is made on individual ordinary or family weights.

## Extract the actual defect carriers

Use \(F_\bullet=\mathbf 1,\ F_{[u_j]}=\prod_j |u_j|AF_{u_j}\) and \(\ell_1 f=\int_0^1(1-X)f(X)\,dX\). Let \(p\) be a putative first-Beta eleven output, and set \(S=pA-pT_1(C)\), with \(T_1(X)=(1-X)/2\). True rooted first-Beta implies that \(S\) kills the actual \(\mathcal{V}_{10}\) by the ordinary Fubini comparison. In particular both \(p\) and \(S\) kill the appropriate normalized deviations from nominal powers.

The defects \(F_t-C^{|t|-1}\) through size six are supported only on the seven old rough axes. The actual old residual matrix has rank six; stacking its one-clock multiples has rank seven, independently checked from the raw literal. The new stages do not change this matrix, since their honest through-five reads make their profiles through six genuinely nominal. Attaching a leaf makes the clock-multiplied deviations true tests through seven, with zero exact discrepancy. Thus **both \(p\) and \(S\) vanish on each rough old coordinate individually**, with no sign assumption. The proof does not count any rough coordinates as scalar carrier sites.

Aggregate \(S\) on the eleven remaining scalar clocks (origin, \(e\), nine ordinary), with nodal \(N_{\mathrm{raw}}=X(X-e)N_9\). Its pure clock tests through degree nine force a constant barycentric numerator \(\kappa\). If \(\kappa=0\), it is supported just on the difference of the two physical family rows. Their actual profiles already differ in size seven, so this difference cannot annihilate \(\mathcal{V}_{10}\) unless its coefficient is zero. Hence \(S=0\), impossible: the last live shifted column has \((pA)_i=0,\ p_iT_1(c_i)\ne0\). Thus \(\kappa\ne0\), and in particular \(S\) is nonzero at **every ordinary raw clock**, even when the corresponding \(p\) weight is dead.

For a through-six formal input combination \(v=\sum v_t F_t\), with nominal polynomial \(f_v=\sum v_t X^{|t|-1}\), take its genuine primitive defect \(h_v=Av-If_v(C)\). The signed family slope may be tested on this actual input. The three independent primitive readouts from the two first ordinary slots and the family slope let us choose two \(h_v\)'s whose family defect is zero and whose values on those two ordinary slots are independent (take a right inverse of the checked three-row matrix). The virtual \(B\) phase is honest through six, so zero family slope means zero on both actual family positions. Each \(h_v\) is zero at the origin. Its old rough values do not enter the output or carrier sums just established.

For each such actual defect \(h\), extra leaves give genuinely rooted tests
\[
                p(h C^j)=0\quad(0\le j\le4),\qquad
                S(h C^j)=0\quad(0\le j\le3).
\]
The first equality compares the true primitive read at a root with the expected polynomial primitive; both weights have the same first-Beta target. The second uses that every term is in actual \(\mathcal{V}_{10}\). These bounds reach size eleven and ten, respectively, with no assumed high scalar quadrature.

## Two genuine modes contradict positivity

Apply the \(S\) tests directly on the nine ordinary nodes, **including any dead \(p\) nodes**. Barycentric interpolation gives
\[
       S_i h_i=\frac{Q(c_i)}{N_9'(c_i)},\quad \deg Q\le4 .
\]
As \(S_i=\kappa/[c_i(c_i-e)N_9'(c_i)]\), this is exactly
\[
                     h_i=\frac{c_i(c_i-e)}{\kappa}Q(c_i) .
\]
Thus two independent ordinary defects give two independent polynomials \(Q\) of degree at most four. This quotient never divides by \(p_i\).

The true \(p\) tests through degree four and its exact pure scalar moments through ten now imply
\[
                     \ell_1[X(X-e)Q\,q]=0
                                       \qquad(q\in\mathbb{R}[X]_{\le4}).
\]
Indeed the product has degree at most ten, and the origin and both family weights have zero contribution because \(X(X-e)\) vanishes at them. A nonzero \(Q\) of degree at most three is impossible: take \(q=(X-e)Q\), making the integral \(\ell_1[X(X-e)^2 Q^2]\) strictly positive. But two independent degree-at-most-four null polynomials always combine to a nonzero polynomial of degree at most three. This proves the claimed rank ceiling and contradiction irrespective of signs or dead weights.

As an optional sharp necessary condition, a single nonzero mode must give a degree-four \(Q\), and \((X-e)Q\) is proportional to the monic degree-five orthogonal polynomial for \(X(1-X)dX\). Hence \(e\) must be one of its roots. The replay checks this polynomial and the exact factorization of the five-dimensional signed moment determinant, independently of the positivity proof.

## Replay

With the exact literal late-transmission sibling available, use Python 3 and SymPy:

~~~sh
python3 -B check.py
sha256sum -c MANIFEST.sha256
~~~

The verifier recomputes the literal rough and defect ranks by leaf grafting and checks the signed moment determinant from exact integrals. The proof above covers all real parameter and weight strata in its stated scope, without numerical optimization.
