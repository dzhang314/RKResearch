# Fixed terminal-zero Jacobi mesh: two genuine mixed directions and one invariant obstruction

This is a fully real **strict order-ten 19-stage witness**, and a **fixed-mesh obstruction to order twelve** under its stated canonical pure-word and rank-one stage constraints. It is not an unrestricted stage lower bound. The rank-one \(5+14\) exterior-chart order-eleven witness and its different marked-order-twelve partial witness remain in force; this new mesh deliberately tackles the stronger necessary terminal blindness.

The standalone replay `erk12-f5-terminal-zero-Jacobi-fixed-mesh-mixed-invariant-20261204.py` uses mpmath 1.3.0 and no repository imports. Its three-variable interval contraction certifies the scalar interpolation, the literal fourth-latest \(D_3,N\) compatibility and the literal fifth-latest \(D_4\) compatibility together. In the displayed normalization the unknowns are
\[
   \kappa_g=0.84791508209364226946\ldots,\quad
   s=0.0848303144348540010277\ldots,\quad
   r=0.26661352544742867281\ldots .
\]
Here \(g\) is the **cubic sufficient scalar subfamily**, proportional to \((T-\zeta)^2(T-\kappa_g)\), not asserted necessary. The scaled contraction norm is below \(6.29\cdot10^{-85}\). The actual terminal is scored at \(1/42\), has \(L_w=0\), and retains its live physical mirror tap \(-42a\). The rough clock is \(a=6/25\), and \((b,x,y,\zeta)=(1/5,-1/12,\,0.9933602667648729\ldots,20381/105220)\). All eleven honest inside/outside clocks have distinct nonzero, nonunit values and nonzero scores.

## Global literal order-adjoint construction

Let \(W_{ij}=\lambda_i B_{ij}\), with weighted rough column fixed by \(W_{i,r}=\lambda_iL_i\). As in the terminal-zero/Jacobi note, \(L_i\) is the exact normalized Jacobi trace at all honest interior clocks and \(L_w=0\). Require literal \(D_0,D_1,D_2,D_3,D_4,N\) on every column, where \(D_0=-\nu,\ D_1=-a\nu,\ D_2=-2av\nu/3\), and \(N=\nu B\). Their actual cofactor numerators share \(T(T-\zeta)\) where relevant; \(D_4\) is specifically the degree-five numerator fixed by the last four literal columns, not a separate arbitrary covector. On each scored stage impose rank-one honesty for **all of \(KP_2\)**. The pure adjoints and H5 stage equations are both checked on the actual assembled \(W\).

For honest donor columns numbered from 1, solve all columns \(j\ge4\) independently using their actual future recipients. Columns 4 and 5 have two and one free weighted taps respectively; column 6 has six receivers and six independent equations; later columns are paid by the literal causal tail and the two small compatibility gates. Then solve the first three donor coefficients on each receiver row by its \(KP_2\) honesty equations (one or two literal donors suffices on the early rows). The first three column equations follow from the same \(3\times3\) donor Vandermonde: their discrepancy annihilates \(KP_2\) by the six global pairings of the prescribed weighted read rows with the three honest primitive equations. For the five pure reads these pairings are scalar integration by parts and the \(L\) moments; for \(N\) they are the exact cofactor annihilations of \(J(KP_2)\) and \(L\). The rough column already passes by its moments and the canceled factor in \(\nu_iL_i\). In particular these are a genuine three-control affine family with the mesh held fixed.

## Invariant under every physical linear control on this mesh

Write \(H=ET^3K,\ U=EJK\). On the first five honest donor clocks choose \(c_1,c_2\) and a polynomial \(h\in KP_2\) such that
\[
     V=L+c_1H+c_2U \quad\text{agrees with }Eh
\]
at those five clocks. The actual \(5\times5\) interpolation is nonsingular and is certified. Let \(X\) be the difference of **any two** weighted strictly lower base matrices satisfying the same data on this mesh. Its rough column is zero because \(L\) is prescribed. Each column \(j\ge6\) is zero: at column 6 the actual six receiver read rows have an invertible pivot, and at later columns the shorter pure Vandermonde already determines all available entries. The rank-one stage constraints say \(X Eh=0\). Consequently \(X V=0\) exactly, regardless of the first-five-column choices. It follows that
\[
                       L^\mathsf T W V
\]
is an invariant of the entire admissible affine family, not of the two fitted controls. Its independently replayed interval is strictly positive, approximately \(0.00002421001501987198675\). Hence no setting of the three affine controls on this exact mesh can kill the three true mixed reads \(L^\mathsf T W H,\ L^\mathsf T W U,\ L^\mathsf T W L\) simultaneously.

The three reads are relevant to actual original \(5+6\) conditions: at a real order-twelve method the marked scalar terms in each product are separately correct, so all literal weighted primitive-error products of a size-five and a size-six child must vanish. On the honest scored rows every size-five primitive error is a multiple of \(L\), and at least one such multiple is nonzero (already \(K(T)(T-a)^2\) cannot have zero \(J\)-integral over the real interval \([b,1]\)). The signed rough pair cancels: the two primitive errors agree there through size six when \(\nu\) annihilates the actual grade-six sources, which it does here. For degree six the actual span contains \(H,U,L\) modulo \(V_5=E(KP_2)+\mathbb R e_r\), by the short originals and extensions of \(EK\) and \(e_r\). Pairing with \(L\) drops every nominal polynomial of degree at most six and every \(V_5\) contribution. Thus the indicated three reads are necessary if all the original pair conditions are true, not arbitrary substituted high equations. The argument does not depend on a numeric optimizer and does not cover other meshes, alternative pure adjoints, or non-rank-one stage honesty.

## Exact checked partial witness

Two independent controls make \(L^\mathsf T W H=L^\mathsf T W U=0\) simultaneously. The third read remains the exact positive invariant. The resulting physical tableau satisfies all **1,205 original weights through order ten**, each in both normalized and unscaled original recursions; the first order-eleven failure is approximately \(0.000572426141171733\). Its literal \(5+6\) audit has **99 of 180 weighted double-error products zero**, including all pairs with a short size-six child. These are only double-error products, not a claim that those 99 full order-twelve rooted equations have both single-error terms paid. The first unmatched double-error product is approximately \(3.8337069629694011\cdot10^{-7}\).

The changed degrees of freedom for a next genuine test are scalar: varying the quartic double-root numerator (and hence the twelfth scalar moment) changes the invariant itself. Retuning the three \(W\) controls on this fixed mesh cannot do so.