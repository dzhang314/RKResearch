# An ordinary missing head cannot have an undetected quadratic defect

**Claim.** Consider an order-eight lower-triangular tableau \(A,b\) on at most ten stages over any characteristic-zero field with common diagonal \(g\ne0\). Assume there is a nine-edge chain of individually nonzero strict coefficients ending at an individually nonzero weight. If its original ordinary accelerated head \(H\) is zero on stage \(p_3\) of that chain, then the pointwise vector \(b\odot D_2\) is **nonzero**, with \(D_2=2A c-c^2\). Equivalently, pointwise vanishing \(b\odot D_2=0\) forces the ordinary head to be detected. This is a new short proof of the undetected part of the [earlier full written head theorem](../sdirk-eight-depth-nine-delayed-head-rational-certificates/README.md), not a changed stage bound. The arithmetic proof here is over original integer polynomials. It is not itself an end-to-end Lean theorem.

This implication does not address either an ordinary missing head with \(b\odot D_2\ne0\), or a missing signed head. A vanishing weighted *sum* of defects is not sufficient.

## Physical necessity before elimination

Use \(gx=c_{p_1}-g\) and \(gY=1-g-c_{p_8}\). If \(H_{p_3}=0\), the [original physical diagonal cover](../sdirk-eight-nine-chain-short-diagonal-cover-native/README.md) supplies
\[
 x\in\{1,2\},\qquad f_{x,3}(g)f_{x,12}(g)=0,\qquad m_x(g,Y)=0,
\]
where \(g^6 m_x=161280\,M_{\rm raw}\) and \(M_{\rm raw}\) is the genuine vanished three-hop read. The [three physical clock insertions](../sdirk-eight-nine-chain-opposite-clock-grids-native/README.md) identify the actual stages \(p_4,p_5,p_6\) as an arithmetic triple with origin \(a=(3-x)g\), using the separately paid nonzero two-hop read. Write its unknown spacing as \(d\); it is not assumed nonzero, or tied to any auxiliary polynomial. The final three clocks, from the true signed end, are \(e-2gY,e-gY,e\), with \(e=1-g\). This reasoning has not used the individual weights away from the given terminal.

Suppose in addition \(b\odot D_2=0\). Then [the four original left weights vanish individually](../sdirk-eight-nine-chain-missing-defect-support-native/README.md). Thus the remaining quadrature support lies in those two actual arithmetic triples. Even if clocks collide or more weights vanish, the polynomial
\[
 P(X)= (X-a)(X-a-d)(X-a-2d)(X-e+2gY)(X-e+gY)(X-e)
\]
vanishes on all live quadrature rows. Order eight forces \(840\int_0^1 X^iP(X)\,dX=0\) for \(i=0,1\). No normalization by weights, interpolation matrix, differences of the physical clocks or the unknown spacing is used.

## Two exact unlocalized eliminations

For fixed \(x\) the two moments are \(A+Bd+Cd^2,\ R+Sd+Td^2\), with coefficients in \(\mathbb Z[g,Y]\). Their simultaneous vanishing gives
\[
 0=(AT-CR)^2-(AS-BR)(BT-CS)=112\,r_x(g,Y).
\]
Indeed \(AT-CR=-d(BT-CS)\) and \(AS-BR=d^2(BT-CS)\). This is valid even if a leading coefficient or all three projective minors specialize to zero. The bidegree of the original left-hand polynomial is \((18,8)\).

Next, form the eleven coefficient rows of the eight shifts of \(m_x\) and three shifts of \(r_x\). Cofactors after symbolic common-content removal are only a way to *find* polynomial multipliers. The archive verifies the identities themselves, over the undivided original integer polynomials,
\[
 U_x m_x+V_x r_x=T_x(g),\qquad
 h_xT_x+k_x f_{x,3}f_{x,12}=c_x,\quad c_x\in\mathbb Z_{>0}.
\]
The targets have degree 94 in both phases; the 1,710-bit and 1,558-bit scalar constants are nonzero respectively. Since the first identity is coefficientwise and the second does not assume any leading term, zero cofactor or degree-drop specialization creates no exception. A physically necessary common point would take all three input polynomials to zero and hence the nonzero integer \(c_x\) to zero, contradicting characteristic zero. We use neither direction of a claimed equivalence between a vanishing resultant and existence.

## Replay

~~~sh
python3 -B certify.py | cmp - original-exact.txt
python3 -B direct.py | cmp - direct-exact.txt
~~~

The first route uses python-flint 0.9, constructs the original quadrature polynomials and exact Bézout identities, and requires the resulting decompressed witness to be byte-identical. To regenerate the archive in an empty scratch copy, omit **witness.json.xz** and run **python3 -B certify.py --emit**, with the pinned original three-variable table in its sibling directory. The independent standard-library **direct.py** neither solves a resultant nor imports the generator: it verifies all coefficients by sparse integer/rational convolution, all 24 terms of the smaller determinant, and all 11 coefficient rows for each phase. It also directly integrates both actual scalar head polynomials with the beta moments to identify \(m_x\), the three marks and their anchor. The published native input facts and the written original-algebra conclusion have distinct proof scopes.
