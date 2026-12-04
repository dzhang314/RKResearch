# Terminal moment obstructions on six distinct abscissae

These two exclusions apply to one particular adjoint regime in real DIRK constructions. They do not exclude all twenty-stage tableaux. Unlike a determinant computed on one numerical family, the conclusions do not fix the values of any of the distinct nonterminal abscissae.

## Common hypotheses

Use the final six physical stages. Each has nonzero output weight, and the backward abscissae \(y_i=1-c_i\) are distinct, ending at zero. Write \(f_i\) for their scalar marks. A polynomial subspace on a suffix means evaluation at the abscissae in that suffix. Use \(Jp(y)=\int_0^y p(t)\,dt\). The weighted transpose of a lower-triangular tableau restricts to each suffix:
\[
 (D v)_j\coloneqq b_j^{-1}\sum_{i\ge j}b_i a_{ij}v_i .
 \tag{1}
\]
The only properties of this operator that enter the proof are linearity, restriction to suffixes, and the following polynomial bounds:
\[
 Dp-Jp\in fP_3\quad(p\in P_4),\qquad D(fq)\in fP_3\quad(q\in P_2);
 \tag{2}
\]
\[
 Dp-Jp\in fyP_1\quad(p\in P_3),\qquad D(fy)\in fyP_1 .
 \tag{3}
\]
In the known sixteen-mark regime, (3) follows on the branch where the extra ninth-size annihilator is **unused**, from the full cubic and first-marked adjoint identities with quadratic marked corrections. For an order-thirteen method where the annihilator of its through-eight space is exactly the four weighted marked powers through three, the missing quartic and marked defects give (2). These are assumptions when applying the theorem elsewhere. In particular the ordinary order-twelve construction need not satisfy (2).

On the last four stages let \(q\in P_2\) interpolate \(f\) at the three nonzero backward abscissae. Then \(yq\) and \(fy\) agree on the entire suffix. By (3), \(J(yq)\in fyP_1\) there. The argument below uses this one necessary consequence of the entire triangular tableau.

## All six marks nonzero: the regular moment equations

For the last five sites define \(N(X)=\prod_i(X-y_i)\) and use the functional with values \(\mu(p)=\sum_i p(y_i)/(f_i N'(y_i))\). A scalar \(p\in P_4\) has samples in \(fP_2\) if and only if \(\mu(p)=\mu(Xp)=0\), by cardinal interpolation. Condition (2) implies \(\mu(Jp)=0\) for every such \(p\), because its samples are then in \(fP_3\). Thus
\[
 \mu(Jp)=\mu((\alpha+\beta X)p)\quad(p\in P_4).
 \tag{4}
\]
Assume the regular case \(\alpha\mu(1)\prod_{j=1}^5(1-j\beta)\ne0\). Scale the abscissae by \(\alpha\) and normalize the functional so \(\alpha=\mu(1)=1\). Its first six moments are now
\[
 m_0\coloneqq 1,\qquad m_k\coloneqq k!\big/\prod_{j=1}^{k}(1-j\beta),\quad 1\le k\le5 .
 \tag{5}
\]

Let \(\xi\) be the fifth site counted backward. On the last three nonzero sites the corresponding three-site cardinal functional equals \(\mu(X(X-\xi)\,\cdot)\). The quadratic \(q\) interpolating their marks is nonzero and is killed by this functional and its \(X\) multiple. The four-site consequence above also says \(\mu((X-\xi)J(Xq))=0\): on those three nodes \(J(Xq)/(Xf)\) agrees with an affine polynomial. Writing \(q\) in the basis \(1,X,X^2\), the three linear equations have rows
\[
 m_{k+2}-\xi m_{k+1},\quad m_{k+3}-\xi m_{k+2},\quad
 (m_{k+3}-\xi m_{k+2})/(k+2),\qquad k=0,1,2 .
 \tag{6}
\]
Their determinant is
\[
 \frac{24(1+\beta\xi)^2}
 {(\beta-1)^3(2\beta-1)^3(3\beta-1)^3(4\beta-1)^2(5\beta-1)} .
 \tag{7}
\]
Hence \(1+\beta\xi=0\).

Let \(x\) be the sixth abscissa counted backward. The six-site counterpart \(\nu\) satisfies \(\nu((X-x)p)=\mu(p)\). Therefore its moments satisfy \(n_0=t,\ n_{k+1}=x n_k+m_k\). At six sites a scalar polynomial has samples in \(fP_2\) if and only if its first three inverse-mark moments vanish. From (2) its primitive then has samples in \(fP_3\); in particular \(\nu(Jp)=0\). Hence \(\nu J\) is in the span of \(\nu,\nu X,\nu X^2\) on \(P_4\), so the five-by-four matrix with rows
\[
    (n_k,\ m_k,\ m_{k+1},\ n_{k+1}/(k+1)),\qquad 0\le k\le4 ,
 \tag{8}
\]
has rank at most three. The middle two columns have an invertible minor on the first two rows. Eliminate them there. Two minors of the residual three-by-two matrix, viewed as quadratics in \(t\), have resultant \(62208x^2(\beta-1)^5(2\beta-1)(1+\beta x)^2\), after removing constant content and nonzero regular denominators. Since \(x\ne0\), this gives \(1+\beta x=0\). It contradicts \(x\ne\xi\) and (7). Resonant cases of (4) are **not** excluded by this calculation.

## The fifth backward site has zero mark: no regularity assumption

Now let the unique zero mark among the six occur at the fifth backward site \(\xi\). Keep the regular terminal clock zero and the other five nonzero marks. Form \(\mu\) on the four nonzero-marked sites of the last five, using their four-node polynomial in the same inverse-mark formula. The condition \(p\in fP_2\) on these five sites is exactly \(p(\xi)=\mu(p)=0\). By (2), \(Jp(\xi)=0\) whenever both hold. Since integration to \(\xi\ne0\) is not a multiple of evaluation at \(\xi\) on \(P_4\), there exist a nonzero constant \(k\) and a constant \(\lambda\) with
\[
       \mu(p)=k\big(Jp(\xi)-\lambda p(\xi)\big),\qquad p\in P_4 .
 \tag{9}
\]
Discard the common \(k\). The three-site functional is now \(\mu(X\,\cdot)\). Applying to the same quadratic \(q\) gives a singular matrix with rows \(m_{j+1},m_{j+2},m_{j+2}/(j+2)\) for \(0\le j\le2\), where \(m_i=\xi^i(\xi/(i+1)-\lambda)\). Its determinant is \(-\lambda^2\xi^9/720\). Thus the endpoint correction vanishes.

Rescale so \(\xi=1\) and \(m_k=1/(k+1)\). Upon adding the sixth site \(x\), form \(\nu\) on its five nonzero-marked sites, still with \(\nu((X-x)p)=\mu(p)\) and \(n_{k+1}=xn_k+m_k\). A scalar \(p\) has samples in \(fP_2\) on the full six exactly when \(p(1)=\nu(p)=\nu(Xp)=0\). By (2), \(\nu(Jp)=0\) on this subspace. Thus the five-by-four matrix with rows \((1,n_k,1/(k+1),n_{k+1}/(k+1))\) has rank at most three. Its first four rows and its rows \(0,1,2,4\) give two quartic minors; their numerators are quadratic in \(t=n_0\), with resultant \(7776x^2(x-1)^6\). Both alternatives are already occupied. This excludes the measured-fifth pattern without assuming a regular inverse-mark pencil.

`replay.py` regenerates the determinants and resultants with SymPy over the rationals. No numerical evidence or Lean-native verification is assumed.
