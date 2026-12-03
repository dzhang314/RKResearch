# Two distinct late off-score raws cannot leave score 12 immediately after first score 11

**Result.** Retain real strict ordinary nineteen-stage ERK12 with the original protected full-spread, escaping, neutral six-root nonidentity hypotheses of the [actual six-root census](../erk12-nineteen-protected-four-four-neutral-six-root-late-suffix/README.md). If the first positive honest score is physical 11 and the two other retained raws have distinct reflected clocks outside all five positive scores, physical 12 cannot be the second positive score. The cases where physical 12 is raw or the remaining two raws have the same clock are outside this leaf.

Only physical 18 is omitted. Write \(x\) for the reflected first score at original 11 and \(e\) for the supposed second score at original 12. The four positive scores after \(x\) have distinct labels \(\mathcal Y\) and \(e\in\mathcal Y\). The two later off-score raw labels \(r,s\) are distinct, outside \(\mathcal Y\) and \(x\), with zero ordinary mass and nonzero signed reads. Use the [true original weighted rule](../erk12-nineteen-protected-four-four-neutral-zero-complete-early-external/README.md#1-the-projection-does-not-move-the-initial-physical-rows), \(b\rho+sP_2\mapsto bJ\rho+sQ_3\) on the strictly causal comparison, with anchored \(\rho\in YP_3\) and \(J\) from reflected zero. Numerical unit/zero for a raw is allowed; the literal terminal is separately zero by the anchor and its \(s=0\).

## 1. Two actual rows, independent of the free raw labels

Put \(D(Y)=(Y-r)(Y-s)\). Through physical 11 take the actual row \(b\rho_0+sD\), where \(\rho_0(y)=W_y=-s_yD(y)/b_y\ne0\) at all four later scores. Its true advance omits both raw roots, so it gives
\[
                            J\rho_0(y)=(\alpha+\beta y)W_y
                                \quad(y\in\mathcal Y).
\]
The true strict read at score \(x\) may also constrain this pair, but is not used here. Let \(L_e\in YP_3\) be the anchored cardinal at \(e\) among the four later positive scores. The pure ordinary row \(bL_e(Y)\) is supported through physical 12: weight zero at all raws, cardinal zero at the other later scores, terminal zero, and the earlier first score can be included. Its genuine advance clears all four measured scores, including actual 12 by strictness, and both omitted raws. Therefore
\[
                     A_y=(JL_e)(y)=(u+v y)W_y
                              \quad(y\in\mathcal Y).
\]
This uses the *actual* next score, not a refundable score probe. The exact fixed checks show every \(A_y\ne0\), so all \(u+v y\) are individually nonzero and the projective pair \((u,v)\ne(0,0)\).

With \(T_4=\prod_{y\in\mathcal Y}(Y-y)\) and \(T_{yz}=(JL_z)(y)\), the first row condition is that \((TW)_y/W_y\) be affine across the four later scores. Substituting \(W_y=A_y/(u+vy)\) and multiplying by the common nonzero \(\prod_{z}(u+v z)\), its two barycentric conditions are the genuine homogeneous quartics
\[
 P_k(u,v)=\sum_{y,z\in\mathcal Y}
     \frac{y^kT_{yz}A_z}{T_4'(y)A_y}\,
     (u+vy)\!\!\prod_{w\in\mathcal Y\setminus\{z\}}\!\!(u+vw)=0,
                 \qquad k=0,1 .
\]
This uses no lower rank or fixed ratio for the signed output vector.

## 2. Exact forbidden projective factor and replay

Both quartics are divisible by \(u+e v\) in the original homogeneous polynomial ring. Indeed at \(u=-ev\) the only surviving summands can have \(z=e\). There \(T_{ye}=A_y\) cancels, and the remaining sum is a common factor times \(\sum_{y\in\mathcal Y}y^k(y-e)/T_4'(y)=0\) for \(k=0,1\). This factor is forbidden at any genuine solution because \(A_e\ne0\) and \(W_e\ne0\). The two resulting homogeneous cubics must therefore vanish. Their degree-three padded Sylvester determinant in chart \(u=1\) also detects \(u=0\): a common root there would give both top coefficients zero, hence a singular padded matrix. Degree drop at a specialization is consequently safe.

Run `node replay.js`. Both split places 653 and 1373 give five distinct nonzero/nonunit fixed residues with quintic leader 132 a unit. The 20 ordered \(x\ne e\) choices give 80 nonzero anchored primitive \(A_y\)-guards, with products \(477,529\). The corresponding quotient-cubic padded determinant products are \(56,723\), nonzero in every orientation. All fixed interpolation and integration denominators are units; no projective parameter or off-score raw clock is reduced. This is a written exact proof and finite replay, only the stated next-score branch.
