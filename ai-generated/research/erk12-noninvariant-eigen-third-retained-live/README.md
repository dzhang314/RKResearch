# The third-last retained weight is nonzero in the noninvariant eigenrow case

**Scope.** Let \(K\) be a characteristic-zero field. Let \((A,\mathbf b)\) be a strict eighteen-stage ERK tableau of ordinary order twelve with \(\dim F_6=6\). Suppose no same-width order-twelve tableau has zero first reflected residual. Suppose the first residual is a clock eigenrow, but the actual grade-nine annihilator is not clock invariant. In the literal seventeen-stage prefix obtained by folding the terminal duplicate, all three last retained output weights are nonzero. This uses the checked ordinary order-eleven floor (no strict width-sixteen tableau) and the field ordinary order-twelve floor (no strict width-seventeen tableau). It assumes neither positivity nor any raw-stage count. It is a written structural result, not an exclusion of the whole chart or a new width bound.

All indices below are physical and one-based. Write \(E_g\) for numerical Butcher weight vectors through rooted size \(g+1\). The pure space \(F_g\) is the kernel of the original polynomial model at that grade; only the standard pure-product and grade-five fibre-lift facts are used.

## 1. Literal folding and paid rows

The native eigenrow theorem makes the first original residual a nonzero multiple of one contrast, with equal clocks and equal true \(E_{10}\) reads. The original terminal residual is nonzero by the existing unit-terminal alignment and last-weight results, so this pair consists of stage 18 and one physical \(x<18\). Let \(S\colon K^{17}\to K^{18}\) copy retained read \(x\) into old position 18. Let \(B\) be the literal leading \(17\times17\) strict submatrix, \(\mathbf w^{\mathsf T}\coloneqq\mathbf b^{\mathsf T}\!S\), and \(Y\) its reflected clock diagonal. This is ordinary order eleven: the genuine original Butcher weight vectors through size eleven are copied exactly from those of \(B\), by induction using the equality on \(E_{10}(A)\). The final original column is zero, so no retained matrix entries are changed. The induced clock intertwines \(S\).

Define the actual unary discrepancy and the reduced first residual by

$$
\mathbf h^{\mathsf T}\coloneqq (A_{18,*}-A_{x,*})S,\qquad
\mathbf d^{\mathsf T}\coloneqq\mathbf w^{\mathsf T}\!B-\mathbf w^{\mathsf T}\!Y. \tag{1}
$$

Then \(AS-SB=\mathbf e_{18}\mathbf h^{\mathsf T}\). The true grade-nine numerical room of \(B\) lies in the kernel of \(\mathbf h^{\mathsf T}\) because advancing its original lift lies at grade ten, where the copied reads still agree. Original first-residual payment on the copied room gives \(\mathbf b^{\mathsf T}\!AS=\mathbf w^{\mathsf T}\!Y\), hence \(\mathbf d^{\mathsf T}=-b_{18}\mathbf h^{\mathsf T}\). The former identity also supplies the paid weight \(\mathbf w^{\mathsf T}\!Y\) on genuine size-eleven inputs, independently of the ordinary order of \(B\).

In fact \(h_{17}=A_{18,17}\ne0\). If it vanished and \(w_{17}\ne0\), change only the last row of \(B\) by \((b_{18}/w_{17})\mathbf h^{\mathsf T}\). This is strict because \(h_{17}=0\). It preserves all vectors of rooted size at most eleven: every possibly new child evaluation uses a child of size at most ten and is killed by \(\mathbf h^{\mathsf T}\). At size twelve a nonunary root uses only factors of size at most eleven, so all its elementary weights were preserved by folding and remain unchanged. At a unary root the exact original-minus-folded error is \(b_{18}\mathbf h^{\mathsf T}\boldsymbol{\Phi}_t(B)\), where \(t\) is the size-eleven child; the last-row edit restores it. This would be forbidden ordinary order twelve in width seventeen. If instead \(w_{17}=0\) and \(x\ne17\), then the original stage 17 has zero weight and zero column, so delete it before folding, again giving forbidden width seventeen at order twelve. If \(w_{17}=0\) and \(x=17\), delete the zero-weight strict terminal from the actual order-eleven fold, contradicting the width-sixteen floor. These deletions are literal: all retained rooted vectors are unchanged on retained coordinates.

The original \(b_{18}\ne0\) by the field width floor. Therefore, putting \(y=Y_{17,17}\), strictness gives

$$
d_{17}=-w_{17}y=-b_{18}h_{17}\ne0. \tag{2}
$$

The true ranks of the reduced \(E_6,E_7,E_8,E_9\) are \(13,14,15,16\): all are transferred injectively by the exact copy. The measured strict clock spreads on grades 6–9 transfer as well. The reduced \(E_9\) is not clock invariant: otherwise its original exact copy would be invariant, and symmetry of the clock diagonal would make the original annihilator invariant. Thus the reduced \(E_9,E_8,E_7\) all escape the clock. For \(E_8,E_7\) this follows from the strict measured next spreads, respectively \(E_9=E_8+YE_8\) and \(E_8=E_7+YE_7\). In particular a clock eigenvector in reduced \(E_9\) descends to \(E_7\) by two one-rank drops; a third drop puts it in \(E_6\) when needed below.

Consequently \(\operatorname{Ann}(E_9(B))=K\mathbf d^{\mathsf T}\) and \(\operatorname{Ann}(E_8(B))=\operatorname{span}\{\mathbf d^{\mathsf T},\mathbf d^{\mathsf T}\!Y\}\). For the second equality, the second row annihilates \(E_8(B)\) by the clock step and is independent because \(E_9(B)\) is not invariant. Define

$$
\mathbf r_j^{\mathsf T}\coloneqq\mathbf w^{\mathsf T}\!Y^jB-\frac{\mathbf w^{\mathsf T}\!Y^{j+1}}{j+1}\quad(j=0,1,2). \tag{3}
$$

The original analogue of \(\mathbf r_1^{\mathsf T}\) is paid on \(E_9(A)\), and the original analogue of \(\mathbf r_2^{\mathsf T}\) on \(E_8(A)\). On the literal fold, each resulting row differs from the restricted original row by \(-b_{18}Y_{x,x}^{\,j}\mathbf h^{\mathsf T}\). This follows directly from \(AS-SB=\mathbf e_{18}\mathbf h^{\mathsf T}\), with the original and retained reflected clocks equal at the copied site. Thus the reduced \(\mathbf r_1^{\mathsf T}\) is a multiple of \(\mathbf d^{\mathsf T}\); at stage 17 that multiple is \(y/2\). The reduced \(\mathbf r_2^{\mathsf T}\) lies in \(\mathbf d^{\mathsf T} P_1(Y)\), where \(P_1\) denotes all degree-at-most-one scalar polynomials. Finally \(\mathbf d^{\mathsf T}\!B\) lies in that same space since \(B E_8(B)\subset E_9(B)\). These are exact statements about measured rows, not an assumption of order twelve in the fold.

## 2. The first two retained reverse clocks are nonzero and distinct

Put \(z=Y_{16,16}\). Evaluating \(\mathbf r_0^{\mathsf T}=\mathbf d^{\mathsf T}\) and \(\mathbf r_1^{\mathsf T}=(y/2)\mathbf d^{\mathsf T}\) at 16, where only the actual incoming transpose coefficient from stage 17 remains, gives

$$
w_{17}B_{17,16}=w_{16}z(z-y)/y,\qquad d_{16}=w_{16}z(z-2y)/y. \tag{4}
$$

If \(w_{16}=0\), its entire retained column is zero, and deleting it contradicts the ordinary order-eleven floor. If \(z=0\), (4) gives \(B_{17,16}=d_{16}=0\), so \(h_{16}=0\). The earlier duplicate cannot be stage 16 because its clock has reflected value \(y\ne0\). Its input at 16 vanishes by strictness if \(x<16\), or by \(B_{17,16}=0\) if \(x=17\). Thus \(A_{18,16}=0\) by the actual unary discrepancy, and the whole original column 16 is zero. Its original weight is \(w_{16}\ne0\), so move the inert unit-abscissa stage to the end and use the checked literal terminal alignment. Strictness is preserved because no stage reads that column. This contradicts the nonalignment assumption.

If \(z=y\), (4) gives \(d_{16}=-w_{16}y\). The signed pair \(w_{17}\mathbf e_{16}-w_{16}\mathbf e_{17}\) lies in reduced \(E_9\) and has one clock, so descends to \(E_6\) by the three drops above. Its original exact copy pairs to zero with every \(F_5(A)\) column by ordinary order-twelve pure products. The copy is literal and multiplicative, and all these columns are copied, so the pairing is \(w_{16}w_{17}(f_{16}-f_{17})\). Thus original 16 and 17 agree on \(F_5\), then on \(E_5\) by the equal clock and the polynomial-plus-pure decomposition, then on original \(E_9\) by its whole-clock grade-five lift. Their contrast, together with the independent contrast involving old 18, would span the rank-two original annihilator by clock eigenrows. This is excluded. Hence \(z\ne y\).

Now set \(\lambda\coloneqq z/y\). Equations (2)–(4) give \(\lambda\ne0,1\). If \(\lambda=2\), then \(d_{16}=0\) but \(B_{17,16}\ne0\), so \((\mathbf d^{\mathsf T}\!B)_{16}=d_{17}B_{17,16}\ne0\), contrary to \(\mathbf d^{\mathsf T}\!B\in\mathbf d^{\mathsf T} P_1(Y)\). Therefore \(\lambda\ne2\). Evaluating the exact affine polynomial at the two distinct clocks gives

$$
(\mathbf d^{\mathsf T}\!B)_i=d_i\,\frac{Y_{i,i}-y}{2-\lambda}. \tag{5}
$$

## 3. A weight-zero third retained stage forces an impossible repeated clock

Suppose \(w_{15}=0\). If \(d_{15}=0\), the first two paid residual rows make the weighted taps from 15 to 16 and 17 sum to zero with both multipliers \(1\) and \((z,y)\). The clocks are distinct and both later weights are nonzero, so both taps vanish. The retained column is dead and can be deleted, contradicting the order-eleven floor.

Otherwise put \(q\coloneqq Y_{15,15}/y\). The same two residual equations give the actual normalized taps

$$
\frac{w_{17}B_{17,15}}{d_{15}}=\frac{1/2-\lambda}{1-\lambda},\qquad
\frac{w_{16}B_{16,15}}{d_{15}}=\frac{1}{2(1-\lambda)}. \tag{6}
$$

Substituting (6) and the two later ratios \(d_{17}/w_{17}=-y\), \(d_{16}/w_{16}=y\lambda(\lambda-2)\) in (5) yields \(q=\lambda(\lambda-1)/2\). Next, the affine coefficient \((\mathbf r_2)_i/d_i\), divided by \(y^2\), is \(1/3\) at clock ratio \(1\) and \((-\lambda^2+3\lambda-3)/(3(\lambda-2))\) at clock ratio \(\lambda\). Its affine interpolation at \(q\) is \((3-\lambda^2)/6\). The two actual taps (6) give instead \((1-\lambda)/2\). Equating these forces \(\lambda(\lambda-3)=0\). Hence \(\lambda=q=3\): the raw stage 15 repeats the live nonunit clock of stage 16.

The nonzero vector \(\mathbf v\coloneqq d_{16}\mathbf e_{15}-d_{15}\mathbf e_{16}\) is in the true reduced \(E_9\) and is a clock eigenvector. The two exact clock escapes proved in Section 1 descend it to reduced \(E_7\). The actual ordinary order-eleven payment there is

$$
\mathbf w^{\mathsf T}\!B^3\mathbf v=\tfrac1{3!}\mathbf w^{\mathsf T}\!Y^3\mathbf v. \tag{7}
$$

For a tree of size \(m\le8\), this identity follows by comparing its three extensions with the threefold binomial in the reflected clock; both are within order eleven. Specifically the three-extension weight is \([t!(m+1)(m+2)(m+3)]^{-1}\), while the size-\(m+r\) leaf-attachment weight is \(m/[t!(m+r)]\) for \(0\le r\le3\). The same identity holds on their linear span. In (7) the left side is zero by strictness and support starting at stage 15, which leaves only two later positions. Its right side is \(-d_{15}w_{16}z^3/3!\ne0\). This proves \(w_{15}\ne0\).
