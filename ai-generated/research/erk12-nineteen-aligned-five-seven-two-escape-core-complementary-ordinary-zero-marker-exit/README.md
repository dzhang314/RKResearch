# The ordinary-silent cubic with a complementary fifth image

**Theorem.** Retain the real nineteen-stage aligned full-spread two-escape multiclock core and the genuine flag and products of the [core cubic theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md). Suppose \(Bv=0\) but \(\mu\ne0\), so the true ordinary fifth-head image \(Bw=hS_3(c)+\mu\sigma\) has a nonzero complement to \(hP_3(C)\).

1. There are exactly nine nonorigin zero-weight positions: literal2 and eight \(h\)-active, nonzero-\(v\) positions at eight distinct labels. The square is uniform, \(v^2=vR_3(c)\), and
   \[
     \ker(B|_{F_6})=\mathbb R d+vP_3(C),
     \qquad h\odot(v-R_3(c))=(\lambda/\mu)Bw .
   \]
2. If \(\lambda=0\), the terminal marker cannot have \(N_1=0\).

This excludes a different original-coordinate inventory from the six-quiet branch. It does not exclude \(\lambda\ne0\), nonzero \(N_1\), or an unrestricted width-nineteen tableau. The real ERK12 interval remains **19–20**. The proof is exact written mathematics with arithmetic replay, not native Lean.

## 1. The original nine-position zero-weight plane

Let \(Z\) be the coordinate subspace supported at nonorigin \(b_i=0\) sites, with dimension \(r\). The core theorem gives \(d=d_2e_2\), literal2 the sole nonorigin joint zero of \(b,h\) in this chart, and
\[
 F_6=\mathbb R d\oplus vP_3(C)\oplus wP_1(C),\qquad
 W=\operatorname{Ann}E_6=hP_3(C)\oplus\mathbb R\sigma .
\]
Since \(Bv=0\), the true affine \(P_1\) in \(Bv=hP_1(c)\) is zero (the first two \(h\)-marks are independent). Thus the exact coefficient identity \(\lambda P_1=\mu Q_1\) gives \(Q_1=0\), proving the uniform square. Replace the last row generator of \(W\) by the actual \(Bw\). This row is nonzero, belongs to \(W\), and cannot be supported on a single clock since the invariant adjoint core is zero. Consequently \(Bw,(Bw)C\) are independent. They are the two ordinary images of the genuine \(wP_1\) direction. The displayed flag now gives the asserted rank-five pure kernel, supported in \(Z\).

For any \(z\in E_6\cap Z\), its degree-at-most-six actual scalar model \(p\) has \(p(0)=0\) by the origin anchor. Its ordinary moments through degree five vanish because \(Bz=0\). Write \(p=Xq\) and use \(q\) as the moment test; then \(\int_0^1Xq(X)^2\,dX=0\), so \(p=0\). Thus \(E_6\cap Z=F_6\cap Z=\ker(B|_{F_6})\).

The genuine \(v\) must have at least five nonzero-entry clocks: otherwise its four marks through \(vC^3\) interpolate every localization of \(v\), putting their invariant span in \(F_6\) and \(v\) in \(U=\mathbb R d\), a contradiction. Each of these nonzero-\(v\) positions is in \(Z\) away from literal2, hence \(h\)-active. The row \(Bw\) vanishes on \(Z\), and the restriction of \(hP_3\) has rank four by these labels. Thus \(r-4=5\), giving \(r=9\).

If a site \(i\in Z\setminus\{2\}\) had \(v_i=0\), all vectors in the kernel on \(Z\) would vanish there. Its individual coordinate selector would then lie in \((hP_3)|_Z\). Such a degree-three multiplier of \(h\) would have to vanish on the five or more nonzero-\(v\) labels and hence be zero, contradictory. If two of these raw sites \(i,j\) shared a clock, \(h_j e_i-h_i e_j\) would lie in the same kernel. It is zero at literal2, so equals \(v\) times a polynomial of degree at most three. That polynomial would vanish at at least four other nonzero-\(v\) labels, again impossible. This proves the eight distinct labels without any sign hypothesis on \(h\) or \(b\). Pairing the four \(v\)-marks against the four \(h\)-marks gives seven zero moments on the eight distinct raw labels; their \(h_i v_i\) are therefore exactly a nonzero multiple of the barycentric weights of these labels.

Finally
\[
 h\odot v=h(G_3-(\lambda/\mu)S_3)(c)+(\lambda/\mu)Bw .
\]
On the eight actual raw active positions the last term vanishes, and \(v_i=R_3(c_i)\). Both polynomials have degree at most three, so the stated identity follows. In particular when \(\lambda=0\), the entire active \(h\)-row sees the uniform polynomial \(R_3\), including on original \(v=0\) positions. An \(h\)-active position of nonzero ordinary weight then has \(R_3(c_i)=0\). There are at most three distinct such clock labels.

## 2. If the multiplier is zero, all living labels are fixed

Take \(\lambda=0,N_1=0\) from now on. At every living position \(d=v=0\), so \(F(c_i)- (e_{19})_i=0\) for the actual \(F(X)=XD_5(X)\); all living clocks are among the seven fixed Lobatto labels. The ordinary moment conditions force their pooled weights to be the fixed positive Lobatto weights, by the seven-node Vandermonde. The [fixed scalar rule](../erk12-nineteen-aligned-five-seven-variable-cubic-fit/README.md#3-original-honest-scalar-axes-and-the-three-linear-residuals) uses only exact scalar moments, not that packet's head inventory. At every label, there are at most two living physical peers: their local \(E_6=P_6(c)+F_6\) features reduce to \(1,w\), and all local fibres have full rank since \(K=0\). Literal terminal is the only living unit clock by the actual marker, and \(h_{19}=0\) by strictness and \(c_{19}=1\).

We need two precise facts about numerical zero. If \(R_3(0)=0\), all physical zero-clock positions have \(v=d=0\); hence there are at most two such positions in total, including literal1. If \(R_3(0)\ne0\), \(v_1=0\) and \(h\odot v=hR_3(c)\) imply \(h_1=0\). Since \(w_1=0\), the genuine \(W=hP_3+\mathbb R Bw\) then annihilates \(e_1\) and \(e_1\in E_6\). Its model \(P\) has \(P(0)=1\) and \(P(1)=0\): the scalar-minus-numerical difference is in \(F_6\), which has zero literal terminal read. Since \(Ce_1=0\), \(XP\) is in the exact [grade-seven alias space](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#1-two-genuine-zero-numerical-profiles-at-every-new-grade) spanned by \((1-X)F\) and \(JF\). The value \(JF(1)=1/42\) forces the second coefficient zero. The origin normalization then gives \(P=-(1-X)D_5\) and \(b_1=\int_0^1P=1/42\). This is already the full fixed ordinary origin weight. With at most two living peers at zero, no other living zero-clock site is possible. These facts do not assume \(b_1\) or \(h_1\) nonzero before the anchor calculation.

## 3. Apply the original paid matched chronology

Use reflected clocks \(Y=I-C\), \(\beta=bY\), and only the exact lower-state comparison of the [fibre-safe theorem](../erk12-nineteen-aligned-fifth-fibre-safe/README.md). Its hypotheses hold here: \(L_2=\mathbb R h,L_3=hP_1(Y),L_4=hP_2(Y)\), \(h\) has at least five active labels, and the scalar beta/h moments and the grade-five final fourth primitive are original order conditions. These flags are from the [two-escape structure](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md#1-the-entire-clock-filtration-of-the-backward-flag); the six-quiet assumptions are not used.

Remove the positions with \(\beta=h=0\). Fold all equal-ratio active repeats using the same strict normalized copy as in that theorem, which retains one active representative even if its pooled moment amplitude is zero. Only the required original weighted states are transferred: costs through three copy, as do their marks, and a final advance of any such operand is the actual restricted read. In particular the two rows \(VA\) and \(V(AY-YA-A^2)\) used below transfer exactly: \(V\) has weighted cost at most two relative to \(\beta\), and the operands preceding its last advances have cost at most three. A same-clock triangular change for a matched contrast in this comparison also commutes with \(Y\). Replacing the later reverse axis by its two-coordinate contrast leaves the earlier active comparison read untouched, and does not alter any premise about original physical weights.

The comparison's necessity statement gives three distinct reverse active labels \(t,u,p\), followed by the quiet score or active contrast at \(p\). Write \(z\) for the matched column in the comparison. It has \(hz=0,\ \beta z\ne0,\ (AY-YA-A^2)z=0\), and the true fourth defect is nonzero there. The complement of \(W\) is therefore nonzero at \(z\). The exact [matched ratios](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-four-complete/README.md#1-the-fixed-living-quiet-labels-and-a-genuine-matched-reverse-inlet) are
\[
 \frac{\beta_t}{h_t}=-\frac1t,\quad
 \frac{\beta_u}{h_u}=\frac{2t-p}{t(p-2u)},\quad
 \frac{\beta_p}{h_p}=\frac{3p^2-4p(u+t)+6ut}{tp(p-2u)} ,
\]
with actual nonzero \(t,p,p-2u\). No division by \(u\) is involved.

The first active \(t\) is living. The matched \(p\) must carry an original living score since \(\beta z\ne0\), so it is fixed and nonunit. Moreover \(p\ne1\) in reflected coordinates. Indeed a match at the original zero fibre uses two retained positions there. If \(R_3(0)=0\), the full fibre has at most two physical positions and would necessarily use literal1. If \(R_3(0)\ne0\), the only living origin score is literal1 and must participate. In either case the matched position would be the last retained reverse position, impossible with at least five distinct active labels and only three used. Hence \(p\) is an interior root. The first fixed gate excludes \(p=2t\) for \(p\) interior and \(t\) any other fixed nonunit label. Thus \(u\) cannot be raw. The second fixed gate similarly excludes the numerator of the \(p\) ratio from vanishing, so \(p\) is living as well. These are three distinct living active labels, exhausting the roots of \(R_3\). There is no additional retained \(p\)-position: \(R_3(1-p)=0\) excludes a nonorigin raw active peer; there are at most two living peers and the match has already used both. The other possible raw site, literal2, is removed.

## 4. The next two paid positions contradict the fixed clocks

For brevity use the previous proof's calibrated row
\[
 V=(Y-p)[\beta(Y-p/2)+h(1-p/(2t))].
\]
On the first four comparison positions it is zero. The genuine fourth room gives the exact primitive
\[
 \begin{split}
 VA&=(Y-p)[\beta Y(Y-p)/4+hQ(Y)],\\
 4t(p-2u)Q(X)&=tpu+[(t-p)(p-2u)-pu]X.
 \end{split}
\]
This uses only the original lower states and the matched ratios, as in the [earlier computation](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-four-complete/README.md#2-a-second-matched-quiet-score-is-forced-before-any-further-active-clock).

The next position has \(VA=0\) by strictness. It cannot be an active repeat at \(t,u\): equal-ratio repeats were folded, and a different ratio makes \(VA/h\ne0\) there by the nonzero coefficient \(Y(Y-p)^2/4\). A quiet score off \(p\) likewise has \(VA\ne0\). No new active living label remains. Hence a new raw active label \(a\) must occur, with \(Q(a)=0\) and \(V_a/h_a=(a-p)(1-p/(2t))\ne0\). The affine polynomial \(Q\) is nonzero by \(Q(t)=(t-p)/4\); also \(a\ne0\) since its numerator at zero is \(tpu\ne0\).

The genuine fifth row \(V(AY-YA-A^2)\) has zero pairing with \(z\); thus its complementary coefficient vanishes by the matched fourth defect. Its \(h\)-multiplier of degree at most three then vanishes at the four distinct active labels \(t,u,p,a\) by strictness, so this entire comparison row is zero. On the next retained position strictness reduces it to \((Y-a)VA=0\): only \(a\) has a preceding nonzero \(V\)-read and every preceding \(VA\)-read is zero. This next position exists since at least five distinct active labels exist. It cannot be an unequal repeat at \(t,u\), or a new raw active label (a second root of the nonzero affine \(Q\)); the raw repeats at \(a\) already folded, and there is no further living active label. Thus it is a quiet living score at \(a\), which is consequently fixed. If \(a=1\), it is not a root of \(R_3\) in the forward coordinate because \(t,u,p\) already exhausted its roots. The origin analysis then makes this quiet score literal1, impossible while a further active label is required. Hence \(a\) too is interior.

Now \(Q(a)=0\) contradicts the third fixed gate. This closes the zero-marker branch under \(\lambda=0,\mu\ne0,Bv=0\).

## 5. The three fixed gates

The exact finite products at 113 over the following assignments are \(3,9,8\), respectively:
- \(p-2t\) on 25 ordered distinct pairs, with \(p\) interior;
- \(3p^2-4p(u+t)+6ut\) on 100 ordered distinct triples, with \(p\) interior;
- \(tpu+[(t-p)(p-2u)-pu]a\) on 240 ordered distinct quadruples, with \(p,a\) interior.

The options in each unqualified slot are the five reflected interior roots and 1. The polynomial \(D_5\) is antisymmetric under reflection, has unit leading coefficient at 113, and splits simply there into five distinct roots, none 0 or 1. At any place above 113 of the splitting field, all actual fixed roots are integral by monic normalization and reduce to these five distinct residues. Every actual distinct assignment therefore belongs to the tested census, for every characteristic-zero embedding. No actual tableau coefficient, unrestricted parameter, or unearned denominator is reduced.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
