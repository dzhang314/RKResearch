# Eight high labels in the genuine mixed size-five F13 chart

This closes eight nonzero high labels for the [regular full-mark genuine rank-one size-five mixed chart](../erk10-fifteen-f13-genuine-mixed-opening/README.md) at width fifteen over \(\mathbb F_{13}\). Five opening rows are regular, ten high rows are pure through derivative size four, old scores are supported only at the origin, and the endpoint \(x=1\) is unique and last in forward order. Arbitrary zero physical and pooled scores and any legal old contacts are allowed. Split single-evaluation tilts, other opening shapes, and an unrestricted F13 stage lower bound are not included. There is no positive tableau or integral lift.

The [preceding causal projection](../erk10-fifteen-f13-mixed-projected-terminal/README.md) closes pure \(D_3\) at these saturated dimensions over any paid field. Below both remaining \(D_4\) cases with leaking \(D_3\) close over F13. The blind replay and the resulting lower claim require **no early-forward-dirt chronology**.

## Actual grades and cofactor modes

Use \(B\) for the literal strict forward high block, \(K=B^T\) with indices switched to reverse chronology, \(Y=I-C\), \(y=1-x\), and \(Z\) for the space of **raw** (unweighted) zero group sums. The five nominal observers and the [actual dual receipts](../erk10-five-opening-rank-one-size-five/README.md) give \(\dim D_4=3\), \(\dim V=2\), and \(\boldsymbol\delta,C\boldsymbol\delta\in V\). The no-\(\sqrt6\) rank-two exit holds in F13. At saturation \(K\boldsymbol w=Y\boldsymbol w\), hence \(W_1\ne0\) by the endpoint requirement. Moreover \(\dim D_2=1,\dim D_3=2\), whether \(D_3\) is pure or not: \(D_2\) contains the nonzero quadratic defect, and equality of either successive dimension would give a \(K,Y\)-invariant subspace containing it. Since it is in \(D_4\), the first positive probe and \(Y\)-invariance make it silent, contrary to the causal plateau.

There are 42 anchored scalar quadratures; one with \(W_1=0\) is ineligible. The independent arithmetic constructs every anchored mesh over F13, solves its Vandermonde weights and checks all ten moments. The remaining 41 meshes have at most two zero ordinary masses. Write \(H(X)=\prod_x(X-x)\) on the eight high labels, \(W_x=\sum_{i:x_i=x}w_i\), and
\[
  \gamma_x=\frac{x-1}{xH'(x)}.
\]
All actual defects vanish at the unique first reverse endpoint. Positive probes through degrees seven, six, and five show respectively: \(D_2\subset Z\); \(D_3\) pools on \(\langle\boldsymbol\gamma\rangle\); \(D_4\) pools in \(\langle\boldsymbol\gamma,\boldsymbol y\odot\boldsymbol\gamma\rangle\). Every ordinary \(\gamma_x\ne0\).

### One direction pooled in \(D_4\)

If \(D_3\) leaks and the \(D_4\) pool is one-dimensional, it is the same \(\boldsymbol\gamma\) line, and \(Z\subset D_4\) by dimension. The two dual dirt columns are constant on each clock. Their six nominal probes give \(W_x\delta_x=(A+B_0x)/H'(x)\). Their \(D_4\) pairings give \(\sum_x\gamma_x\delta_x=\sum_x x\gamma_x\delta_x=0\). If the numerator vanishes identically, dirt is supported on at most two zero masses; the last two probes kill them. Otherwise enumerate its 14 projective possibilities. At a zero weight allow its independent dirt value whenever the numerator vanishes there. Exactly two possibilities survive the two leaked cofactor pairings, both on meshes with no zero high weights. Their true square-dirt moments at orders nine and ten are \((7,7)\) and \((9,9)\), both contradictions.

### Two directions pooled in \(D_4\)

Now \(D_4\cap Z\) has rank one. The constant per-label subspace of \(V\) is computed from five nominal rows and the two cofactor rows. Exact arithmetic checks rank seven on eight columns and a null generator \(\boldsymbol\lambda\) with **all ordinary entries nonzero** on all 41 meshes. One admissible mesh has \(\lambda_1=0\); nothing divides by it. Both \(\boldsymbol\delta,C\boldsymbol\delta\) cannot be constant per label, because this constant line is not a \(C\)-eigenspace. Their restrictions to \(Z\) have joint rank at most one. Two different labels of variation would give rank two by using their distinct eigenvalues and a difference vector within each label. Thus the only variation is at one ordinary \(h\). Now \((C-hI)\boldsymbol\delta\) is constant per label, is in \(V\), and vanishes at \(h\); the nonzero \(\lambda_h\) forces that vector to be zero. The whole dirt is supported at \(h\), with at least two values there.

Consequently \(D_2=D_3\cap Z=D_4\cap Z=Z\cap\boldsymbol\delta^\perp\). Here \(D_2\) is a line, and \(D_3,D_4\) are precisely the preimages of the pool line/plane cut by \(\boldsymbol\delta^\perp\).

## The only updated physical row is late

Use the earlier causal projection: take actual unweighted chronological old-tap sums by label, correct the coarse \(h\)-column by \(-\alpha B\boldsymbol\delta\), and use the affine intercept of the two reference rows at \(h\). Specifically, let \(i_1\) be the first \(h\) row with dirt \(d_1\) and \(i_2\) the first differently valued one. If \(d_1=0\), use \(\alpha=0\) and anchor at \(i_1\). Otherwise use \(\alpha=1/d_1\) and anchor at \(i_2\); then all adjusted \(h\)-taps vanish up through \(i_2\), since their strictly earlier h columns all have value \(d_1\). At other labels use an actual first row. The correction preserves the first four weighted transpose moments; their true defects and their nominal parts all annihilate \(\boldsymbol\delta\).

Any within-label affine dependence annihilating the dirt is now in \(D_2\), not just \(D_3\). Hence \(K D_2\subset D_3\) gives a projected row difference along \(\boldsymbol\gamma\) alone. The affine dirty slopes vanish in weighted sums by the zero weighted-dirt moment. With eight labels and ten physical rows, either \(h\) and another label are pairs or \(h\) is a triple. There is just one possible updated physical row \(r\): the second copy of the clean pair or the third nonreference copy of the dirty triple. Let its label be \(u\), \(a=y_u\), and its actual update be \(t\boldsymbol\gamma\), with weighted value \(\theta=w_rt\). The \(k=1\) column at the last nonzero-pool ordinary representative, where grade two is pure, forces \(\theta\ne0\). Thus \(w_r,t\ne0\).

The row \(r\) is after every ordinary representative anchor and is the last **scored physical** ordinary row.

* For a clean pair, both rows of the difference have all coordinates at a not-yet-available ordinary anchor equal to zero. This is impossible for a nonzero multiple of \(\boldsymbol\gamma\).
* For a dirty triple with \(d_1\ne0\), a nonreference row before \(i_2\) has dirt \(d_1\), and its adjusted \(h\)-coordinate and that of \(i_1\) are both zero. Hence its update would be zero. Thus \(r>i_2\). If \(d_1=0\) and \(r<i_2\), its dirt is also zero and it compares only with the first reference row. In either case the actual nonzero correction implies that every ordinary anchor is before \(r\).
* A dirty pair has at most one scored copy, which must be its zero-valued copy and its anchor: use the true first and second weighted-dirt equations. If a changed dirty triple reference lies after \(r\), that reference is the only nonzero dirt value and thus has score zero. Therefore there is no scored ordinary row after \(r\).

## The 28 terminal choices

Write \(z,x,q\) for the last three *nonzero-pool* ordinary representatives, in reverse order, with reflected ordinates \(b,c,d\). These exist by scalar rank. The strict projected \(M\) must satisfy
\[
 \sum_j W_j y_j^k M_{j,s}
 = W_s y_s^{k+1}/(k+1)+\gamma_s(T_k+[k=3]y_s L),
       \qquad k=1,2,3 .
\]
Here \(T_1=-a\theta\), \(T_2=\eta_3-a^2\theta\) with the actual grade-three pool coefficient \(\eta_3\), and \(T_3,L\) include the actual fourth leak. Put \(R_s=W_s/\gamma_s\) at ordinary sites, never dividing by \(W_s\). The last nonzero-pool column fixes \(T_1=-R_z b^2/2,\ T_2=-R_z b^3/3,\ T_3+bL=-R_z b^4/4\). The next column's positive moments must lie in the one-node span at \(b\), fixing \(L\) and giving one scalar condition. The third column imposes the degree-three recurrence on the two nodes \(b,c\), giving one more condition. Exactly 28 reflected triples and prescribed slopes \(L\) survive. Testing later-node spans at all remaining ordinary representative columns (including zero masses) leaves 690 representative orders. The evaluator has a direct zero-, one-, two-, or at least three-node check, with no weights divided out.

## Unique actual low vectors and linear physical replay

Set \(\boldsymbol u=K(Y\boldsymbol w)-Y^2\boldsymbol w/2\), \(\boldsymbol v=K\boldsymbol u\). The vector \(\boldsymbol u\) spans the line \(Z\cap\boldsymbol\delta^\perp\), supported solely at the update label \(u\) in both multiplicity shapes. At the first live ordinary reverse row \(r\), \(u_r=-a^2w_r/2\ne0\) and \(v_r=0\). Thus \(\boldsymbol u\) is fixed. Its raw pooling against the adjusted coarse rows annihilates both reference reads; the sole correction is \(u_rt\boldsymbol\gamma\). Therefore
\[
  \operatorname{pool}(\boldsymbol v)=\xi\boldsymbol\gamma,\quad
  \xi=-a^2\theta/2=-aR_z b^2/4\ne0 .
\]
There is a unique \(\boldsymbol v\) with this pool, \(\boldsymbol\delta^T\boldsymbol v=0\) and \(v_r=0\): before the last condition the difference space is exactly the line of \(\boldsymbol u\), where \(u_r\ne0\). Thus \(D_3=\langle\boldsymbol u,\boldsymbol v\rangle\) and \(D_4=\langle\boldsymbol u,\boldsymbol v,Y\boldsymbol v\rangle\).

Let \(b_0\) be the reflected ordinate of the first actual nonzero \(v_i\). Before that row, \(\boldsymbol u=-aY\boldsymbol w/2\) on the entire prefix by strict induction. If \(v_i=0\) there, the preceding equality gives \(K(Y\boldsymbol w)_i=0\), hence \(u_i=-y_i^2w_i/2\). If nonzero this can only have \(y_i=a\); if zero the same claimed identity holds since \(y_i=0\) or \(w_i=0\). This includes any unscored rows. At the first nonzero \(v_i\), the preceding positive weighted inputs remain at \(a\). With \(m=K(Y\boldsymbol w)_i\) one has \(2(m-u_i)=b_0^2w_i,\ 2v_i=-am\) and \(K(Y^k\boldsymbol w)_i=a^{k-1}m\) for \(k=2,3\). The first \(\boldsymbol u\) coefficient of each defect is fixed at \(r\), where all preceding positive weighted inputs vanish. Using the cleared identities in the Lean calibration file, with \((b_0-a)u_i=0\), gives
\[
\begin{split}
 K(Y^2\boldsymbol w)-Y^3\boldsymbol w/3&=(2a/3)\boldsymbol u+\beta\boldsymbol v,
              &\beta&=-2+4b_0/(3a),\\
 K(Y^3\boldsymbol w)-Y^4\boldsymbol w/4&=(a^2/2)\boldsymbol u+(j_0+j_1Y)\boldsymbol v,
              & j_0+j_1b_0&=b_0^2/a-2a.
\end{split}
\]
Also \(K\boldsymbol v=f(Y-b_0)\boldsymbol v\) for a common scalar \(f\): this is in \(D_4\), and causality makes it zero at \(r\) (killing its \(\boldsymbol u\) coefficient) and at the first nonzero \(\boldsymbol v\) row (fixing its affine root).

The actual third leak is \(\eta_3=\beta\xi\), so \(T_2=\beta\xi-a^2\theta=(2b_0/3)T_1\). Comparison with the projected terminal gives \(b_0=b\). The projected fourth slope is \(L=\xi j_1\), so the above relation fixes \(j_0\) and \(j_1\) exactly. All six physical reads are now paid up to only the one common scalar \(f\). The replay uses the literal columns \(\boldsymbol w,Y\boldsymbol w,Y^2\boldsymbol w,Y^3\boldsymbol w,\boldsymbol u,\boldsymbol v\). A zero-weight position has true zero nominal coordinates but still retains both raw defect coordinates. Each strict reverse row is solved as a finite affine linear system in its own actual taps and a shared \(f\); intersect all permitted \(f\) values exactly.

### Coverage of physical choices

For each representative order, choose all ordinary \(h,u\), put the update copy after all ordinary anchors and before endpoint, and insert the extra dirt reference in every gap. Normalize the first nonzero dirt coordinate at the references to 1. If the extra reference is before the h anchor, the first dirt is nonzero, and the anchor is the first changed value. If it is after the anchor, the first value is zero, and the extra is the first changed value. In a dirty triple with the extra reference after \(r\), the update value is zero (otherwise the changed reference would be \(r\)); the nonzero-first alternative has already forced \(r>i_2\). These rules cover every chronological arrangement proved above.

The pair allows the one zero-valued scored row or two true zeros dictated by the first two dirt moments. Test all nonzero update scores. The triple tests all actual dirt values and each nonzero update score; its other two scores are solved from total mass and linear dirt balance and must satisfy the exact square balance. No score is divided by. All discarded candidates fail a necessary condition, not an assumed normalization of a live stage.

The **blind** replay tests **4,132,512** pair-and-pair score/dirt choices and **3,504,078** triple choices after all necessary guards. None passes the six actual reads. Every first obstruction is at reverse physical row five or six (one-based). The optional earlier forward determinant leaves 294,885 choices; all fail at reverse row five. The conclusion does not need that optional test.

## Replay and native scope

    sha256sum -c sources.sha256
    python3 -B eight.py | diff -u exact.log -
    bin=$(mktemp)
    g++ -O3 -std=c++17 decoder.cpp -o "$bin"
    python3 -B make-input.py | "$bin" | diff -u decoder.log -
    python3 -B make-input.py | "$bin" --no-front | diff -u decoder-no-front.log -
    rm -f "$bin"
    lean --threads=1 ERK10MixedEightCalibration.lean

The portable Lean module proves generic fraction-cleared first-\(\boldsymbol v\) calibration and projected offset identities on all four releases. The actual graded/chronological bridge and complete finite modular replay above are mathematical and computational, not a kernel-native global order floor.
