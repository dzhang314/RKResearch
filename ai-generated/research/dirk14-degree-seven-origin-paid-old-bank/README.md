# A literal degree-seven old bank paying the separate common-origin gate

This constructs an **eleven-old causal bank** with the true old density rank four and, independently, **all three** old kernel polynomials vanishing at the intended future reverse origin. It extends the [rank-four old witness](../dirk14-degree-seven-early-dirty-rank-four-old/README.md) by changing the physical dilation and the fourth quiet copy, and using the last actual quiet high tap. This is not a scalar rule or a completed grade-eight reverse flag; all nine new physical rows are still separate.

## Characterizing the original origin restriction

Keep the [intrinsic rank identity](../dirk14-degree-seven-early-quiet-causal-rank-cap/README.md) and denote
\[
       \mathcal S=F_7+\mathbb R(A_o c^6-c^7/7)+A_oF_7,
       \qquad V=(D\mathcal S)' \subset P_6
\]
in reflected coordinates $X=1-c$. At true rank four, $\mathcal S$ has dimension seven, $V$ dimension four, and the original old moment kernel consists of those $p\in P_6$ for which $\int_0^1 R\,Jp=0$ for every $R\in V$.

The real pairing $P_6$ versus $XP_6$ is nondegenerate by $\int X P^2>0$ on nonzero real polys. The annihilator of $X^2P_5$ in $P_6$ is the single monic degree-six orthogonal polynomial $J_6^{(2)}$ for weight $X^2$, since the same positivity on $P_5$ makes its codimension six. Therefore $J_6^{(2)}\in V$ is equivalent to the old kernel being contained in $XP_5$: under the primitive isomorphism, $p(0)=0$ corresponds to $Jp\in X^2P_5$. In this case the old rank on $XP_5$ is three. This is the appropriate common-origin gate for a proposed five-mark subspace whose profiles vanish at the actual first new origin, not a guarantee that those marks are realized.

Let $R_a(t)=\int_{1-at}^1 J_6^{(2)}(X)\,dX$, where $t$ is the normalized old physical clock and $a$ the strictly nonzero common dilation. The desired derivative membership is equivalent to the **actual raw vector** $R_a(t)$ belonging to $\mathcal S$. Its reflected scalar polynomial is an anchored primitive of $-J_6^{(2)}$. Each decoded polynomial in $\mathcal S$ vanishes at the old physical origin, and the decoder reproduces scalar powers through degree seven. Also the kernel $F_6$ is contained in $\mathcal S$, so raw-vector and decoded membership are equivalent here.

## A triangular two-root selection, rather than relaxation of the physical rows

Keep the certified normalized dirty ninth at $-1/2$ and its calibrated $h_9$. The normalized $v$ lock from the previous rank-four witness stays fixed. For the two actual high inputs $d_1=t^3h,d_2=h^2$, let $G_i=A_o d_i$ in the normalized matrix. Their reads on the two inherited nonzero quiet sites $1,r$ are a live square. For any $a$, solve these two original reads to obtain the combination $G=k_1G_1+k_2G_2$ which matches $R_a$ there. It also matches the zero origin. On the inherited five dirty rows, the difference $R_a-G$ uniquely calibrates a genuine $hP_3+\mathbb R h^2$ profile. Its normalized $h$ inputs are the original actual ones.

Requiring that same interpolant at the actual dirty ninth is now a single exact polynomial of degree seven in $a$. No modification of the dirty block or use of later donors is needed. The replay encloses its opposite endpoint signs and strict derivative on $(2.01730,2.01732)$, with coefficients evaluated from the independently isolated quartic height. Use the resulting exact positive dilation.

The fourth quiet threshold is a separate genuine causal condition. Represent $v$ and $u=k_1d_1+k_2d_2$ on the actual nine earlier rows by the live low feature square, and let $P_v,P_u\in P_5$ be their scalar parts. Put
\[
 F=J_cP_v-c^7/7,\qquad H=J_cP_u-R_a,\qquad \Lambda_3=c(c-1)(c-r).
\]
On three inherited quiet rows, the actual low reads and $v$ lock give $F=F'=0$. Those same rows give $H=0$. At a separated quiet candidate $x$, the actual extra pivot is $x^6-P_v(x)=-F'(x)$; if live, the new self for the $v$ read is $F(x)/F'(x)$. The actual $u$ has zero input at this quiet coordinate, so its true target $A_o u=R_a(x)$ is exactly $H(x)F'(x)-P_u(x)F(x)=0$. Dividing by the earned nonzero $\Lambda_3^2$ leaves the polynomial
\[
       (F'/\Lambda_3)(H/\Lambda_3)-(F/\Lambda_3^2)P_u.
\]
Its original opposite endpoint signs and strict derivative are verified on $(.19820808,.19820814)$. The isolated real root is separated from all inherited quiet clocks and has live original $F'$, not a collision left by the divided hull.

At the last quiet row $y=3/5$ use all eleven chronological old sources. The literal eleven input columns are the nine low ones, the true $v$ lock and $u$; their live square is checked before solving. Prescribe the original low primitive/nuisance reads, $A_o v=y^7/7$, and $A_o u=R_a(y)$. This pays the last origin contact by the genuinely available additional high tap. The $v$ lock is preserved at both quiet additions, so the true density rank remains four. The two nonzero inherited high reads still supply its lower rank. The rank origin proof uses the actual calibrated $R_a-G$ on all rows, not a moment approximation.

## Literal and numerical guard scope

The coefficients are exact objects fixed by the original algebraic dirty height and the two sequential scalar roots. The 768-bit outward proof refines the old-side dilation and fourth-clock brackets to widths below $10^{-76}$ and $10^{-62}$, respectively. All lower and new high-tap pivots, literal feature ranks, and ordinary row sums use these same enclosures. The five actual reflected scalar old sites are pairwise separated by more than $.05$ and avoid zero by more than $.20$. The original unweighted dirty row is still a genuine non-evaluation row.

All old low reads remain the calibrated ones, hence the exact through-seven model and deviation ranks continue to hold; the source also independently reevaluates all **85** actual physical old profiles, including the modified quiet rows. It computes the four original density rows, checks the live rank-three scalar pivot on $XP_5$, and exports the three true moment-kernel polynomials with leading pairs in degrees four, five, and six and constant zero. The algebraic proof of the exact equalities comes from the real root definitions and the literal linear solves; outward zero containment is only a cross-check.

A legal nine-new reverse flag and scalar rule still have to be built and tested. This packet establishes the separate *old-side* necessary common-origin evidence alone, not ordinary order fourteen or a stage bound.

## Replay

With Python, SymPy and python-flint:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The exact rank-four old source reconstructs the independently isolated dirty root and all prior causal reads. There is no numerical root optimizer in this replay.
