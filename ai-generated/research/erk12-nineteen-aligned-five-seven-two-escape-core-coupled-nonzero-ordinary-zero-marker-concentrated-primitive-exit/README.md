# The genuinely coupled zero marker cannot concentrate its cubic multiplier at the first repeat

**Theorem.** Retain the real nineteen-stage aligned full-spread two-escape multiclock core. Suppose \(Bv=hP_1(c)\ne0\), \(\lambda\mu\ne0\), and \(N_1=0\). Let \(a=c_4=c_5\) be the first repeated forward clock. If \(P_1(a)\ne0\), then the actual terminal multiplier \(M_3\) is not a nonzero constant times \((X-a)^m\) for any \(m=1,2,3\). In particular the linear multiplier is impossible. The proof distinguishes simple and multiple poles, and then uses the literal first nine stages; it does not force every other multiplier root to be fixed. This is exact characteristic-zero mathematics with arithmetic replay, not a native Lean certificate. The unrestricted real ERK12 interval remains **19–20**.

## 1. The moment cost at the repeated clock

Use the [original core theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md#3-the-cubic-quadratic-product-and-the-two-possible-adjoint-images), with \(p=P_1,\ R=R_3,\ M=M_3,\ \eta=\lambda/\mu\ne0,\ F(X)=XD_5(X)\). Its actual identities are
\[
 Bv=hp(c),\quad v^2=vR(c)+\eta p(c) w,\quad
 h\odot(v-R(c))=\eta Bw,\quad F(c)-e_{19}=a_d d+vM(c).
\]
We have \(d=d_2e_2\), \(v_4\ne v_5\), \(v_4\ne0\), \(w_4=0\), \(w_5\ne0\), and \(a=2t\), \(t=c_3\ne0\). At the pair \(M(a)=F(a)=0\), so \(a\) is a fixed interior root. The assumption \(p(a)\ne0\) makes \(v_5\ne0\) by the square and \(w_5\ne0\). Thus 4 and 5 both have nonzero ordinary and \(h\)-weights: if one of the two weights were zero at either site then \(Bv=hp(c)\) would force both to vanish, forbidden there.

Let \(H_j=\sum_i h_i v_i^j/(X-c_i)\) and \(H=H_0\). The genuine scalar moment tests give decay at least \(11,8,5\) for \(j=0,1,2\). On active entries the marker is \(F(c_i)=M(c_i)v_i\), since literal2 and terminal19 are \(h\)-silent. Equality of residues and decay give \(FH=MH_1,\ FH_1=MH_2\). In particular \(H_1=G H,\ H_2=G^2H\), where \(G=F/M\). The rational function \(H\) is not zero. Indeed at any clock away from the roots of \(M,p\), \(v=G(c)\) and \(w\) is fixed by the square. Full local \(E_6\) rank then gives at most one active peer. If \(H\) were zero, active clocks would be confined to at most two labels (the only root of \(M\) and a possible root of \(p\)). The true zero scalar moments of \(h,hv,hw\) would force each of their pools at both labels to be zero. On either active fibre the localized \(h\)-row would annihilate the local \(1,d,v,w\) features and hence \(E_6\), contrary to its full local rank.

At \(a\), any active peers have distinct \(v\)-values, since the square fixes \(w\) in terms of \(v\) when \(p(a)\ne0\). Their local rank is at most three because \(d=0\) on those peers. If \(m=1\), \(G\) is regular there. If the \(H\)-pool were zero, the other two residue moments would also vanish and the three-row Vandermonde would force all active weights zero. If only two active peers existed, their mass and first two \(v\)-moments could equal those of the point \(G(a)\) only if \(G(a)\) equalled one of their two distinct values: apply the monic quadratic with those roots to the moments. The other weight would then vanish. Thus at least three active sites occur at \(a\), with a nonzero \(H\)-pool. As \(G\) has polynomial degree five, \(G^2H=O(X^{-5})\) forces at least 15 poles of \(H\), so at least \(15+2=17\) active physical sites.

If \(m=2\) or \(3\), \(G\) has a pole of order \(m-1\) at \(a\). Since \(H_2\) has at most a simple pole, \(H\) vanishes to order at least \(2m-3\) there and \(H_1\) is analytic there. The zero mass and first moment at \(a\), with two distinct actual active values already present, again require at least three active sites. At infinity \(H=O(X^{-(17-2m)})\). Its numerator has at least \(2m-3\) zeros at \(a\), so its denominator has degree at least 14. None of these poles is at \(a\), giving at least \(14+3=17\) active sites.

In either case there are at most 17 active entries because literal2 and terminal19 are silent. Equality shows that every other literal site is active and the only repeated active clock is \(a\), with exactly three active sites there. As \(h_1\ne0\) and \(v_1=w_1=0\), the two row relations give \(p(0)=R(0)=0\). Thus \(p\) is a nonzero multiple of \(X\).

## 2. Transfer the five paid equations without inserting a stage

Normalize \(X=c/t,\ V=v/v_3,\ W=w/(t^2v_3)\) and normalized taps \(A/t\). At physical3,4,5 the triples are
\[
 (1,1,0),\quad (2,-4,0),\quad (2,k,-(k+4)/3),\qquad k\ne0,-4 .
\]
In particular the normalized pure square is \(V^2=V\mathcal R(X)+q(X)W\), where \(\mathcal R(0)=0,\ \mathcal R(1)=1,\ \mathcal R(2)=-4,\ q(X)=-3kX/2\); use actual stage5 and the proportionality of \(q\) to \(p(tX)\).

The first-four normalized paid relations of the [original inlet](../erk12-nineteen-nonneutral-four-three-first-six/README.md#3-a-pure-fifth-grade-accessory-and-the-sixth-row-advance) hold after recovering the singleton-second tap. At a sixth-stage clock \(X=2\) they make the fifth tap zero and restore the affine line of padded earlier rows 4 and 5. Its \(W\)-read is affine in \(V\), and the genuine square on that line has a quadratic with leading coefficient one. Only the actual two previous values can occur; either gives a padded duplicate. This is why the older proof's invariant-accessory premise is not needed here. The other old guards then give \(S=X_6\notin\{0,1,2\}\), \(V_6=f(S),W_6=w_h(S)\) with
\[
 f(X)=X^2(2-X),\qquad w_h(X)=X^2(X-1)(3X-7)/3.
\]
For the fifth paid input \(X^4+(X-1)V/5\), its right side is \((X^5+V(X^2+X-3))/5\). This follows from the true grade-five primitive and its reads at 3–6: subtract the stage-2 scalar contribution into the \(V\)-coefficient; the two actual values at 4 and 5 recover the \(W\)-coefficient; the three distinct nonzero \(V\)-anchors at \(1,2,S\) then determine the quadratic. The replay verifies the same coefficients at the actual rows 5 and 6 with arbitrary \(k\), directly substituting their original taps. None of these relations uses an ordinary weight or a zero head at 5.

The pair at clock 2 can now be replaced **in the paid linear algebra only** by the original \(V=-4\) donor and the affine extrapolation to \(V=0\), with \(W=-4/3\). The change in the two donor columns is invertible because \(k+4\ne0\). Actual columns for all inputs under consideration, including \(W\), are affine on this line. All the following reconstructions are of the original rows with their actual predecessor order. The four-input and fifth compatibility formulas of the [exact raw-seven inlet](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-zero-marker-raw-seven-mixed-inlet/README.md#1-the-actual-fresh-seventh-row) therefore give
\[
 (X_7-S)(X_7-2)\bigl(V_7-f(X_7)\bigr)=0 .
\]
At 2 the actual first-four solution is the same affine padded line, again forbidden by the square; at \(S\) or any other repeated active label outside \(a\) the census already forbids another active site. Hence \(L=X_7\) is a new clock, \(V_7=f(L)\), \(W_7=w_h(L)\). Now the same five-input inverse applies. For a row at 2 using just this old frame, it gives the same padded line. Therefore eighth cannot be at 2. The other old labels cannot recur at eighth or ninth outside \(a\), by the census.

## 3. The actual square and the eighth/ninth compatibility

The normalized \(V\)-profile outside \(a\) is \(N/D\), where
\[
 P(X)=F(X)/(X-a),\qquad N(X)=P(tX)/P(t),\qquad D(X)=(2-X)^{m-1}.
\]
The guard \(P(t)\ne0\) also follows from the true normalized third read. The polynomial \(N-fD\) is divisible by \(X(X-1)\); its quotient is cubic in the replay, including the possible top-degree cancellation when \(m=3\) checked there. Its three roots give every possible ordered pair \(S,L\) (the physical pair is both distinct and nonzero).

Put \(Q=(X-S)(X-L)\). The actual cubic \(\mathcal R\) is \(U_0+kU_1\), where \(U_0=f-4(X-1)Q/Q(2)\) and \(U_1\) is the unique cubic with zero reads at \(1,2\), and values \(3xw_h(x)/(2f(x))\) at \(S,L\). This is direct interpolation of the square at those four original anchors. The original condition \(\mathcal R(0)=0\) fixes \(k=-U_0(0)/U_1(0)\); the denominator is a unit in every checked residue slot.

For the three grade-six inputs \(X^5,X^2V,W\), the corresponding \(W\)-coefficients at clock 2 are obtained by affine extrapolation of the actual 4,5 equations, so they are still \(-1,3,0\). In the old five-input reconstruction let \(D_j(x,v)\) be their base residuals before the free slopes, \(D_+=D_0+D_1\), and \(K\) the common slope coefficient. The [actual commutator and base identities](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-zero-marker-raw-seven-mixed-inlet/README.md#3-a-compensated-commutator-controls-the-ninth-tap) in independent \(x,v\) give
\[
 \begin{aligned}
 W_0(x,v)&=\bigl[-x^3(3x^2-15x+20)+(14-3x^2-3x)v\bigr]/12,\\
 D_+(x,v)&=-x(x-2)^2(v-f(x))/6,\\
 {D_0(x,v)\over D_+(x,v)}
     &= {2x^2+(2-3(S+L))x+3SL\over 2x(x-2)}
                    &&(D_+\ne0).
 \end{aligned}
\]
Here \(\tfrac32D_++D_2=K\). At eighth the actual \(W=W_0\). Its square, after clearing its denominator, gives the polynomial used in the replay:
\[
 E(X)=N(X)^2-N(X)D(X)\mathcal R(X)
             -q(X)D(X)^2W_0(X,N(X)/D(X)).
\]
It has the exact factor \(X^2(X-1)Q\): the three earlier harmonic reads and the divisibility \(X\mid N,\mathcal R,q,W_0(X,N/D)\) at the origin prove it. Its degree is at most ten, and the replay shows the remaining degree-five polynomial \(E_*\) has a unit leading coefficient. The removed physical labels cannot be eighth. Constant gcd with the harmonic quotient and the old factors proves the actual eighth \(y\) is nonharmonic, so \(D_+(y,V_8)\ne0\). The real grade-six equations now imply \(K(y,V_8)\ne0\), and the slope of the combined input \(\tfrac32(X^5+X^2V)+W\) is one.

The exact added-donor coefficient of this last combined equation at ninth, relative to the base and the driver rebate, is \(\tfrac54(y-x)(y-2)(V_8-f(y))\), where \(x=X_9\). This is the actual eighth input, not an assumed ninth row: \(W_8=W_0(y,V_8)\) because eighth is based on the old frame only. Since the clocks are different, the ninth tap to eighth is zero. If \(x=2\), the old inverse yields the affine padded line; as before its square allows no third row. Thus \(x\ne2\), and it is distinct from every earlier active clock outside \(a\). It gives another root of \(E_*\). It is nonharmonic by the same gcd, and the common slopes force equality of the displayed \(D_0/D_+\) at \(y,x\). Dividing the exact cross-product by the actual nonzero \(x-y\) yields
\[
   ((3(S+L)-6)y-3SL)x=3SL(y-2).
\]
Write \(T(y)=(3(S+L)-6)y-3SL,\ U(y)=3SL(y-2)\). If \(E_*(x)=E_*(y)=0\) then \(y\) must also annul \(\sum_{i=0}^5 [X^i]E_*\, U(y)^i T(y)^{5-i}\), without any division by \(T\). The replay's constant gcd contradicts this at every residue slot.

## 4. Exact coverage at 1609

The five original interior roots split simply; the factor at \(a\), normalization by \(t,P(t)\), and monic divisions are legal before reduction. The harmonic quotient retains its full cubic degree and simple roots, disjoint from all required old factors and denominators. At a place of a common algebraic extension above 1609, actual \(S,L\) are integral by the unit leader, and reduce to two distinct eligible roots. Each of the 90 ordered residue slots is included (30 for each \(m\)). The denominators in \(U_1,\mathcal R,q\) are units there. The degree-five residual \(E_*\) retains full degree, so either actual receiver is integral after extending the place again; its root cannot evade the constant gcd by a nonintegral reduction or a collision. No unknown tap is reduced. This proves the scoped exclusion.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
