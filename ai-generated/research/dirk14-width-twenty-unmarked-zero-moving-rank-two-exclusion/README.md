# The entire rank-two zero-moving three-mask case is impossible

**Theorem.** No original real ordinary DIRK tableau with twenty physical stages and order at least fourteen has genuine \((e_6,e_7,e_{11})=(13,14,20)\), three nonzero quadratic-defect classes, \(f_4=4\), zero ordinary moving coupling and \(k=\dim U_r=2\). The proof permits actual simple and multiple denominator roots, the possible formal head at a simple pole, zero diagonals, and arbitrary signed or zero raw weights.

Keep the notation and exact inputs of the [cubic locality proof](../dirk14-width-twenty-unmarked-zero-moving-cubic-locality-low-rank/README.md). In particular \(U\) is the sum of the two literal equal-clock, equal-head summation kernels: the exterior zero-reflected-clock pair and the first proper pair at \(y=u\ne0\). The true \(D_3\) spans the latter. At a varying pole the first proper pair can share its numerical clock with another head; there are still only two distinct genuine head values at any such fibre. All other varying fibres have two distinct rows, and all masks are singleton. No assertion of a physical fold is needed.

## 1. Account for constant and formal-simple poles differently

The effective sample labels and nonzero coefficients \(\theta_\xi\) are those of cubic locality. Write \(c_0\) for the number of constant poles and \(s_0\) for the number of varying simple poles with one actual head equal to \(P_*(\rho)/S_*(\rho)\), called formal-simple here. They are disjoint, and \(h_0=c_0+s_0\le2\): each consumes a nonterminal local dimension or supplies a literal weighted clean axis (the preceding proof), and we have exactly one nonterminal local dimension and at most one weighted clean axis. Even a three-row varying fibre with a repeated head is accounted for: it consumes the proper pair dimension, and whether it is formal-simple is determined by its **two distinct actual head values**, not its number of physical rows.

For \(d=u_0+\eta Q(c)\in M_j\), \(j=4,5\), use \(Q\in\mathcal P_{j-1-k}\). Let \(Z\) interpolate the actual samples \(\sum_{\rm ext,\xi}d_iw_i^2/\theta_\xi\) at the \(n=17-k-\delta\) effective labels. The numerical vector \(w^2\) has grade eight. Testing \(w^2c^\ell\) for \(0\le\ell\le5-j\) gives
\[
                     \deg Z\le 10-k-\delta+j .
\]
Local \(U\) kills \(w^2\) on each group (where there are at most two heads, or on a mask where \(w=0\)), so \(Z\) is a linear function of \(Q\), not of the choice of \(U\) component. At each off-pole exterior clock \(S_*Z=P_*^2Q\). With \(V_{\mathrm{off}}\) the product over the \(17-k-\delta-s_p\) genuine off-pole clocks, where \(s_p=\delta-c_0\) is the number of all varying poles, this is the exact polynomial identity
\[
       S_*Z-P_*^2Q=V_{\mathrm{off}}W_j,\qquad
                  \deg W_j\le j-4-c_0 .
\]
A constant pole is **not** a sample of \(Z\), and does **not** pay a root of the kernel polynomial below. Its effect is only the degree drop on \(W_j\), because that pole was removed from the barycentric sample set. Each formal-simple varying pole is an actual sample and pays a root of \(W_j\). Indeed the two genuine group offsets \(\alpha_1,\alpha_2\) from the formal value have pooled first moment zero and squared moment \(-(\theta_\rho S_*(\rho))\alpha_1\alpha_2\). Therefore at that pole, or at any simple varying pole with two heads,
\[
        (S_*Z-P_*^2Q)(\rho)
                  =-S_*(\rho)^2\alpha_1\alpha_2 Q(\rho).
\]
The formula uses sums on equal-head groups, remaining valid at the one possible repeated group. At a formal-simple pole one offset is zero and \(V_{\mathrm{off}}(\rho)\ne0\), as required.

In the kernel \(W_j=0\), coprimality gives \(Q=S_*T,\ Z=P_*^2T\), with \(\deg T\le j-4-k+\delta\) from the actual \(Z\) cap. Every other varying pole pays a genuine root of \(T\). At a simple one neither offset is zero and the displayed identity forces \(Q(\rho)=0\), with \(S_*(\rho)\ne0\). At a varying multiple one \(Q(\rho)=0\) because \(S_*(\rho)=0\); the local \(U\) already kills \(w^2\), giving \(Z(\rho)=0\) and \(P_*(\rho)\ne0\). This includes a repeated two-head fibre. Thus the number of distinct earned kernel roots is exactly the \(\delta-h_0\) constraining varying sites; *neither* of the two other pole types is used as a kernel root.

## 2. Both surviving maps have the same moving-line and affine-plane bounds

At the true second distinct weighted proper reflected clock, \(ND_3\) is nonzero while every element of \(U\) is zero there. To re-earn this without a nonzero-coupling premise, before this event every contributing weighted \(Yb\) input has the earlier proper clock \(u\). By \(D_2=0\), the earlier entries of \(D_3\) are \(b_i u^3/6\) on \(u\) and zero otherwise. At the second clock \(v\), \(D_3=0\) since it is supported on the prior proper pair. Subtracting \(v\) times the true linear-weighted primitive from its quadratic counterpart yields
\[
              t u(u-v)=-b_i v^3/6 ,
\]
where \(t\) is the actual aggregate weighted tap from clock \(u\). The right side is nonzero and \((ND_3)_i=t u^3/6\ne0\). This is the local arithmetic of the [original two-event calculation](../dirk14-width-twenty-unmarked-three-masks-rank-two-two-reflected-repeats/README.md#1-a-first-and-second-proper-weighted-event-in-the-original-reflected-data), re-earned in the present chart; the paper's nonzero moving ingress is not assumed. Distinct proper weighted events exist by exact scalar moments (a positive integral of \(x(x-u)^2\) otherwise vanishes).

Also \(U\subset M_4\), since \(D_3\in M_4\) and the actual \(bw\in M_4\cap U\) has nonzero \(s\) component. Thus \(\rho=ND_3\in M_4\) is an actual nonzero moving row. The degree ledger of §1 gives three mutually exclusive cases.

* **\(h_0=0\).** For both \(j=4,5\), the kernel is trivial: all \(\delta\) varying poles constrain \(T\) of degree at most \(\delta-2,\delta-1\), respectively. The maps \(Q\mapsto W_j\) are injective, with \(\deg W_4\le0,\ \deg W_5\le1\). So the actual moving dimensions are at most one and two. In this case the actual nonzero motion \(\rho\) has a nonzero constant \(W_4\); no silent pole is required here.
* **\(h_0=1\).** \(W_4=0\): a constant pole makes its degree negative, or a formal-simple varying pole gives a root of a constant. Then \(\delta-1\) genuine kernel roots kill \(T\) of degree at most \(\delta-2\). This contradicts the actual \(\rho\notin U\).
* **\(h_0=2\).** For \(j=4,5\), both \(W_j=0\): each constant subtracts one from the degree cap \(j-4\) and there are \(s_0=2-c_0\) distinct formal-simple roots, more than the remaining degree whenever nonnegative. The \(\delta-2\) constraining roots make \(T\) divisible by their monic product. The caps \(\delta-2,\delta-1\) leave one and two dimensions. Thus two silent sites are needed on the surviving **residual-zero** route for \(W_4\), not on the injection route when \(h_0=0\).

In each remaining route \(M_4=U+\mathbb R\rho\). The true advance \(Y\rho\in M_5\) is independent of \(\rho\) modulo \(U\): the nonzero degree-at-most-one \(Q\) underlying \(\rho\) cannot, after multiplication by \(Y-\lambda\), vanish at every one of the \(n\ge12\) actual effective labels where \(\eta\) has a nonzero local quotient. Thus, now using **actual** movement for the lower dimensions,
\[
                        M_5=U+\rho\mathcal P_1(Y).
\]

## 3. Causal scalar projection and the third physical pivot

Delete the earlier reflected coordinate of each of the two literal equal-clock pairs *in the signed projection only*, and add its entry to its later partner. Let \(\pi\) be this projection, \(E\) the zero reinsertion and \(Q_0=I-E\pi\). The map \(Q_0\) lands in \(U\), and all maps commute with the appropriate diagonal clock. The projected \(B=\pi N E\) is lower triangular: an earlier eliminated output only feeds its later partner with the same clock. Put \(X=\pi Y E\), \(v=\pi b\), \(h=\pi\rho\). The full raw sum preserves the exact scalar moments, \(h,Xh\) are independent by §2, and all **retained** scalar weights at non-Gaussian clocks are zero: their original full local ordinary covector is in \(U\) by zero moving coupling. In particular no scalar weight at reflected clock zero survives. Allow any number of head-only rows; none is used as a scalar witness.

Write \(JP(x)=\int_0^x P(t)\,dt\). For \(\deg P\le4\), the original scalar primitive error \(N[bP(Y)]-b JP(Y)\) is in \(M_5\). Projection adds only \(-\pi NQ_0[bP(Y)]\), in \(\pi M_5\) because \(U\subset M_4\). Thus every full projected error is \(h\mathcal P_1(X)\).

For anchored \(P\) with \(P(0)=0,\ \deg P\le3\), the **refunded commutator** \(([B,X]+B^2)[vP(X)]\) also belongs to \(h\mathcal P_1(X)\). The original expression \(([N,Y]+N^2)[bP(Y)]\) belongs to \(M_5\) by the scalar identity \([J,x]+J^2=0\) and the true primitive, clock and transpose advances. Write \(Q_0[bP(Y)]\in\mathbb R D_3\): its terminal-pair component is zero because the input at reflected clock zero is zero. The first correction consists of applying \(-\pi([N,Y]+N^2)\) to this removed piece. Since \(D_3\) has one clock, \(ND_3\in M_4\), \(YND_3,N^2D_3\in M_5\); all its correction terms fit. The remaining correction \(-\pi NQ_0 N E[vP(X)]\) is in the same band since \(NU\subset M_5\). This proves the exact commutator budget without assuming \(N^2 U\subset M_5\) for unanchored input.

Let \(z_1,z_2,z_3\) be the first three distinct nonzero retained scalar-weighted clocks in reflected physical order; they exist by exact Gauss pools. Use the first actual weighted row at each of these clocks. Before its first witness all earlier nonzero inputs use the prior proper numerical labels, and there is no weighted origin. The head at the first witness must be nonzero: if it were zero, the anchored \(P=x\) commutator would have zero value there, forcing the diagonal square times the nonzero current scalar input to vanish (the \([B,X]\) part has zero diagonal). The resulting zero diagonal makes the primitive of \(x\) at that witness nonzero with no numerical output or head error, impossible. At the second witness use \(x(x-z_1)\) in the same commutator for a hypothetical zero head; the primitive of \(x(x-z_1)^2\) is nonzero at \(z_2\) (it is an oriented integral of the square multiplied by \(x\), and \(z_2\ne0\)). This similarly proves the second head nonzero. The true commutator on \(x(x-z_1)(x-z_2)\) then vanishes at the first two literal witnesses, because its causal input vanishes through them. Their two nonzero heads at distinct clocks force the affine multiplier zero. At the third witness, the input has zero strict prefix and nonzero scalar current value. The actual third projected diagonal is therefore zero.

Finally consider polynomials \(P\) of degree at most four with \(P(z_1)=P(z_2)=0\), and additionally impose zero slope on their affine primitive error multiplier from above. These are at most three homogeneous linear conditions on a five-dimensional input space, leaving at least two dimensions. For all such \(P\) the numerical output is zero at the first three literal witnesses: the first two are zero on all earlier weighted inputs and at their current weight, and the third is explicit. Thus the three primitive evaluations, multiplied by the individual nonzero scalar weights, vary in only the one-dimensional span of the three head values. There is a nonzero \(P\) in this family with all three primitive evaluations zero. Then \(JP\) has a root at zero, double roots at the first two distinct proper clocks (as \(P(z_1)=P(z_2)=0\)), and a root at the third. This is six roots with multiplicities for the nonzero polynomial \(JP\) of degree at most five. Contradiction.

This uses the quotient only for necessary scalar identities; it neither constructs a lower-width tableau nor proves a general width-twenty exclusion.

## Replay

Both modes check the separate constant/formal-simple rank budgets, the true two-weighted-event extraction, causal commutator compensation and the terminating primitive degree count. The structural result is the written argument with the pinned original stage identities.
