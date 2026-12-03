# The old \(w\) cardinal must be dark in the three-live arm

In the real F15 plus four-raw construction at literal raw clocks \(a,b,w,1\), the old \(w\) taps that paid the regular [common-\(z\) continuation](../erk12-f15-three-live-common-z) cannot pay order twelve: the matching old \(w\) cardinal must be simultaneously invisible to the first two nonterminal adjoints. This is necessary in the specified attachment, not an impossibility theorem for 19-stage methods or other placements. No positivity of nodes or masses is used.

## 1. Physical hypotheses and marked covariance

Use the original old decoder \(D\) with nine distinct scalar labels, monic \(K_9\), and initial decoder \(D_{11}\) of degree at most five retaining the first five scalar labels, monic \(K_5\). The last four old evaluation rows are \(h,e,z,w\), in that order. The clocks \(a,b,1\) are off all old labels; the raw rows are \(a,b,w,1\) with individually nonzero masses \(\lambda_a,\lambda_b,\lambda_w,\lambda_1\). The degree-eleven-exact scalar rule \(\widehat I\) pools the old and raw \(w\) weights, denoted \(B_w\). Use the physical old-row, raw-actuator and lower-source templates of the [three-live arm](../erk12-f15-three-live-adjoint-nineteen-ten); their properties needed here are as follows.

For a tree \(t\), let \(p_t=D\Phi_t|_{\mathrm{old}}\), of degree at most eight, and \(f_t=\Phi_t|_{\mathrm{raw}}-p_t|_{\mathrm{raw}}\). Denote the old primitive correction on that literal input by \(L_t\). With \(I_Xp=\int_0^X p\), \(I=I_1\), the actual old evaluated unary is \(I_Xp_t-L_t\), interpolated modulo \(K_9\). The actual raw unary differs from this old interpolation by
\[
 f_{[t]}=V(L_t)+N f_t+[X^8]p_t\,K_9|_{\mathrm{raw}}/9 ,
 \qquad V_i(L)=I(\kappa_iL)/\lambda_i ,
\]
where \(N\) is the strictly lower raw block and the \(\kappa_i\) are the four literal degree-three raw cardinals. These identities follow from the two actual row definitions, before any order assumption.

Write \(T=1-X\). Define \(d_j=\lambda T^jN-\lambda T^{j+1}/(j+1)\); the terminal entries vanish, \(d_0=0\), and on the first three raw entries put \(\eta=d_1,\rho=d_2\). For \(j=1,2\), the original rows give
\[
 b^{\mathsf T}T^j A\Phi_t-\frac{b^{\mathsf T}T^{j+1}\Phi_t}{j+1}
       =d_j f_t .
\]
In fact \(\lambda T^j V(L_t)=I(T^j L_t)\) by cardinal interpolation of \(T^j\), and the scalar rule integrates \(T^j I_Xp_t\), \(T^jL_t\) and \(T^{j+1}p_t\) (degrees at most eleven). The continuous terms cancel by integration by parts. The left side uses actual elementary weights with \(T\) expanded in root leaves, on the unary \([t]\) and on \(t\), respectively. For order twelve its value is zero when \(|t|+j+1\leq12\). This uses no exact degree-twelve scalar moment.

Below raw vectors and matrices are restricted to \(a,b,w\). Assume all \(\eta_i,\rho_i\) are live, with the original
\[
 \rho=(2(1-w)/3+\beta(C-w))\eta,\qquad
 \eta K=0,\quad Q=\rho K\ne0,\quad
 K=(K_9(a),K_9(b),0),\quad \beta\ne0 .
\]
The affine factor is applied entry by entry. Assume the original degree-eight lower direction is live and its vector \(v\) has all three components nonzero, \((C-w)v=K\), \(\eta v=\rho v=0\); also \(N_{b,a}\ne0\). The lower primitive plane acts as \(V(L)=[X^8]L\,v\) at these three sites. All evaluated old and raw coordinates are honest through size six, and on safe inputs (every child has size at most five). Thus their safe profiles are nominal, \(p_t=X^{|t|-1}/\prod_{s\ \mathrm{child}}\gamma(s)\) and \(f_t=0\), up to size nine. For size seven, a non-safe input is a unary on a size-six tree. The literal low identities then give \(f_t=-[X^8]p_t\,v\) and \([X^7]p_t=([X^8]K_9+w)[X^8]p_t\). Assume at least one such coefficient \([X^8]p_t\) is nonzero. Finally, require that the actual safe size-seven high residuals \(p_t-D_{11}\Phi_t|_{1:11}\) span \(K_5\mathbb R[X]_{\leq1}\). This is a rank on true inputs, not a scalar-node count; the replay checks this two-dimensional rank and the live degree-eight direction in the regular common-\(z\) control.

## 2. Every original unary of size eight normalizes to its top coefficient

Write \(L_i\) for the high primitive correction from \(K_5X^i\), \(0\leq i\leq3\). Its input is the literal \(p_t-D_{11}\Phi_t|_{1:11}\). The only departures of \(L_i\) from \(\operatorname{rem}_{K_9} I_X(K_5X^i)\) are original causal high taps from earlier horizons in \((h,e,z,w)\).

Under order twelve, the size-eight unaries of safe size-seven inputs force \(\eta V(L_i)=\rho V(L_i)=0\) for \(i=0,1\): the lower contribution is killed, \(p_{t,8}=0\), and \(f_t=0\). The unary of the safe size-eight bush does the same for \(i=2\), whose true quotient after removing the degree-five \(D_{11}\) starts with \(X^2\). The safe size-nine bush has \(p_{t,8}=1\); its size-ten unary paired with \(d_1\) forces \(\eta V(L_3)=0\), using \(\eta K=0\). These are literal inputs at the permitted grades.

A mixed size-seven input with nonzero \(p_{t,8}\) now gives \(\eta Nv=0\) from its literal unary: \(\eta V(L_t)=\eta K=0\) and \(f_t=-p_{t,8}v\). Its independent second read gives
\[
                         \rho V(L_3)=\rho Nv-Q/9 .
\]
The vectors \(v,K,Nv\) lie in \(\ker\eta\), and \(v,K\) are independent by \(\rho K=Q\ne0\). Strictness at the first raw row implies \(Nv=\tau(C-a)v\), where \(\tau=N_{b,a}v_a/((b-a)v_b)\ne0\). In particular \(\rho Nv=\tau Q\ne0\).

For any true size-eight tree \(t\), both adjoints kill \(f_t\), so \(f_t=-s v\). Its true size-nine unary has \(d_2=0\). Use the preceding \(L_3\) identity and the fact that its high source coefficient at \(L_3\) is \(p_{t,8}\). The literal unary formula gives \((p_{t,8}-s)\rho Nv=0\), hence
\[
                             f_t=-p_{t,8}v .
\]
This argument uses neither \(d_3\) nor any information about the degree-twelve scalar error.

## 3. The reflected \(T\) moment forces both reads of the old \(w\) cardinal to vanish

On safe size-seven inputs \(p_{[t],8}=-L_{t,8}\). Their normalized unaries, after subtracting the lower plane, and the true rank in Section 1 give \(V(L_i)=[X^8]L_i\,v\) for \(i=0,1\). Set
\[
 P_\star=K_9/(X-w),\qquad G_\star=I_XP_\star-K_9/9 .
\]
There is no old high tap in this combination: \(P_\star\) vanishes at \(h,e,z\), all possible earlier high donors. For a mixed size-seven input, the two leading coefficients of its high source modulo \(K_5\mathbb R[X]_{\leq1}\) are \(p_{t,8}\) times those of \(P_\star\), by the exact \(p_{t,7}\) formula. Hence \(L_t=p_{t,8} G_\star+\widetilde L\) with \(V(\widetilde L)=\widetilde L_8 v\). Also \([X^8]\operatorname{rem}_{K_9} I_Xp_t=p_{t,8}[X^8]G_\star\). Substitute the normalized size-eight unary and divide by the live \(p_{t,8}\) to obtain the full three-vector identity
\[
                           V(G_\star)=Nv-K/9 .              \tag{1}
\]

Take the original \(\lambda T\) read of (1); the terminal coefficient is zero. Cardinal interpolation gives \(\lambda T V(G_\star)=I(TG_\star)\). By \(\eta v=0\) and degree-ten scalar exactness, respectively, \(\lambda T Nv=\lambda T^2v/2\) and \(\lambda TK=I(TK_9)\). Finally \(I(T I_XP_\star)=I(T^2P_\star)/2\). Thus
\[
 I(T^2P_\star)=\lambda T^2v,\qquad
                            B_w K_9'(w)=\lambda_w v_w .     \tag{2}
\]
For the latter use exact scalar quadrature of degree ten, \(P_\star(a)=v_a,\ P_\star(b)=v_b\), no other old contribution, and \(1-w\ne0\). The two distinct physical \(w\) rows are retained.

The old \(w\) cardinal is \(C_w=P_\star/K_9'(w)\). At \(a,b\), exact degree-eleven integration of \(\kappa_i C_w\) gives \(V_i(C_w)=v_i/K_9'(w)\). At \(w\) it is \(B_w/\lambda_w=v_w/K_9'(w)\) by (2). Hence
\[
                         \eta V(C_w)=\rho V(C_w)=0 .
\]
In particular the regular nonzero-\(\eta V(C_w)\) chart cannot extend to order twelve. This is silence for these high reads, not deletion or a zero individual weight. The read \(V_a(L)/v_a-[X^8]L\) also kills \(C_w\), because \(P_\star\) is monic; the read \(\widehat I(L\prod_{i\in\{a,b,w,1\}}(X-c_i))\) kills it by literal scalar support.

## 4. The dark branch fixes \(\beta\) by an affine equation

Let \(B=1-b,\ S=1-w,\ m_j=I(TX^jK_9)\), and
\[
 M=I(P_\star(X)(X-a)(X-b)(X-1)),\qquad P_0=B^2(B/3-S/2).
\]
From the original \(b\)-column of the two raw adjoints,
\(P=\eta_b/\lambda_b=P_0/(S/3-\beta(S-B))\) under the regular guard \(S-R_b\ne0\), with \(R_b=2S/3+\beta(S-B)\). Before division the equation is \((S-R_b)S M_{w,b}=B^2(B/3-R_b/2)\). Zero denominator also forces \(B=3S/2\), a separate exceptional fibre not treated by the affine solve. Sections 1–3 do not use that division.

The actual integrated scalar cardinals give
\[
 \lambda_bK_9(b)=\frac{m_1-am_0}{(b-a)B},\qquad
 B_w K_9'(w)=-\frac{M}{S(a-w)(b-w)} .
\]
The physical \(\eta v=0,\eta K=0\) and \(\eta_w=-\lambda_w S^2/2\) give \(\lambda_wv_w=-2P(m_1-am_0)/(BS^2(a-w)(b-w))\). Equation (2) therefore reads
\[
                 M\bigl(S/3-\beta(S-B)\bigr)
                   =\frac{2P_0(m_1-am_0)}{BS}.              \tag{3}
\]
The individual-mass, clock and \(\eta_b\) guards give \(m_1-am_0\ne0\), \(P_0=P(S-R_b)\ne0\) and \(B,S\ne0\). Thus \(M\ne0\), and distinctness gives \(S-B\ne0\). In this dark branch \(\beta\) is uniquely fixed by (3); the two original common-\(z\) no-tap equations must be paid independently of the \(w\) tap.

## Replay

Python 3 and python-flint, with the dependencies of the pinned public common-\(z\) construction. Set RK_RESEARCH_DIR to the canonical ai-generated/research if replaying outside that tree.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

The independent literal recursions audit the original unary row identities and both reflected comparison formulas on 1,205 true inputs, 486 of which also carry the second comparison, and all 28 safe size-seven unaries. The reflected \(T\) moment is computed from the original weights, strict raw submatrix and scalar integrals independently of the tree recursions. On the exact order-ten control \(B_wK_9'(w)-\lambda_wv_w\) is positive (about \(3.933\cdot10^{-5}\)); the two \(w\) reads and the \(T\) moment of (1) are separately nonzero. The general exclusion is the exact algebra above; the interval replay tests its physical binding and confirms that the excluded regular branch is nonempty below order twelve.
