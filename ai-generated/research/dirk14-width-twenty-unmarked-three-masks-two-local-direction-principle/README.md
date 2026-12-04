# Two local adjoint directions suffice for the original fourth-pivot contradiction

**New cell exclusion.** In the real ordinary width-20 order-14 cleared non-\(C(2)\) three-mask \(f_4=4\) case with \((e_6,e_7,e_{11})=(13,14,20)\), nonzero ordinary moving coupling, and singleton exterior terminal, invariant rank three with **no** irregular poles cannot have \(e_8\ge16\). Thus this remaining singleton-terminal rank-three regular-pole or no-pole cell requires \(e_8=15\). Signs and zero ordinary weights and diagonals are unrestricted. The result follows from a two-local-direction principle that does not assume physical equal-head repeat pairs, known support sizes, nonzero class pools, or any particular nonzero component of the cubic defect.

## 1. An abstract two-local-direction cut on the original reflected moments

Consider the original reflected lower-triangular transpose \(N\), original ordinary weights \(b_i\), and reflected clocks \(y_i=1-c_i\). Let the true defects \(D_m\) be the residuals of the degree-\((m-1)\) scalar primitive on \(N\) with base \(b\), so \(D_2=0\) means the exact first-degree read, with the physical diagonal included. Suppose there are at least four distinct weighted proper numerical labels in their physical reflected order. Call the first two \(u,v\). Let \(K\) have one local covector line at each of \(u,v\), spanned by \(\kappa_0,\kappa_1\), and zero support at all other clocks. Suppose
\[
          D_3,D_4\in K,\qquad D_5\in K+\mathbb R\beta,\qquad
          K A\subset K+\mathbb R\beta,\qquad \beta_i=y_i b_iw_i ,
\]
in original row notation. Each actual first weighted pivot \(q_j\) at its own leading label has \((\kappa_j)_{q_j}\ne0\). Set \(\tau_j=b_{q_j}/(\kappa_j)_{q_j}\); write the true \(D_5\) moving coefficient as \(\gamma\) and the true moving coefficient on \(\kappa_j A\) as \(\lambda_j\). No conditions are imposed on the profiles within the supports of \(\kappa_j\).

Call a row before the first weighted third proper pivot an early row. We claim that on every early row at either leading label \(r\),
\begin{equation}
                              b_i=\tau_r(\kappa_r)_i . \tag{1}
\end{equation}
Indeed, for any such row only the two proper input clocks \(r,z\) (the other leading label is \(z\)) can contribute. The clock-zero input has no positive-degree contributions. The [actual \(D_4\) recurrence](../dirk14-width-twenty-unmarked-three-masks-d5-third-clock-gate/README.md) is
\[
 D_{4,i}=(r+z)D_{3,i}+b_i r^3(r-2z)/12 .
\]
If \(r\ne2z\), the left side and \(D_3\) are proportional to \(\kappa_r\) with fixed coefficients, proving (1), with the proportionality fixed at \(q_r\).

If \(r=2z\), then \(z\ne2r\) so (1) is already paid at \(z\). Thus its true weighted tap to any early \(r\) row or the third pivot is \(\tau_z(\kappa_z A)_i\): on all contributing raw input rows its weight is exactly \(\tau_z\kappa_z\), and the yet unseen coordinates are literally absent by triangularity. With \(a_z=\tau_z\lambda_z\), this is a multiple of \(\kappa_r\) plus \(a_z r b_iw_i\) at \(r\), and \(a_z x b_iw_i\) at the actual third clock \(x\). The original \(D_3,D_5\) two-node recurrences now give, with coefficients independent of the physical row,
\[
 b_i(1-(3/2)a_z w_i)=\xi(\kappa_r)_i,\qquad
 b_i(1-120\gamma w_i/r^4)=\xi'(\kappa_r)_i .
\]
If the two coefficients of \(w_i\) agree, the paid opposite third-pivot tap and \(\gamma=(3/2)a_z r^4/120\) give the [doubled-clock contradiction](../dirk14-width-twenty-unmarked-three-masks-d5-third-clock-gate/README.md): the actual third satisfies \(12(x-r)^3=0\). This is impossible without requiring the third head or either coefficient to be nonzero in that calculation. If the coefficients differ, subtracting the two equations shows \(b_iw_i\) proportional to \((\kappa_r)_i\), and then \(b_i\) proportional too, proving (1). This pays the prefix for all raw rows, even those of zero weight.

At the true third weighted proper pivot \(x\), (1) pays the actual earlier taps \(a_0x b_iw_i,a_1x b_iw_i\), with \(a_j=\tau_j\lambda_j\), because all genuinely contributing rows of the two source groups were early. The third head \(w_x\ne0\): otherwise both older taps vanish and \(D_2=0\) fixes its diagonal to \(x/2\), making \(D_3=b_i x^3/6\ne0\) at a coordinate outside \(K\). Thus the three [third-pivot calibrations](../dirk14-width-twenty-unmarked-three-masks-singleton-two-charge-exclusion/README.md) all hold, including vanishing \(a_j\).

Before the fourth weighted proper pivot, suppose there is a first physical row at a leading label \(r\) where (1) fails. At the other label \(z\) all contributing older weights still agree with \(\tau_z\kappa_z\). Subtract its own actual first pivot row with the factor \((\kappa_r)_i/(\kappa_r)_{q_r}\), so the effective ordinary weight difference is \(d=b_i-\tau_r(\kappa_r)_i\). The true \(D_3,D_4,D_5\) local terms cancel, and the opposite tap is \(a_z r h\) for the resulting weighted head difference \(h\). Exactly the **homogeneous** return factor from the pinned two-charge exclusion applies: the actual probes \(X(X-x)(X-r)\) and \(X(X-x)(X-r)(X-z)\), after calibrating at \(x\), give \(12 d r^2w_x(x-r)^3=0\). Hence \(d=0\), a contradiction. This rules out every weighted mismatch; no equality between the actual heads of different physical rows is needed.

Consequently at the fourth weighted proper pivot \(y\), the two old taps from \(u,v\) are still \(a_0 y b_iw_i,a_1 y b_iw_i\). The [exact fourth determinant](../dirk14-width-twenty-unmarked-three-masks-singleton-two-charge-exclusion/README.md) is \(-30(u-v)(x-y)^3\ne0\); the original two degree-four probes force it to vanish. This proves the two-local-direction cut.

## 2. Earning the invariant two-dimensional local space at rank three

Work in the stated original rank-three no-irregular-pole cell. Use the [uniform rank and moving-plane theorem](../dirk14-width-twenty-unmarked-three-masks-live-pole-uniform-ranks/README.md). Here \(U_r\) is the actual three-dimensional invariant adjoint core, \(M_j=\operatorname{Ann}E_{13-j}\), and \(D_3\in U_r\). The moving part of \(M_4\) is the actual line of \(\alpha=(bw)^{\mathsf T}\); that of \(M_5\) is spanned by the two genuinely independent quotient vectors \(\alpha,C\alpha\). These actual vectors lie in the asserted spaces by the pure grade-four head and its mark. The nonzero moving numerator and effective distinct labels make their quotient directions independent. The true terminal row is zero in the reflected operator. Since the terminal exterior fibre is singleton, \(U_r\) is zero there and \(\alpha\) is nonzero there. As \(ND_3\in M_4\) has zero terminal coordinate, \(ND_3\in U_r\).

Suppose \(e_8\ge16\). Then \(\dim M_5\le4\), so \(\dim(M_5\cap U_r)\le2\). Conversely \(M_4\cap U_r\) has dimension at least two. If \(D_3\) has more than one numerical clock in its support, \(D_3,CD_3\) are linearly independent there. Otherwise the [actual first-two-event calculation](../dirk14-width-twenty-unmarked-three-masks-rank-two-two-reflected-repeats/README.md#1-a-first-and-second-proper-weighted-event-in-the-original-reflected-data) gives \(ND_3\) nonzero at the second proper weighted pivot, while \(D_3\) is nonzero at the first. That calculation only uses original \(D_2=0\), reflected triangular chronology and the definition of \(D_3\). Thus the two local intersections are equal:
\[
                            K=M_4\cap U_r=M_5\cap U_r,\qquad \dim K=2 .
\]
If \(D_3\) uses two or more labels, this \(K\) is generated by \(D_3,CD_3\), with \(C^2D_3\in M_5\cap U_r=K\). Otherwise it is generated by \(D_3,ND_3\), and their marks likewise belong to \(M_5\cap U_r=K\). In either case \(K\) is clock-invariant. An invariant subspace for the diagonal clock decomposes as the direct sum of its local eigenspaces (polynomial interpolation gives the numerical-clock projections). The actual first pivot has \(D_3\ne0\) and the actual second pivot has either \(D_3\ne0\) or \(ND_3\ne0\), all in \(K\). The two distinct labels thus use both dimensions and each has one local line with nonzero coordinate at the relevant pivot. Nothing about the number of original physical rows on those lines follows or is required.

The true \(D_4\in M_4\) has zero terminal coordinate, hence is local and lies in \(K\). The true \(D_5\in M_5\) and every \(K A\) row have zero terminal coordinate; after subtracting the allowed \(\beta=(I-C)\alpha\) multiple in their moving plane, the remainders are in \(K=M_5\cap U_r\). The scalar exact moments supply four proper weighted labels by positive definiteness of the real \(y\)-weighted moment form. Thus the abstract cut applies and gives the contradiction.

The recorded uniform bound already gives \(e_8\ge18-k=15\). Therefore exactly \(e_8=15\) remains necessary in this singleton-terminal rank-three regular/no-pole cell. Combined with the previous full exclusions, the remaining singleton-terminal branch in the specified cleared-mask family is precisely confined to \(k=3,t=0,e_8=15\). This does not assert that that residual exists or that a general width-20 bound has changed.

## Replay

Both exact paths check early weight proportionality algebra, the rank equalities and local decomposition budget. Exact cubic and fourth-pivot identities are separately pinned. No argument assumes a tableau projection, a weight sign, or a Lean proof.
