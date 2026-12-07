# Signed global error propagation, and its limits

The intrinsic scorecard separates the mathematical truncation defect, format-dependent coefficient conversion, and arithmetic execution. A local defect may be transported coherently over many steps, whereas independent zero-mean arithmetic noise would accumulate in covariance rather than as signed deterministic drift. This distinction explains why a local score alone cannot specify an endpoint error. The following error transport is problem-conditioned and does not define a new scalar tableau invariant.

## 1. Exact recurrence and signed linearization

Let \(\varphi_j\) denote the exact flow from \(t_j\) to \(t_{j+1}\), \(\Psi_j\) the intended RK step, and \(\widehat\Psi_j\) the mathematical step with the actual stored tableau. Fix the true trajectory \(\mathbf x_j\), so \(\mathbf x_{j+1}=\varphi_j(\mathbf x_j)\). We first establish a common linear transport for the three deterministic channels, without changing their definitions. Put
\[
 \begin{aligned}
 U_j&\coloneqq D\varphi_j(\mathbf x_j),\\
 \mathbf d_j(\mathbf x)&\coloneqq\Psi_j(\mathbf x)-\varphi_j(\mathbf x),\\
 \mathbf l_j(\mathbf x)&\coloneqq\widehat\Psi_j(\mathbf x)-\Psi_j(\mathbf x).
 \end{aligned} \tag{1}
\]
Let \(\mathbf y_j\) be the intended trajectory, \(\widehat{\mathbf y}_j\) the stored-tableau exact-arithmetic trajectory with the original initial value, and \(\widetilde{\mathbf y}_j\) the stored-tableau exact-arithmetic trajectory with the converted initial value. Their signed deterministic error channels are
\[
 \begin{aligned}
 \mathbf e_j&\coloneqq\mathbf y_j-\mathbf x_j,\\
 \mathbf c_j&\coloneqq\widehat{\mathbf y}_j-\mathbf y_j,\\
 \mathbf i_j&\coloneqq\widetilde{\mathbf y}_j-\widehat{\mathbf y}_j .
 \end{aligned}\tag{2}
\]
These are differences of separately advanced mathematical trajectories, matching the archived empirical channels.

Expanding the exact maps in (2) about \(\mathbf x_j\) gives the exact recurrences with remainder
\[
 \begin{aligned}
 \mathbf e_{j+1}&=U_j\mathbf e_j+\mathbf d_j(\mathbf x_j)+\mathbf r_j^e,\\
 \mathbf c_{j+1}&=U_j\mathbf c_j+\mathbf l_j(\mathbf x_j)+\mathbf r_j^c,\\
 \mathbf i_{j+1}&=U_j\mathbf i_j+\mathbf r_j^i .
 \end{aligned}\tag{3}
\]
For example, the coefficient-conversion recurrence follows by writing its step difference as
\[
 \begin{aligned}
 &\varphi_j(\mathbf x_j+\mathbf e_j+\mathbf c_j)-
          \varphi_j(\mathbf x_j+\mathbf e_j)\\
 &\quad+\mathbf d_j(\mathbf x_j+\mathbf e_j+\mathbf c_j)-
          \mathbf d_j(\mathbf x_j+\mathbf e_j)\\
 &\quad+\mathbf l_j(\mathbf x_j+\mathbf e_j+\mathbf c_j).
 \end{aligned}
\]
Suppose \(H_j\) bounds the operator norm of \(D^2\varphi_j\), and \(L_j^d,L_j^l\) bound the operator norms of \(D\mathbf d_j,D\mathbf l_j\) on a convex tube containing the indicated states. These bounds give
\[
\begin{aligned}
 \|\mathbf r_j^e\|&\le \tfrac12H_j\|\mathbf e_j\|^2+
                 L_j^d\|\mathbf e_j\|,\\
 \|\mathbf r_j^c\|&\le H_j(\|\mathbf e_j\|+\tfrac12\|\mathbf c_j\|)
                    \|\mathbf c_j\|+L_j^d\|\mathbf c_j\|+
                    L_j^l(\|\mathbf e_j\|+\|\mathbf c_j\|),\\
 \|\mathbf r_j^i\|&\le H_j(\|\mathbf e_j+\mathbf c_j\|+\tfrac12\|\mathbf i_j\|)
                    \|\mathbf i_j\|
                    +(L_j^d+L_j^l)\|\mathbf i_j\|.
\end{aligned}\tag{4}
\]
Thus, in addition to small local defect magnitude, good linearization requires control of its state derivatives. Small signed coefficients alone do not imply a uniformly small global remainder.

Let \(B_j\) be the exact transition from node \(j\) to final node \(N\), i.e.
\[
 B_N\coloneqq I,\qquad B_j\coloneqq B_{j+1}U_j .
 \tag{5}
\]
Iterating (3), the deterministic channels have the linear approximations
\[
 \begin{aligned}
 \mathbf E&\coloneqq\sum_{j=0}^{N-1}B_{j+1}\mathbf d_j(\mathbf x_j),\\
 \mathbf C&\coloneqq\sum_{j=0}^{N-1}B_{j+1}\mathbf l_j(\mathbf x_j),\\
 \mathbf I_0&\coloneqq B_0\mathbf i_0 .
 \end{aligned}\tag{6}
\]
The first two trajectories share the exact initial state; the only initial impulse is in \(\mathbf i_0\). By (3), the exact discrepancy of each expression in (6) is the corresponding sum of transported remainder vectors. Accordingly the norm error is bounded by \(\sum_j\|B_{j+1}\|\|\mathbf r_j^\cdot\|\). Replacing the local defects and \(B_j\) by finite formal series and numerical transitions adds the respective approximation errors. This packet measures those approximations and a transition refinement; it does not compute a fully certified global bound for the remainder (4).

In particular, neither \(N\|\mathbf d_0\|\) nor the sum of norms of the transported defects generally equals \(\|\mathbf E\|\). The problem-side directions are essential. At a rational tableau each signed local defect has a tree-free truncated Taylor computation; no newly evaluated trajectory of any RK tableau is needed on the original field.

### A useful special case: consistency leakage as time drift

For an autonomous field and a fixed rounded tableau, let \(\delta=\sum_i\widehat b_i-1\). Its mathematical one-step map then has expansion \(\mathbf y+h(1+\delta)\mathbf f(\mathbf y)+O(h^2)\), uniformly on a compact smooth tube. As the step tends to zero at fixed \(\delta\), the stored method converges to the flow of \((1+\delta)\mathbf f\) on that tube. The exact limiting coefficient error at final time \(T\) is therefore
\[
 \varphi_{(1+\delta)T}(\mathbf x_0)-\varphi_T(\mathbf x_0)
   =\delta T\,\mathbf f(\mathbf x(T))+O(\delta^2).
 \tag{7}
\]
Equivalently \(B(T,t)\mathbf f(\mathbf x(t))=\mathbf f(\mathbf x(T))\), so all leading grade-one impulses propagate coherently. This is not true of an arbitrary grade-two/three defect, and not generally true of nonautonomous state forcing at a fixed independently advanced clock. In particular refining \(h\) does not remove a fixed consistency defect, even before arithmetic is considered.

## 2. A conditional arithmetic covariance model

Suppose that each local arithmetic perturbation is a zero-mean random vector, that different step perturbations are uncorrelated, and that propagation is accurately linearized by (5). If its one-step covariance is \(\Gamma_j\), the final arithmetic covariance is exactly
\[
 \Sigma_N=\sum_{j=0}^{N-1}B_{j+1}\Gamma_j B_{j+1}^{\mathsf T}
 \tag{8}
\]
in that model: expand the covariance of the sum and the off-diagonal step terms vanish. This is an expectation statement, not a statement about a deterministic sequence of round-to-nearest operations.

We use the previous small-step direct-Butcher, separate-operation, once-rounded-exact-slope model with relative-operation noise variance \(u^2/6\), \(u=2^{-q}\). Let \(O,S,D\) be the three existing **squared** energies of output formation, slope storage and stage-state addition of the stored tableau (the archive calls them outEnergy, storeEnergy and stageEnergy). The additional clock coefficient in this convention is
\[
 C_\tau\coloneqq\sum_{i:\sum_j\widehat a_{ij}\ne0}\widehat b_i^2 .
 \tag{9}
\]
Write \(J_j=D_{\mathbf x}\mathbf f(t_j,\mathbf x_j)\) and \(\mathbf g_j=\partial_t\mathbf f(t_j,\mathbf x_j)\) in the usual sense. The leading increment arithmetic covariance from output/once-rounded slope errors and stage-state additions is \(u^2h^2/6\) times
\[
 (O+S)\operatorname{diag}(\mathbf f_j^{\odot2})+
 D J_j\operatorname{diag}(\mathbf x_j^{\odot2})J_j^{\mathsf T}.
\]
Stage time additions, with nonzero stored clocks, contribute the leading conditional term \(u^2h^2 C_\tau t_j^2\,\mathbf g_j\mathbf g_j^{\mathsf T}/6\). An independent final-state addition contributes \(u^2\operatorname{diag}(\mathbf x_{j+1}^{\odot2})/6\). Thus the single small-step contextual covariance used in the test is
\[
\begin{split}
 \Gamma_j\coloneqq\frac{u^2}{6}\big[&
 \operatorname{diag}(\mathbf x_{j+1}^{\odot2})\\
 &+h^2\big((O+S)\operatorname{diag}(\mathbf f_j^{\odot2})+
    D J_j\operatorname{diag}(\mathbf x_j^{\odot2})J_j^{\mathsf T}
   + C_\tau t_j^2\mathbf g_j\mathbf g_j^{\mathsf T}\big)\big].
\end{split}\tag{10}
\]
This is a first-small-step approximation for the declared hypothetical arithmetic convention: row product/sum and row-clock-sum propagation contribute at higher powers of \(h\); actual literal polynomial RHS rounding, exact additions, representability phase and cross-step dependence can differ. The factor \(1/6\) is the chosen relative noise moment in that model, not a theorem giving universal native RNE variance. If \(d\) is the state dimension, \(\operatorname{tr}(\Sigma_N)/d\) is the physical RMS-squared prediction of (8). Formula (10) separates three tableau coefficients from four problem-side geometric sums and needs no arbitrary per-problem weighting.

Combining the deterministic approximations (6) with this mean-zero model gives
\[
 \left(\frac{\|\mathbf E+\mathbf C+\mathbf I_0\|_2^2+
                     \operatorname{tr}\Sigma_N}{d}\right)^{1/2}.
 \tag{11}
\]
The corresponding sum of the three squared deterministic norms discards their mutual signs; comparing it to (11) is an ablation. Both are **contextual predictions of one actual endpoint**, not new intrinsic error scores or universally justified scalar ranking rules.

### Why independence cannot be silently assumed

Take \(y'=1,\ y(0)=1\), forward Euler, binary precision \(q\), and the exactly representable step \(h=2^{-q-1}\). The increment is exact. At every native round-to-nearest update \(1+h\) rounds to \(1\), since its increment is less than half an ulp there. Thus the native state remains one, and the final signed rounding error is \(-Nh\). The hypothetical independent final-add RMS scales as \(2^{-q}\sqrt{N/6}\), not \(N h\). Choosing \(N=2^{q-2}\) gives a fixed exact final time \(1/8\) and an actual error \(1/8\), while this independent-noise prediction tends to zero. The arithmetic model can be useful statistically but cannot supply a universal deterministic RNE guarantee even with an exactly known flow, exact tableau and no truncation error. This is an analytical calibration, not another benchmark ODE.
