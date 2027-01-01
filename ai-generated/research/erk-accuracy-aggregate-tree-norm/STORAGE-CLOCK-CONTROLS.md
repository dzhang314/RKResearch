# Signed consistency leakage and the treatment of time

These exact controls complement the [storage-only midpoint study](MIDPOINT-STORAGE.md) and [anchored-output study](MIDPOINT-ANCHORED.md). They distinguish a structural coefficient defect from its effect on a particular endpoint.

## A binary24 ranking reversal

Consider the order-two explicit family with sole nonzero matrix entry $a_{21}=c$, and output weights $b_2=1/(2c)$ and $b_1=1-b_2$. Round these three coefficients independently to binary24 (nearest, ties to even), and execute the stored tableau exactly. Write

$$\alpha\coloneqq\widehat b_1+\widehat b_2,\qquad
\delta\coloneqq\alpha-1,\qquad
\beta\coloneqq\widehat b_2\widehat c.$$

For the constant forcing $y'=1$, the signed error at time one is exactly $\delta$. For centered forcing $y'=t-1/2$ on the same interval and $N$ uniform steps of size $h=1/N$, it is exactly $h(\beta-\alpha/2)$, because

$$h\sum_{j=0}^{N-1}(jh-1/2)=-h/2.$$

The intended tableaux integrate both forcings exactly. The following are exact signed errors (the last two columns are divided by $h$).

| Original $c$ | Constant error | Centered error | Centered error after anchoring |
|---:|---:|---:|---:|
| $3/5$ | $-2^{-26}$ | $2167057/2^{47}$ | $1118481/2^{47}$ |
| $6/7$ | $-2^{-25}$ | $798915/2^{48}$ | $-3395389/2^{48}$ |

The first method wins by a factor of two on constant forcing; the second wins by a factor of 5.425 on centered forcing, independently of $N$. Anchoring sets the constant error to zero but worsens the second method on centered forcing by a factor of 4.25. This is not arithmetic roundoff: it removes a signed cancellation between the first two order residuals. The exact output correction preserves $\beta$, as predicted by zero-row invariance.

The regression uses exact rational nearest-even rounding, independently compared with binary32 conversion of all six coefficients. Direct stage summation verifies 48 forcing cases (two methods, two forcings, six step counts, with and without anchoring).

## External time versus time as a state

With externally advanced time, a fixed stored RK tableau has one-step expansion

$$y_{n+1}=y_n+h\alpha f+h^2\beta(f_t+f_yf)+O(h^3),$$

assuming internally consistent abscissae and evaluating derivatives at $(t_n,y_n)$. As $h\to0$ it is a consistent discretization of $y'=\alpha f(t,y)$, not generally of the intended ODE. The first modified-equation correction is

$$h\left[(\beta-\alpha/2)f_t+(\beta-\alpha^2/2)f_yf\right].$$

This follows by expanding the flow of $\alpha f$ to second order and subtracting it from the numerical expansion. The two coefficients need not coincide before consistency is restored.

If time is instead advanced using the same RK output, the physical time step in exact execution is $H=\alpha h$. For $\alpha\ne0$, the method at this physical time is exactly the consistent tableau $(\widehat A/\alpha,\widehat{\mathbf b}/\alpha)$ at step $H$: each stage and the final update are unchanged. This is an exact rescaling of a stored tableau, not a claim about floating-point implementation. For comparisons at a specified physical endpoint, the nominal step or evaluation time must be calibrated accordingly. The identity also holds for separately supplied abscissae if they are scaled by the same factor. The script independently checks 48 rational trajectories on autonomous damping and nonautonomous linear dynamics.

## A nonzero-motion endpoint with zero linear sensitivity

For externally advanced time, differentiate the limiting perturbed ODE $y'=\alpha f(t,y)$ in the parameter $\alpha$ at one. The derivative $w$ satisfies

$$w'=f_yw+f,\qquad w(0)=0.$$

For autonomous systems $w(T)=Tf(y(T))$ by flow reparameterization. In nonautonomous systems it is a variationally transported integral, which can vanish by cancellation even when the net state displacement is nonzero.

For a smooth damped example, define

$$P(t)\coloneqq t(1-t),\qquad
g(t)\coloneqq t-t^2/2-t^3/3,$$

and let $f(t,y)=g'(t)-(y-g(t))$, with $y(0)=0$. The exact solution is $g$, whose endpoint is $1/6$. For the perturbed limiting ODE the error $e=y-g$ satisfies

$$e'=-\alpha e+\delta(P'+P),\qquad e(0)=0.$$

Since $P(0)=P(1)=0$, subtracting $\delta P$ and using variation of constants gives the exact endpoint error

$$e(1)=-\delta^2\int_0^1 e^{-\alpha(1-t)}P(t)\,dt.$$

The first-order sensitivity is $P(t)$, which is nonzero inside the interval but zero at the endpoint. The coefficient of $\delta^2$ is strictly negative for real $\alpha$. For $\alpha\ne0$, the integral equals $[\alpha-2+(\alpha+2)e^{-\alpha}]/\alpha^3$. At four inflated leakage values the 2048-step independent RK4 solution matches this formula within relative error $10^{-12}$; this checks the identity rather than estimating binary24-sized errors.

## Implication for the scorecard

Absolute consistency leakage is a format-specific diagnostic of a structural failure. It predicts storage-only errors extremely well in the particular midpoint panel, but the effect of that defect on actual error is signed, step-size dependent, and transported by the dynamics. In particular, low endpoint error or near cancellation is not evidence that the consistency defect is harmless along the full trajectory. Neither this result nor the midpoint results justify changing the proposed intrinsic scorecard or a solver default.

Reproduce with `python storage_clock_controls.py`.
