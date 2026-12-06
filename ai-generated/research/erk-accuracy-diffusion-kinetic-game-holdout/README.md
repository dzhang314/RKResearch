# Competing diffusion, nonlocal kinetic transport and simplex-game flow

This independent holdout adds three source-traced finite ODE mechanisms and separates state-space accuracy from the accuracy of a specified physical or mathematical observable. All equations, positive-domain guards, dyadic initial conditions and step sizes were frozen before solving.

## 1. Models and structural coverage

- **Periodic Kuramoto–Sivashinsky (8 variables).** The periodic PDE \(u_t+uu_x+u_{xx}+u_{xxxx}=0\), as in the original [numerical/analytic study](https://doi.org/10.1137/0150045) and the [attractor paper](https://doi.org/10.1063/5.0237476). On eight unit-spacing periodic cells, use the centered Laplacian \(\Delta\) and skew central first difference \(D_0\):
  \[
      \dot u=-\tfrac13\big(u\odot D_0u+D_0u^{\odot2}\big)
                            -\Delta u-\Delta^2u .
  \tag{1}
  \]
  This is an independently chosen skew-split semidiscretization, not a claimed continuum-converged or chaotic trajectory. It has competing growing long-wave and damped short-wave linear modes, nonlinear transport, an exact mass invariant and quadratic energy balance.
- **Finite kinetic Poisson transport (15 variables).** Source mathematical [one-dimensional Vlasov–Poisson equations](https://link.springer.com/article/10.1007/s10543-021-00853-4), and the [conservative form](https://doi.org/10.1016/j.jcp.2024.113693). Construct an abstract tiny \(5\times3\) discretization: periodic spatial central differences, finite velocity centers \(-1,0,1\) with zero outer velocity-face flux, nonlocal exact discrete periodic Poisson elimination. The density is \(\rho_i=\sum_j f_{ij}\); the field is \(E=-D_0(-\Delta+\mathbf1\mathbf1^\top/5)^{-1}\rho\), with only rational coefficient operations. The central velocity-face flux is \(E_i(f_{ij}+f_{i,j+1})/2\). This is a generic finite mathematical IVP, without real device parameters, tuning or continuum/positivity-preserving claims. It adds self-consistent nonlocal field coupling to the earlier prescribed-field kinetic diffusion systems.
- **Two-player zero-sum simplex-game flow (6 variables).** [Hofbauer, equations (1)–(2)](https://doi.org/10.1007/s13235-018-0252-z). A synthetic rational three-by-three payoff matrix \(A\) has zero row and column sums; two independent probability vectors evolve by the multiplicative equations
  \[
       \dot x_i=x_i((Ay)_i-x^\top Ay),\qquad
       \dot y_j=y_j(x^\top Ay-(A^\top x)_j).
  \tag{2}
  \]
  No actual economic or biological data are used. Besides the two affine simplex constraints, a nonlinear degree-six product integral gives a new observable-error workload.

Each model has three nested dyadic states, one structural count. The KS and kinetic systems are accepted noncolliding signatures under the weaker label-invariant degree-multiset rule (dimension above six); the game has a canonical-permutation polynomial signature. The conservative ledger increases from 267 to 270. This does not assert independence under arbitrary nonlinear conjugacy or a probability distribution of real ODE workloads.

The exact symbolic replay proves the discrete Poisson identity \((-\Delta)E_{\rm matrix}=-D_0\), zero field at constant density, the two global mass identities, the KS energy balance and the two simplex and product identities. In particular, with
\[
                   \mathcal E(u)\coloneqq\frac12\sum_i u_i^2 ,
\tag{3}
\]
skew symmetry of \(D_0\) cancels the cubic advection contribution and symmetry of the Laplacian gives
\[
           \dot{\mathcal E}
              =\sum_i(u_{i+1}-u_i)^2-\sum_i(\Delta u_i)^2 .
\tag{4}
\]
For the game, summing the first three and last three equations gives respectively \(m(1-\sum x)\) and \(-m(1-\sum y)\), where \(m=x^\top Ay\). The differential of
\[
                          J(x,y)\coloneqq\prod_i x_i\prod_j y_j
\tag{5}
\]
along (2) is identically zero by the zero row/column sums and cancellation of the equal number of \(\pm m\) terms. Equivalently this follows by differentiating the product as a polynomial, without dividing by a vanishing component.

## 2. Certified references and primary state-error comparisons

Use the same 52 exact/algebraically certified tableaux, orders \(4,5,6,7,8,9,10,12\), and direct Butcher MPFR formats \(11,24,53,113\) bits as the earlier holdouts. Local steps \(H,H/2,H/4\), with \(H=1/32,1/32,1/16\), respectively; from state zero, two trajectory meshes reach \(8H\) in 8 or 16 steps. The exact-once RHS oracle evaluates the rational expression on dyadic arguments in \(\mathbb Q\), then rounds once.

All 27 local and 3 trajectory reference endpoints are enclosed by the validated analytic Taylor residual/tube algorithm (degree 48 candidate, degree 36 residual derivatives, interval Jacobian and explicit Grönwall bound). Their maximum radii are \(5.235\,10^{-56}\) locally and \(1.550\,10^{-65}\) globally. Fifty exact-flow invariant interval checks pass. DOP853 provides only an independent gross transcription check, not the certificate.

All primary runs succeed:

| Channel | Records |
|---|---:|
| Intended local maps | 1404 |
| Finite-precision local maps | 5616 |
| Intended trajectory maps | 312 |
| Finite-precision trajectory maps | 1248 |
| Signed paid state-component series checks | 32277 |

There are no guard, oracle or reference-floor omissions. Minimum intended truncation/reference separations exceed \(1.10\,10^{39}\) locally and \(1.46\,10^{44}\) globally. Intended truncation, exact rounded-coefficient leakage, native arithmetic increment/store discrepancy and actual total error are measured separately. The two-grade signed state contraction yields pairwise log-error-ratio skill \(0.99368\)–\(0.99999995\) and ranking concordance \(0.99735\)–1 over the eight orders. A single principal grade can have much lower magnitude skill even when ranks are mostly preserved; static tableau norms remain less reliable. No-fit state scores are not automatically transferable to other observables.

## 3. Which invariant drifts can detect accuracy?

Any explicit RK method preserves an affine invariant subspace exactly whenever the vector field is tangent to it. Indeed, each stage lies in that affine space by induction, and every weighted sum of tangent vectors remains tangent; the output therefore lies in the same affine space. No order conditions are required.

Consequently, exact RK maps for (1) and the kinetic formulation preserve total mass, and those for (2) preserve the two simplex sums. The replay checks 9360 local and 2080 trajectory interval statements for these affine invariants across intended and rounded-coefficient maps. All pass. The same exact invariant cannot rank their intended state truncation errors even when those errors differ substantially.

The native finite-precision stored states do not always satisfy the constraints exactly. We measure the drift using exact rational sums of the native dyadic coordinates, rather than introducing a second roundoff into the diagnostic. For example at 53 bits, the local median maximum affine-invariant error is \(1.75\,10^{-17}\) for KS, \(4.16\,10^{-17}\) for kinetic transport, and \(2.78\,10^{-17}\) for the game. Such a drift can reveal implementation error but is not a complete state-error measure. It is not assumed to be monotone with precision for particular runs.

## 4. Nonlinear observable errors and the signed principal contraction

For KS we compare the energy (3) with the energy of the certified exact-flow endpoint, **not with its initial energy**, since (4) is a balance rather than conservation. For the game we compare the product (5) with its initial exact value by its conservation identity. These observables arise from the models, rather than being chosen after seeing the numerical errors.

Let an exact order-\(p\) method's local error vector have the expansion
\[
      y_{\rm RK}(h)-y(h)
        =h^{p+1}e_1+h^{p+2}e_2+O(h^{p+3}) .
\]
For a smooth scalar observable \(g\), Taylor expansion at \(y(h)=y_0+h f(y_0)+O(h^2)\) gives
\[
 \begin{split}
 g(y_{\rm RK}(h))-g(y(h))
    ={}&h^{p+1}Dg(y_0)e_1\\
       &+h^{p+2}\left(Dg(y_0)e_2
                  +D^2g(y_0)[f(y_0),e_1]\right)+O(h^{p+3}).
 \end{split}
\tag{6}
\]
The quadratic error-vector correction is already of order \(2p+2\ge p+3\) for \(p\ge1\). Thus the leading observable error is a signed projection of the state principal error, not its norm. A small state norm and a small invariant drift are different requirements.

The tree-free Arb series replay composes the specified observable with both the exact-tableau RK series and the exact-flow series through order \(p+2\); it checks 2538 paid coefficients (including the constant term) enclose zero and contracts the next two coefficients directly. It does not fit an observable to the measured errors.

| Model | Principal-grade magnitude skill range | Two-grade magnitude skill range | Two-grade rank range |
|---|---:|---:|---:|
| KS energy | −1.7670–0.9895 | 0.8840–0.9992 | 0.9593–1 |
| Game product | 0.5785–0.9995 | 0.9806–0.9999998 | 0.9889–1 |

These are the same no-fit, equal-constructor-family pairwise log-ratio comparisons, evaluated within these two specified mathematical observables. Negative skill means the principal prediction is worse in squared log-ratio error than predicting no difference; it is not a negative norm.

## 5. Certified differences in state and observable rankings

For each compared exact or finite-precision map, state RMS-squared and the absolute scalar observable error are enclosed by rational endpoints of Arb intervals. A strict pair ordering is counted only when the two enclosures are disjoint in the relevant direction. A reversal requires both strict inequalities, in opposite directions. Unresolved comparisons, including possible exact ties, remain unresolved.

In particular the three available four-stage order-four methods have the same exact stability polynomial \(1+z+z^2/2+z^3/6+z^4/24\). On KS:

| Matching scope | All different-constructor pairs | Both state/energy rankings resolved | Concordant | Reversed |
|---|---:|---:|---:|---:|
| Order-four local intended | 27 | 18 | 2 | 16 |
| Order-four global intended | 6 | 4 | 0 | 4 |

The remaining 9 and 2 comparisons, respectively, are unresolved. This is a fixed-stability-polynomial contrast, not a comparison across orders. Over all eight orders the KS local intended pairs have 1628 concordant and 55 reversed among 1683 resolved pairs, illustrating why pooled agreement can obscure a specific meaningful workload.

For the game product, a particularly clear local order-five reversal occurs in the first state with step \(H=1/16\):

| Tableau | State truncation RMS | Absolute product drift |
|---|---:|---:|
| Verner 65 (5) | \(3.80073\,10^{-16}\) | \(2.14189\,10^{-18}\) |
| Butcher 5 | \(5.56056\,10^{-15}\) | \(4.27898\,10^{-20}\) |

Verner is about 14.63 times better on state error; Butcher about 50.1 times better on the conserved product. The exact interval comparison certifies both ratios are at least 14.630. Of 1683 resolved cross-family local intended pairs on the game, 1477 are concordant and 206 reverse; the strongest global intended reversal is at least 11.879 in both directions. These are matched finite-panel comparisons, not independent population samples.

Additional comparisons are computed for the exact rounded-coefficient vs intended maps, the native stored result vs exact rounded-coefficient map, and the native stored result vs the exact flow. The nonlinear observable differences in these channels are formed on the stored states, not by evaluating the observable on the increment. They telescope as signed differences, but their absolute errors need not do so. The receipt records unresolved counts and rank ranges separately at each precision. The largest observed coefficient-only state/observable reversal margins exceed 40 locally on the game and 86 globally on KS; these are not claims about total realized error. Actual total and arithmetic channels have their own reversals.

The result is a limitation on a scalar intrinsic "accuracy" score: a state-space metric, an observable and exact nonlinear invariants are different pieces of information. Conservation can matter greatly in specific applications, but a preserved invariant alone is not a universal accuracy measure.

## 6. Reproduction

The companion source pins the earlier exact tables, validated reference machinery, analysis and census files. Run with the environment in environment.txt, using the earlier research directory as the source argument. It regenerates all reference and method records and the observable interval comparisons; the replay verifies canonical full summary hashes and the raw observation hashes cited within them. Selected highlights are included for convenient review, not substitutes for the full regeneration. No duplicated large raw cache is committed.

The mathematical statements, exact interval certificates and deterministic replays concern the specified finite ODE formulations and arithmetic implementation. They are not native Lean proofs, population-level performance claims or continuum discretization-convergence claims.
