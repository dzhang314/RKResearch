# Image-gradient diffusion, probability Hamiltonian geometry, and coupled thermal phase evolution

## 1. Independent mechanisms and the conservative census

This adds three source-traced equation formulations, plus a **related** alternative Stefan discretization with zero new census credit. None of the parameter, state, mesh or method variants is an additional application count. The finite structural fingerprint audit (the same declared state-permutation and nonzero diagonal state/time rescaling guards as the existing census) accepts all four, finds no old signature collision, and credits only the three new named mechanisms: **270 → 273 conservative signatures**. This is not a claim of independence under arbitrary nonlinear coordinate changes, statistical representativeness, or a count of all ODEs.

### Periodic Perona–Malik image-gradient diffusion (6 states)

The source is the [original Perona–Malik paper (1990)](https://doi.org/10.1109/34.56205) ([PDF](https://www.sci.utah.edu/~gerig/CS7960-S2010/materials/Perona-Malik/PeronaMalik-PAMI-1990.pdf)), its local gradient-dependent conductivity and neighboring differences, with reciprocal conductivity on p. 634. Use a small synthetic periodic one-dimensional lattice with unit threshold, continuous time, no actual image or detection task. Let \(d_i=u_{i+1}-u_i\) and \(F(d)=d/(1+d^2)\):
\[
 u_i'=F(d_i)-F(d_{i-1}).
\]
The flux derivative changes sign at \(|d|=1\), so this is structurally distinct from linear heat diffusion or a scalar state-dependent reaction. Exact mass conservation and gradient-flow identities:
\[
 \sum_i u_i' =0,\quad E=\tfrac12\sum_i\log(1+d_i^2),\quad
 E'=-\sum_i(u_i')^2,\quad
 (\tfrac12\|u\|^2)'=-\sum_i d_i^2/(1+d_i^2).
\]
Test small gradients, piecewise-smooth contrast, and alternating larger gradients as nested states. These are finite smooth ODEs, not a continuum well-posedness or image-quality claim.

### Wasserstein Hamiltonian probability graph (8 states)

Use [Cui, Dieci, Zhou, Time Discretizations of Wasserstein-Hamiltonian Flows, equation (2.3) and Example 2.1](https://arxiv.org/abs/2006.09187) ([PDF](https://dieci.math.gatech.edu/preps/CuiDieciZhou_2020.pdf#page=5)). On a four-node cycle with one additional weighted edge, choose arithmetic mean density mobility, zero Fisher regularization and a quadratic density potential. For positive probability \(\rho\) and conjugate phase \(S\),
\[
 H(\rho,S)=\sum_{\{i,j\}}\omega_{ij}(\rho_i+\rho_j)(S_i-S_j)^2/4
   +\tfrac12\sum_i\rho_i^2,
\]
\[
 \rho_i'=\sum_j\omega_{ij}(\rho_i+\rho_j)(S_i-S_j)/2,\quad
 S_i'=-\rho_i-\sum_j\omega_{ij}(S_i-S_j)^2/4 .
\]
The canonical Hamilton equations give exact \(H\) conservation, and pairwise flux antisymmetry gives exact \(\sum\rho=1\). Positivity is a **verified local branch guard**, not a general positivity claim for unregularized graph Hamiltonians. This is a density-dependent, nonseparable Hamiltonian geometry, not the previous bipartite static entropic-transport dual descent, nor simplex-game dynamics. No optimal-transport boundary-value claim.

### Caginalp nonisothermal phase-field enthalpy flow (8 states)

The model is due to [Caginalp (1986)](https://doi.org/10.1007/BF00254827); the classical coupled temperature/order-parameter equations are explicit in [Grasselli–Miranville–Schimperna, (1.1)–(1.2)](https://mate.unipv.it/giulio/reprints/45.pdf#page=1) and [the classical Fourier-law case](https://www.sciencedirect.com/science/article/pii/S1468121809002946). Choose the nondimensional unit-coupling cubic double well on four unit periodic cells. Let \(p\) be the phase variable, \(u\) the relative temperature, \(\Delta\) the periodic centered Laplacian:
\[
 p'=\Delta p+p-p^3+u,\quad u'=\Delta u-p'.
\]
The feedback of evolving temperature and latent heat is the distinctive addition to isothermal Allen–Cahn/Cahn–Hilliard. Exact discrete enthalpy and energy laws:
\[
 (\sum_i(p_i+u_i))'=0,\quad
 E=\sum_i \big[u_i^2/2+p_i^4/4-p_i^2/2+(p_{i+1}-p_i)^2/2\big],
 \quad E'=-\|p'\|^2-\sum_i(u_{i+1}-u_i)^2 .
\]
This is an adapted regular periodic finite ODE, not a claimed solution to the source's nonlinear boundary conditions.

### Conservative front-fixed Stefan finite-volume control (6 states, related)

The earlier census already contains the one-phase moving Stefan front. Do not count it again. Use the [front-tracking source](https://doi.org/10.1137/0907017) and [front-fixed coordinate derivation in Kim et al., §2](https://onlinelibrary.wiley.com/doi/10.1155/2014/764532). The independently chosen alternative finite-volume formulation exposes an exact discrete heat balance. For \(x=s(t)\xi\), \(u(\xi,t)=T(s(t)\xi,t)\) and \(w=su\), the transformed heat equation is
\[
 w_t=\partial_\xi(u_\xi/s+s'\xi u).
\]
On \(N=4\) moving cells, take interior flux
\[
 F_j=N(u_j-u_{j-1})/s+s'(j/N)(u_j+u_{j-1})/2,\quad 1\le j<N,
\]
and half-cell Dirichlet boundary fluxes \(F_0=2N(u_0-1)/s,\ F_N=-2N u_{N-1}/s\). With Stefan number \(1/4\), evolve
\[
 s'=-F_N/4,\quad w_i'=N(F_{i+1}-F_i),\quad q'=-F_0,\quad u_i=w_i/s,
\]
where \(q\) accumulates incoming heat. Telescoping gives the exact affine invariant \(\sum_i w_i/N+4s-q\). Guards are \(s>0,\ 0<w_i<s\). This is a conservative alternate discretization of an existing mechanism, not coordinate equivalence of its stencil to the old nodal stencil or a continuum accuracy claim.

All six displayed conservation/gradient checks are independently replayed symbolically; the exact finite formulas, three frozen dyadic states per mechanism and step lengths are in the model generator.

## 2. Certified flow and actual arithmetic

Reuse the independently certified analytic Taylor residual-and-tube reference machinery and the exact tableau inventory from the earlier memory/electrodiffusion panel, pinned by INPUTS.sha256. All 36 local endpoints (three states, three nested step sizes) and four global endpoints have independent rigorous enclosures. There are 39 local and 64 global reference segments; largest local radius \(1.62\cdot10^{-58}\); independent DOP853 RMS check at most \(2.81\cdot10^{-16}\). All 50 exact invariant enclosure checks, 30 strict energy/front-and-incoming-heat checks, and the further 10 Perona–Malik quadratic dissipation checks pass.

Run all 52 exact intended ERK formula labels, orders 4,5,6,7,8,9,10,12; actual MPFR at 11/24/53/113 bits. Separate intended truncation, exact map of rounded coefficients, native increment and stored result arithmetic, and true-flow total error. All initial states/step sizes are exact binary values. Also evaluate an exact-once-rounded rational RHS, distinct from literal native expression processing. Exact signed local first two unpaid grades are computed by formal jet recurrence, with every paid component checked.

| Literal execution channel | New 3 mechanisms | Related Stefan | Total |
|---|---:|---:|---:|
| Intended local maps | 1404 | 468 | 1872 |
| Local format records | 5616 | 1870 | 7486 |
| Intended global maps | 312 | 104 | 416 |
| Global format records | 1248 | 416 | 1664 |
| Paid signed scalar component checks | 24486 | 6678 | 31164 |

No new-mechanism failure, no global failure, no exact-once RHS oracle failure. Retain all 52 execution checks but remove **HeHuangQD4 = classical RK4** as an exact tableau alias in scoring. Verified equality of exact intervals, every rounded coefficient, and all 36 local, 8 global, 180 local observable/mass and 40 global observable/mass records after removing only the literal label. Thus 51 unique tableau designs in all comparison summaries, with 2 rather than 3 order-four methods. This also removes the duplicated comparison of the alias with the 3/8 rule. Related Stefan remains separate from the three primary source mechanisms in aggregate scoring.

**Two real output-guard failures retained:** the 11-bit TanYam7 and its embedded formula, related Stefan state 2 at the largest step. Exact intended and exact stored-coefficient interval stage/endpoint guards all pass. The independently replayed literal native stages also pass; only the final **native output** violates the declared physical branch. Main TanYam7 gives \(w_3=-145/512\) and \(s-w_0=-201/2048\); embedded gives \(w_3=-57/512\). These are arithmetic-induced failures, not singular reference denominators or failures of the exact stored tableau's physical guard in these cases. Both formula observations excluded from normal accuracy comparisons and explicitly recorded.

## 3. No-fit accuracy descriptors on the new primary mechanisms

Equal-model/equal-constructor pairwise log-error ratio skill, with full support, from the pinned comparison protocol. Smaller error is better; negative skill means worse than the equal-ratio baseline. These are local maps in the declared step regimes, not a universally representative probability distribution.

| Order | Conventional L2 | Unscaled relative L2 | Unscaled maximum | Signed principal | Signed two-grade |
|---:|---:|---:|---:|---:|---:|
| 4 | .077 | .042 | .000 | .998 | .999977 |
| 5 | .878 | .914 | .921 | .986 | .997863 |
| 6 | .783 | .782 | .824 | .992 | .999419 |
| 7 | .511 | .424 | .375 | .536 | .999024 |
| 8 | .669 | .579 | .602 | .996 | .999922 |
| 9 | −4.194 | −3.967 | −5.460 | −.132 | .979128 |
| 10 | .799 | .387 | .423 | .854 | .999717 |
| 12 | −.872 | −3.263 | −3.876 | −.084 | .996148 |

This independently reinforces the need for signed information in close method comparisons and for the next grade when the first relevant grade is small. Neither normalization has universal priority. The same static score may have different global performance; for example unscaled maximum has excellent order-five endpoint skill .995 in this small panel, but negative order-nine/12 endpoint skill. The local signed predictors here are not claimed to be endpoint predictors without variational transport.

Literal native RHS versus exact-once-rounded RHS arithmetic ranking concordance ranges .648 to 1 across orders. Neither convention is an implementation-independent intrinsic measure. Arithmetic and coefficient conversion remain separate channels.

## 4. Accuracy for observables is not state RMS accuracy

Use energy \(E\) for PM and Caginalp (compare to actual exact endpoint, not energy conservation), the nonlinear Hamiltonian \(H\) for graph flow, and interface position \(s\) for the nested Stefan control. All exact-tableau and exact stored-coefficient maps preserve the applicable **affine** invariants by the step formula; the numerical invariant checks on ideal maps support this, not a general guarantee of nonlinear Hamiltonian conservation in ordinary RK or floating arithmetic. The signed observable jets compare actual scalar observable coefficients, not a norm of state errors. Exact opposite rankings require strict disjoint outward squared-norm/observable-error intervals, with unresolved pairs retained.

After method-alias removal, local intended truncation state-v-observable concordance counts:
- PM: 1545/1674;
- graph Hamiltonian: 1442/1674;
- Caginalp: 1615/1674;
- related Stefan: 1669/1674.

For the two four-stage order-four methods sharing exactly the same scalar stability polynomial, graph Hamiltonian has state-v-Hamiltonian concordance only **3/9** local pairs (all resolved). A stronger exact order-eight reversal, with nonalias constructor families and the third graph state at finest mesh: TsitPap8 has state RMS \(4.7053\cdot10^{-27}\) versus Curtis8 \(5.6092\cdot10^{-26}\) (approximately 11.92 times smaller); its absolute Hamiltonian error is \(3.1061\cdot10^{-27}\) versus \(3.7497\cdot10^{-28}\) (approximately 8.28 times larger). Both direction ratios have independently certified lower bound 8.283. At the global endpoint the Sharp9-embedded versus CV8 pair has both-direction lower bound 4.637. These are genuine differences in mathematical observables, not coordinate scaling artifacts or norm-floor ties.

Thus an invariant drift or selected scalar output should be compared to the desired observable and its exact or independently converged value. It cannot replace a state-error measure for every task.

## 5. Reproduction

With the prior sibling packets available and gmpy2 2.3.2, python-flint 0.9.0, SymPy 1.14 and SciPy, from the research root verify:

    sha256sum -c erk-accuracy-geometry-thermal-holdout/INPUTS.sha256

Then inside this packet:

    python -B geometry_thermal_structural.py --source ..
    python -B geometry_thermal_run.py --source ..

The runner prints REFERENCE_RECEIPT, PRIMARY_FAILURES, GUARD_DIAGNOSTIC, PRIMARY and OBSERVABLE JSON lines. The canonical compact JSON files retain their exact values and raw detail digests; the raw detailed outputs can be regenerated rather than storing another large duplicate. `--reference-only` gives the small independent reference replay. The full execution and references were replayed twice (alias and guard correction in final pass); original and final execution hashes coincide. Independent theory and source audits passed. No Lean proof is claimed.
