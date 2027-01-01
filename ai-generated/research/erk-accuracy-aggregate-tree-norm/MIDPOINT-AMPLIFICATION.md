# Uniform perturbation bounds for midpoint extrapolation

The low-cancellation grids in [BOUNDED-MIDPOINT-GRIDS.md](BOUNDED-MIDPOINT-GRIDS.md)
also have a uniform bound on propagation of stage-value perturbations.
This is stronger than a bound on the sizes of the tableau entries alone.

**Theorem.** Let a modified-midpoint extrapolation tableau use even positive
substep counts \(k_j\) and real extrapolation weights \(w_j\) summing to one.
Write \(K=\sum_j|w_j|\). Suppose the right-hand side is Lipschitz in
the state, with constant \(L\) on all the stages under consideration, and let
\(\rho=|h|L\). In direct Butcher form, if every stage equation is perturbed
by an additive vector of norm at most \(\epsilon\) (with the initial
value fixed), then the difference between perturbed and unperturbed stages
is at most \(e^\rho\epsilon\). The difference between step outputs, before
any separate perturbation of the output equation, is at most
\(K(e^\rho-1)\epsilon\). If instead only the initial value is perturbed,
the step map has Lipschitz constant at most \(1+K(e^\rho-1)\).

## Proof

All entries of each branch A and b are nonnegative. With
\(\alpha=\rho/k\), define the scalar sequence

\[
 u_0\coloneqq1,\qquad u_1\coloneqq1+\alpha,\qquad
 u_{i+2}\coloneqq u_i+2\alpha u_{i+1}.
\]

The vector of normalized stage-error bounds is at most \((u_i)\):
indeed, the direct Butcher stage comparison gives
\(\|\widetilde Y_i-Y_i\|\le\epsilon+\rho\sum_{j<i}a_{ij}
\|\widetilde Y_j-Y_j\|\), and the scalar system
\(\mathbf u=\mathbf1+\rho A\mathbf u\) is precisely the recurrence
above. The same reasoning applies to initial-value perturbations.
The merged origin causes no problem: each branch already uses the same
initial stage. Since \(\sinh\alpha\ge\alpha\),

\[
 e^{(i+2)\alpha}\ge e^{i\alpha}+2\alpha e^{(i+1)\alpha}.
\]

Induction yields \(u_i\le e^{i\alpha}\le e^\rho\) for \(0\le i\le k\).

For the output bound, let \(R_k(z)\) be the scalar stability polynomial
of the single smoothed branch. Positivity gives the output perturbation
bound \(\rho\,\mathbf b^{\mathsf T}\mathbf u\epsilon
=(R_k(\rho)-1)\epsilon\). We show the coefficientwise inequality
\(0\le [z^n]R_k(z)\le1/n!\), which implies \(R_k(\rho)\le e^\rho\).

To see this, set \(x=z/k\) and \(F(x)=\cosh(k\operatorname{arsinh} x)\).
Solving the two-step recurrence with roots
\(x\pm\sqrt{1+x^2}\) and applying endpoint smoothing gives, for even k,

\[
 R_k(kx)=F(x)+\frac{1+x^2/2}{k}F'(x).
\]

In particular F is an even polynomial of degree k. Its differential equation
\((1+x^2)F''+xF'=k^2F\) gives the coefficient recurrence
\((n+2)(n+1)[x^{n+2}]F=(k^2-n^2)[x^n]F\).
Consequently, for \(0\le j\le k/2\),

\[
 (2j)![z^{2j}]R_k(z)=\prod_{\ell=0}^{j-1}(1-4\ell^2/k^2),\qquad
 (2j+1)![z^{2j+1}]R_k(z)=
 (1-j(2j-1)/k^2)\prod_{\ell=0}^{j-1}(1-4\ell^2/k^2).
\]

All factors lie in [0,1]; higher coefficients vanish.
Combining branches by the triangle inequality proves both output
bounds. For an initial-value perturbation the output's explicit
initial-value term adds at most \(\epsilon\).

## Consequence for growing order

The rational grids above have \(K=1+O((\log p)^{-2})\) as
\(p\to\infty\), so their Lipschitz bound approaches \(e^\rho\)
and their stage-residual amplification bound approaches \(e^\rho-1\)
for fixed \(\rho\). In this sense arbitrary order is compatible with
uniformly controlled propagation of stage errors. The Lipschitz bound
is asymptotically sharp: for the scalar positive linear test equation,
the extrapolated stability polynomials agree with the exponential
through their order, and the absolute coefficients are bounded by
\(K/n!\) at every grade, so they converge to \(e^\rho\).

This does not bound the magnitude of floating-point errors injected at
each stage, nor does it guarantee a stable solve outside the specified
Lipschitz assumptions. In particular the number of arithmetic operations
inside the stage equation still matters. It is a deterministic
perturbation estimate for one specified implementation, not a new
problem-independent scalar accuracy score.

The rational coefficient identities and inequalities are replayed by
`python midpoint_amplification.py`. The generic geometric comparison, row sums and
nonnegativity of branch entries are Lean-certified in
`MidpointAmplification.lean`; the complete analytic perturbation
argument is written, not formalized.
