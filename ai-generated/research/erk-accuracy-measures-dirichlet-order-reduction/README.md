# A boundary-forcing accuracy test that the stability polynomial cannot see

**Four-stage fourth-order result.** On linear problems with a quadratic-in-time exact particular solution, all four-stage fourth-order ERK methods have errors proportional to $|c_2|$, regardless of $c_3$ or the other coefficients. This is an exact response, not a regression. The infimum zero is unattained. A family pursuing it eventually gives **worse** answers at fixed numerical precision. The conventional and relative rooted-tree norm optima are not optima for this application: among those six, classical RK4 and the 3/8 rule, the 3/8 rule wins in exact arithmetic.

**Order-five result.** Even at a fixed full stability polynomial, a fifth-order shape can be sixth-order on a fixed-grid forced-diffusion test. Under simultaneous spatial and temporal refinement, the same shape drops to order $9/4$ in RMS and order two in the maximum norm. Which refinement and which observable are meant matters as much as the order label.

Time-dependent boundaries and weak stage order are established phenomena, not discoveries of this experiment. See [Biswas, Ketcheson, Roberts, Seibold and Shirokoff](https://arxiv.org/abs/2310.02817) and [Rosales, Seibold, Shirokoff and Zhou](https://digitalcommons.njit.edu/fac_pubs/1049/). Below are the exact responses for our matched tableaux, a calculation of the RMS asymptotic constant, and comparisons with actual full-system solves.

## What the tableau contributes

For a scalar mode $y'=\lambda(y-g(t))+g'(t)$ take $g(t)=t^2/2$. If $z=h\lambda$, the scalar error after one step is the propagated old error $R(z)e_n$ plus $h^2H_2(z)$, where
$$
\boldsymbol\tau^{(2)}\coloneqq A\mathbf c-\mathbf c^{\odot2}/2,\qquad
H_2(z)\coloneqq z\mathbf b^\top(I-zA)^{-1}\boldsymbol\tau^{(2)}.\tag{1}
$$
Indeed, the stage discrepancies from $g(t+c_ih)$ solve the linear stage system with right side $h^2\boldsymbol\tau^{(2)}$ when the input is exact. The remaining output quadrature integrates the linear $g'$ exactly for any method of order at least two. Summing the resulting recurrence over $m$ steps gives the modal factor $h^2H_2(z)(1-R(z)^m)/(1-R(z))$. Weak stage order at least two makes $H_2$ identically zero; the chosen quadratic problem is then solved exactly in exact arithmetic. This does not mean that arbitrary smooth boundary problems are solved exactly.

For four stages and order four, the first two powers of $H_2$ vanish by the ordinary order conditions; its fourth power vanishes by strict triangularity and $\tau^{(2)}_1=0$. The only term in the cubic coefficient follows the path $2\to3\to4$. Since $\tau^{(2)}_2=-a_{21}^2/2$ and the order-four chain condition gives $b_4a_{43}a_{32}a_{21}=1/24$,
$$
 H_2(z)=-c_2 z^3/48. \tag{2}
$$
Every such method has the same $R$. This proves the claimed proportionality, including for a vector constant-coefficient forced system where the exact particular solution is $\mathbf d\,t^2/2$, in any absolute homogeneous norm and with exact initial data. A homogeneous component propagated by the common $R$ can add its own error, so no general ranking for arbitrary initial data follows.

To see why minimizing (2) is hazardous, choose any nonzero $t=c_2$ in the tableau
$$
\begin{array}{c|rrrr}
0&&&&\\
t&t&&&\\
1/2&1/2-1/(8t)&1/(8t)&&\\
1&1/(2t)-1&-1/(2t)&2&\\\hline
&1/6&0&2/3&1/6
\end{array}. \tag{3}
$$
The eight ordinary order conditions hold identically in $\mathbb Q(t)$ (and $(3)$ is valid for any nonzero real $t$). Taking $t\to0$ makes (2) arbitrarily small. No actual four-stage fourth-order method has $t=0$ by the order-four chain. The output weights stay positive or zero and sum to one, but internal coefficients diverge. The simple proxy $\sum_i|b_i|$ is identically one here.

For the [six-stage fifth-order rational family](../erk-accuracy-measures-application-atlas/matched.py) with shape $u,v$ and $\alpha=v(2-5u)/240$,
$$
H_2(z)=\frac{240\alpha-u}{360}z^4-\frac{u\alpha}{3}z^5.\tag{4}
$$
This was verified symbolically in $\mathbb Q(u,v)$. At $\alpha=1/1000$, $u=6/25$ is admissible and eliminates only the fourth power; it does not give weak stage order two. For comparison, $u=1/5$ leaves that fourth power nonzero. Both tableaux have exactly the same $R$. A shape on the formal cancellation curve need not be admissible: for instance $\alpha=1/720$, $u=1/3$ would give the repeated interpolation node $v=1$.

## One heat equation, two different convergence experiments

Take the one-dimensional heat equation on the unit interval, with time-dependent Dirichlet values $g(t)$ at both ends, uniform interior source $g'(t)$, and zero initial data. Its physical solution is spatially uniform, $g(t)$; the standard second-difference Dirichlet discretization on $n$ equal intervals has this **same exact solution**, with no spatial truncation error. We evaluate the time-varying boundary at each actual RK stage. Homogenizing the boundary first would make this manufactured example trivial; this packet tests the stated unmodified implementation, not an inevitable outcome for all boundary treatments.

At the same physical final time $T=1/16$:

1. Fix eight spatial intervals and halve $h$ repeatedly. If the leading degree of $H_2$ is $r$, the modal global error is of order $r+1$, since $1-R(h\lambda)\sim-h\lambda$. Equation (4) gives limiting orders five and six, measured 5.001 and 6.001 for its two highlighted shapes.
2. Refine space and time together with $h=\kappa/n^2$, $\kappa=1/4$, up to $n=8192$ intervals. The fastest modes now see fixed-size $z$ instead of $z\to0$. For the same two tableaux the observed last-pair orders are 2.25004 in normalized Euclidean norm, 2.00000 in maximum norm, and 2.50009 in mean absolute error. The weak-stage-order-two ERK312 method of [equation (15)](https://arxiv.org/html/2310.02817v2) is instead exact on this particular data; the classical three-stage, third-order Kutta method has exactly the same $R$ but suffers order reduction.

Here is why $9/4$ occurs. The Dirichlet sine modes have $z_j=-4\kappa\sin^2(\pi j/(2n))$; the expansion of $\mathbf1$ in the orthonormal basis vanishes for even $j$ and equals $\sqrt{2/n}\cot(\pi j/(2n))$ for odd $j$. By Parseval and the modal error recurrence,
$$
\lim_{n\to\infty}\frac{n\,\mathrm{RMS}(e)^2}{h^4}
 =\int_0^1 \cot^2(\pi x/2)
 \left[\frac{H_2(-4\kappa\sin^2(\pi x/2))}{1-R(-4\kappa\sin^2(\pi x/2))}\right]^2dx. \tag{5}
$$
Indeed, after the sine expansion this is a Riemann sum over the odd indices. Away from zero, $|R|^m$ tends to zero uniformly. Near zero the integrand stays bounded and vanishes for the nonzero $H_2$ tested here (whose leading degree is at least two). All 37 tested tableaux have rational Bernstein certificates for $0<R(z)<1$ throughout $[-1,0)$. If $H_2$ is nonzero, the integral is positive; $h^2/\sqrt n=\kappa^{-1/4}h^{9/4}$. This proves the RMS rate and its method-dependent constant. For the maximum norm an absolute bound follows by replacing the sine factor in the inverse transform by one, giving $O(h^2)$. At least one fixed-distance-from-the-boundary node has a nonzero limiting sine coefficient of $\cot(\pi x/2)H_2/(1-R)$, giving the matching lower bound. The $L^1$ exponent above is an observation; we do not need it for either proof.

For each of 37 tableaux we computed 11 levels of each refinement by the modal recurrence (814 endpoints total; largest level represents 16,777,216 steps, **not** a brute-force integration). Separately, 47 direct 170-bit full-system RK solves on smaller grids were run without the modal shortcut: the largest nonzero discrepancy in the three error norms was $1.12\times10^{-15}$ relative. The published weak-stage-order control has zero measured defect. Each mesh is a variation of the same mathematical problem, not a new application count.

## Finite precision and the optimized four-stage tableaux

Twenty-two exact-order-four tableaux, two boundary amplitudes, 64 physical steps, and 11/24/53 binary significand bits. We distinguish exact-arithmetic truncation, error from quantizing the tableau coefficients, and error from doing the actual stage arithmetic with the same quantized coefficients; the norms of these contributions need not add. The second amplitude divides boundary and forcing by three, so the reference endpoint is **not** a binary number (the unscaled dyadic endpoint can be hit accidentally at low precision). MPFR has an unrestricted practical exponent range here; these are significand tests, not a claim about IEEE binary16 overflow.

At this second amplitude and 53 bits:

| $t=c_2$ in (3) | Exact-arithmetic RMS | Actual RMS |
|---:|---:|---:|
| $2^{-5}$ | $1.48\times10^{-11}$ | $1.48\times10^{-11}$ |
| $2^{-13}$ | $5.79\times10^{-14}$ | $5.79\times10^{-14}$ |
| $2^{-24}$ | $2.83\times10^{-17}$ | $1.26\times10^{-15}$ |
| $2^{-40}$ | $4.31\times10^{-22}$ | $8.27\times10^{-11}$ |
| $2^{-56}$ | $6.58\times10^{-27}$ | $2.32\times10^{-6}$ |

Between $2^{-13}$ and $2^{-40}$ the theoretical truncation improved by a factor of $2^{27}$, while the actual solve became about **1,400 times worse**. At $2^{-40}$ coefficient conversion alone contributes only $2.79\times10^{-20}$: the observed poor answer comes predominantly from arithmetic, not from writing down an inaccurate tableau. At $2^{-56}$ even converting the internal coefficients is damaging. This example argues for separating numerical conditioning from truncation; it does not choose stably optimal stage times for all applications.

On this quadratic-forcing task the exact score order for the eight regular published/optimal comparisons is: **3/8 rule, conventional lex, conventional $\ell_2$, relative lex, conventional $\ell_1$, relative $\ell_2$, relative $\ell_1$, classical RK4**. Those names refer to objective-specific rooted-tree optimizers, not eight globally ordered RK methods. Calculations use exact-order rational approximations to their stage times. Every individual coefficient at 11, 24 and 53 bits agrees with independent certified bounds on the algebraic optimal coefficients (receipt and optional checker included). At 11 bits real trajectories can tie or change this order.

## Replay

Place beside the existing high-order-trajectory and application-atlas packets. Python, NumPy, SciPy, SymPy and gmpy2 are required. The published and matched tableaux are imported from their shared sources, not recopied. Only scores, no grid solution arrays, are stored.
```sh
OPENBLAS_NUM_THREADS=1 python -B dirichlet.py
OPENBLAS_NUM_THREADS=1 python -B order4_application.py
# Optional independent coefficient audit; the file SHA is in optimal-rounding-audit.json:
python -B check_rounding.py /path/to/independently-certified/tables.json
# Optional programmatic figure, using matplotlib:
python -B plot.py
```
