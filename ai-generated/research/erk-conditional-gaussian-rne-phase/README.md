# Conditional Gaussian energy versus deterministic coefficient phases

Status: mathematical argument and exact rational phase replay, independently peer audited. This is a follow-up to the conditional relative derivative norm. It investigates whether a simple stochastic expectation attached to that norm can be used to rank actual deterministic coefficient rounding. The conclusion is limited: the constrained derivative is well-defined, but its stochastic interpretation does not give a universal RNE predictor.

## 1. The conditional energy has an exact noise-model interpretation

Let \(J_t\) and \(C\) be the normalized relative derivative row and the preserved constraint rows defined in the conditional sensitivity theorem. Discard dependent rows of \(C\). For an isotropic Gaussian vector \(\boldsymbol\delta\) of relative coefficient perturbations with covariance \(\sigma^2 I\), put
\[
    P\coloneqq I-C^\top(CC^\top)^{-1}C .
\tag{1}
\]
This orthogonally projects onto \(\ker C\). The two components \(P\boldsymbol\delta\) and \((I-P)\boldsymbol\delta\) are independent Gaussian vectors. Moreover the second is uniquely determined by \(C\boldsymbol\delta\).

Consequently, conditional on \(C\boldsymbol\delta=v\), the scalar \(J_t\boldsymbol\delta\) has conditional mean and variance
\[
 \begin{split}
  &J_t C^\top(CC^\top)^{-1}v,\\
  &\sigma^2 J_t P J_t^\top.
 \end{split}
\tag{2}
\]
This formula requires no fitted coefficients under the stated model. Define
\[
 E_t^2\coloneqq J_t P J_t^\top,\qquad
                  \lambda^\top\coloneqq
                         J_tC^\top(CC^\top)^{-1}.
\tag{3}
\]
For rational tableaux \(E_t^2\) and \(\lambda\) are rational. The same orthogonal residual is the uncorrelated linear-regression residual for any centered noise with covariance \(\sigma^2 I\), although its conditional distribution need not then satisfy (2). With an empty constraint set take \(P=I\).

The norm \(E_t\) is the Euclidean conditional energy. It is not the componentwise-box conditional norm \(\min_\lambda\|J_t-\lambda^\top C\|_1\) derived earlier. Both are precise once the perturbation norm/model is stated. Neither specifies the covariance of actual rounded coefficients.

## 2. What is measured in the deterministic replay

For precision \(q\) with unit roundoff \(u=2^{-q}\), write the relative coefficient rounding vector as
\[
   (\delta_q)_\alpha\coloneqq
       \frac{\operatorname{RNE}_q(x_\alpha)-x_\alpha}{u x_\alpha}.
\tag{4}
\]
There is no exponent clipping, and zero coefficients are excluded. Use the gradient and constraints at the original exact tableau. The quantity compared below is the **isotropic-regression residual**
\[
                 (J_t-\lambda^\top C)\delta_q .
\tag{5}
\]
For fixed tableau, this is the leading normalized response of the elementary weight after subtracting the linear-regression prediction from the changes in the chain weights. Indeed, if \(\Delta r_t\) and \(\Delta r_C\) are the exact finite normalized elementary-weight changes on rounding the coefficients, polynomial Taylor expansion gives
\[
   u^{-1}(\Delta r_t-\lambda^\top\Delta r_C)
       =(J_t-\lambda^\top C)\delta_q+O(u).
\tag{6}
\]
The constant here is for that fixed tableau. The replay also computes both sides exactly at the checked precisions; it does not assume the remainder is zero.

Equation (5) does not assert that the rounded coefficient perturbation actually preserves the chain weights. Nor is it a uniquely defined nonlinear portion of that perturbation independent of a noise model. It is the residual corresponding specifically to the isotropic Euclidean regression (3). This distinction matters below.

The phase calculation uses a full period, rather than a sample of arbitrary precisions. For a nonzero rational \(x=p/d\) in lowest terms and \(e=\lfloor\log_2|x|\rfloor\), binary rounding at precision \(q\) rounds
\[
                       |x|\,2^{q-e-1}
\]
to the nearest integer. For sufficiently large \(q\), all powers of two in \(d\) have canceled. If the odd part of \(d\) is \(d_o>1\), the fractional part repeats with a period dividing the multiplicative order of two modulo \(d_o\); a half tie is impossible. The normalized error in (4) is the rounded integer error multiplied by the fixed factor \(2^{e+1}/|x|\). Thus it repeats with the same period bound. Dyadic coefficients are exact at all sufficiently large \(q\).

Taking the least common multiple of these orders gives a complete integer period \(L\) for all relative coefficient errors. For the fixed rational controls below, precision \(32\) is beyond every such threshold; the replay checks the threshold and the exact period recurrence. We compare (3) with the exact second moment
\[
                  \frac1L\sum_{q=q_0}^{q_0+L-1}
                        \big((J_t-\lambda^\top C)\delta_q\big)^2
\tag{7}
\]
over this period. This is a deterministic phase average, not a probabilistic claim about typical user precisions.

## 3. Exact low-order comparison

Use the two-stage order-two family with \(a_{21}=x\),
\(b_2=1/(2x)\), \(b_1=1-b_2\), \(1/2\le x<1\).
Preserve the two chain weights and target the principal three-vertex bush. Its conditional energy (3) has the exact expression
\[
 E_t^2=
     \frac{(3x/2)^2}{2+(2x-1)^{-2}}
                  \quad(x>1/2),
\tag{8}
\]
and is zero at \(x=1/2\). Indeed the kernel for \(x>1/2\) is generated by the relative direction \(((2x-1)^{-1},-1,1)\) in the coefficient order \((b_1,b_2,a_{21})\); the target evaluates to \(3x/2\) on that vector. Both \(E_t\) and the conditional box norm have the same increasing rank in this interval.

The replay uses all 32 reduced rational \(x\) in this interval of denominator at most 14. Among the \(\binom{32}{2}=496\) comparisons, the rankings of (8) and the exact phase second moment (7) give:

| Comparisons | Concordant | Discordant | Ties |
|---|---:|---:|---:|
| All 32 methods | 407 | 89 | 0 |
| Only the 31 with nonzero phase second moment | 376 | 89 | 0 |

Even with both actual residuals nonzero, there are substantial reversals. For example:

| \(x\) | \(E_t^2\) | Exact phase second moment | Phase period |
|---|---:|---:|---:|
| \(4/7\) | \(12/833\) | \(1/12138\) | 3 |
| \(7/13\) | \(49/12844\) | \(10807363/8908290144\) | 12 |

The first has a 3.776 times larger conditional energy squared, while the second has a 14.726 times larger deterministic second moment. Its conditional box norm gives the same opposite ordering. This is an exact reversal after averaging over every precision phase, not a single unlucky rounding.

Several standard tableaux give additional controls. For Heun2 every coefficient is dyadic, so the projected rounding residual vanishes at high precision despite \(E_t^2=3/4\). For Ralston2 and the positive three-stage Heun method, the corresponding bush has \(E_t^2=1/11\) and phase second moment \(1/484\). The SSPRK3 bush has \(E_t^2=11/61\) and phase second moment \(729/59536\).

Classical RK4 is more instructive because its output weights are not dyadic. For its four paid nonlinear trees (in the order \(\mathbf c^{\odot2},\mathbf c^{\odot3},CA\mathbf c,A\mathbf c^{\odot2}\)), the conditional energy squares are respectively
\[
                  11/68,\quad211/153,\quad80/153,\quad3/17 .
\]
Nevertheless the exact phase second moments all vanish. Every output weight rounds with the same relative error, while all matrix entries are dyadic. In the coefficient order \((b_1,b_2,b_3,b_4,a_{21},a_{32},a_{43})\), the direction \((1,1,1,1,0,0,0)\) is exactly six times the first chain-gradient row minus three times the second plus the fourth. It therefore has zero projection onto the chain kernel. The finite residual in (6) vanishes identically as well.

For comparison, the SSPRK3 output weights also round by a common relative factor and all its paid normalized elementary weights change by the same amount. Its elementary-weight **shape differences relative to the chains** therefore vanish exactly. Yet the Euclidean regression residual in (5) is nonzero: the bush's three isotropic multipliers are
\[
                  -63/61,\quad201/122,\quad10/61 .
\]
Their sum is \(95/122\), so subtracting the predicted chain changes from the common output scaling leaves \(27/122\) times that scaling. The actual normalized relative rounding of these weights alternates between \(\pm1/2\), giving the exact square \(729/59536\) above. This is a concrete reason not to identify a Euclidean regression residual with an invariant notion of actual nonlinear shape error.

## 4. Interpretation

The conditional derivative norm is meaningful when coefficients are intentionally adjusted subject to fixed scalar stability and/or lower-order conditions. Its duality theorem and the exact constrained perturbation examples remain valid. The conditional Gaussian energy has the precise interpretation (2) under its noise model.

But a precision-independent energy ranking does not determine deterministic coefficient rounding, even in this small positive order-two family and even on complete phase averages. Since actual coefficient errors usually have non-isotropic, correlated precision-dependent phases, assigning a chain-explained and a remaining component when the chain response is nonzero depends on a regression model. Only on the exact kernel \(C\delta=0\) does every such subtraction agree.

The evidence is therefore against treating the conditional energy as an unconditional intrinsic RNE predictor. A format-specific covariance or the actual signed rounding phases can be informative, but those are additional precision-dependent data. The result is a diagnostic limitation, not a broad application-performance claim: there are no new ODE systems, trajectory solves or empirical fit. The exact script reproduces the full rational phase comparisons, the finite residual checks in (6), the closed form (8), and the vanishing paid shape differences on the two coherent-output-scaling controls.

## 5. Incorporating the binary half-ulp amplitudes

A more specifically motivated noise model uses the actual binary rounding amplitude of each coefficient. For the high precisions above, define a diagonal matrix by
\[
 D_{\alpha\alpha}\coloneqq
 \begin{cases}
 0,&x_\alpha\text{ dyadic (exactly representable)},\\[2pt]
 2^{\lfloor\log_2|x_\alpha|\rfloor}/|x_\alpha|,&\text{otherwise}.
 \end{cases}
\tag{9}
\]
Then the normalized relative error in (4) belongs to the box
\(|(\delta_q)_\alpha|\le D_{\alpha\alpha}\), by the binary half-ulp bound. Write \(\boldsymbol\delta_q=D\boldsymbol\xi_q\) with \(|(\xi_q)_\alpha|\le1\), taking zero in the exact coordinates. If independent uniform absolute rounding phases were a good approximation, the standardized coordinates would have variance \(1/3\). The corresponding Gaussianized conditional energy square, before that common variance factor, is
\[
               J_t D\,P_{\ker(CD)}\,D J_t^\top .
\tag{10}
\]
The associated regression residual is obtained exactly as in (3)–(5), on the scaled gradient rows \(J_tD,CD\). Dependent constraint rows are discarded after scaling. This choice uses format and coefficient information, not an ODE or fitted regression.

The replay computes (10) and the corresponding deterministic residual over the same full phase periods. In the positive order-two grid, 10 of the 32 methods have no nonzero conditional direction on the error-active coefficient support, leaving 22 nonzero energy squares and second moments. All pair comparisons give 420 concordant, 31 discordant and 45 ties. Restricting to the 22 methods with nonzero moments gives 200 concordant and 31 discordant. The reversals still include the exact pair

| \(x\) | Energy square (10) | Corresponding phase second moment |
|---|---:|---:|
| \(10/13\) | \(1500/12187\) | \(34338600/1930798597\) |
| \(9/13\) | \(59049/676196\) | \(13446883953/371508337213\) |

The second has about twice the deterministic second moment despite the smaller energy square. The improved concordance obtained by including amplitudes compares a **different regression residual**; it is not evidence of improved prediction on an unchanged error target.

Moreover every standard control in Section 3, including all tested paid nonlinear weights of classical RK4 and the \(3/8\) rule, has zero energy (10) and zero corresponding first-order phase residual. This occurs because the chain gradients determine all directions on the non-dyadic error-active coefficient support: \(\ker(CD)\) contains no direction visible to \(J_tD\). It does not mean their actual coefficient rounding preserves the nonlinear order conditions, since their observed chain residuals need not vanish. In these controls the format-specific conditional energy is therefore not a discriminating ranking at all.

The same distinction remains: conditioning on preservation of a specified set of weights is a legitimate mathematical question, while ranking the errors of unconstrained floating-point storage is a different question. The practical evidence here does not justify adding either of these conditional energies as a default unconditional error score.
