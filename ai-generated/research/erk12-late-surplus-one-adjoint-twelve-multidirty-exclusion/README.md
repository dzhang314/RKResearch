# An interior three-point donor forces a single forward quadratic-defect clock

**Twelve-clock theorem.** Consider an order-twelve explicit real tableau with nineteen stages in the neutral, aligned late-surplus, full-spread chart, with a single adjoint escape of head length one and a single-clock second adjoint. Suppose an interior compensated donor has exactly three nonzero recipient-clock pools. If there are twelve distinct numerical stage abscissae, the forward quadratic defect is nonzero only at the stage-two abscissa.

**All clock counts.** Such a donor forces at least eleven abscissae: seven fixed, its three Gaussian nodes, and the reflected half clock. There are at most fifteen by the [local-rank theorem](../erk12-late-surplus-one-adjoint-neutral-order-six-prefix/README.md). The [eleven](../erk12-late-surplus-one-adjoint-eleven-multidirty-exclusion/README.md), [thirteen](../erk12-late-surplus-one-adjoint-thirteen-multidirty-exclusion/README.md), and [fourteen](../erk12-late-surplus-one-adjoint-fourteen-clock-resonance/README.md) cases already require a single defect clock; the [fifteen-clock case](../erk12-late-surplus-one-adjoint-fifteen-clock-gauss-exclusion/README.md) is impossible. Thus the conclusion holds throughout this minimal-donor chart. It does not assert that the defect has just one nonzero *stage*, exclude tableaux with a single defect clock, or settle the unrestricted 19–20 stage interval.

## The first nonzero clean row and the donor determine the defect polynomial

Suppose the twelve-clock tableau has more than one dirty abscissa, where a dirty stage has nonzero quadratic defect \(d_i=(A\mathbf c)_i-c_i^2/2\). On dirty stages the values \(d_i\) are given by one quadratic-or-lower polynomial \(P(c_i)\), with \(P(0)\ne0\). The [two-mixed exclusion](../erk12-late-surplus-one-adjoint-twelve-two-mixed-exclusion/README.md) gives exactly three abscissae carrying both statuses. Write \(M\) for these labels. The fifteen local feature dimensions are now exhausted by numerical clock and status, so every feature through grade six is constant at a given clock and status. The localized compensated output at each fixed label has zero dirty mass and nonzero clean mass. Consequently each clean stage at a fixed abscissa is individually truthful through grade six.

At least two nonzero nonfixed clean labels must occur before the first positive clean fixed stage. Indeed, with no such predecessor the clean stage of positive clock \(v\) forces \(\int_0^v x^jP(x)\,dx=0\) for \(j=1,2,3\), contradicting \(\int_0^v xP(x)^2\,dx>0\). With just one, the [three-moment determinant](../erk12-late-surplus-one-adjoint-thirteen-clock-mixed-recipients/README.md) is nonzero for every real nonzero ratio of this predecessor clock to \(v\). This argument uses only the stated stage identities and individual truthfulness, not thirteen abscissae. In particular the first nonzero clean clock \(w\) is nonfixed. There are at least nine clean labels in total (all seven fixed ones plus the two nonfixed ones), so the fifteen distinct clock/status pairs leave at most six dirty labels.

Let \(S\) consist of the purely dirty Gaussian labels of the minimal donor. Each receives its prescribed nonzero Gaussian transfer. The total dirty transfers include at least five nonzero labels, at least two mixed labels are off the Gaussian triple, and all net transfer outside that triple is zero. Therefore \(2\le |S|\le3\). Every label in \(M\cup S\) is dirty. Any additional dirty label must be the known half clock or the one otherwise undetermined twelfth abscissa \(\xi\): every fixed label carries a clean stage, and every purely dirty Gaussian is already counted. A Gaussian outside \(S\) may be clean or mixed. We retain all admissible cases, including cancellations at mixed sites.

Two original rows now give equations on the three coefficients of \(P\). At the first nonzero clean stage, the input \(C(P(\mathbf c)-\mathbf d)\) vanishes on all predecessors; its primitive evaluated at \(w\) must vanish. In the minimal donor's four marked dirty-transfer equations, multiply by the cubic vanishing on \(M\) to eliminate all unknown mixed transfers. The two equations are
\[
 \begin{split}
       6P_0+4wP_1+3w^2P_2 &=0,\\
       \sum_{g\in S}\omega_g P(g)\prod_{v\in M}(g-v)&=0,              \tag{1}
 \end{split}
\]
where the three Gaussian weights are proportional to \((5,8,5)\). Neither the weights of individual stages nor the unobserved transfers have been specialized.

For each of the 25 choices of the interior donor and half index, eleven clock values lie in an explicit degree-eight number field \(K\). For a chosen \(M,S,w\), both rows in (1) are polynomial in \(\xi\). Their cross product gives a projective representative of \((P_0,P_1,P_2)\) **at every** possible \(\xi\): its first component is a nonzero polynomial whose degree is preserved at the chosen place above \(10,000,019\), and the gcd of all three reduced components is one. A common characteristic-zero root would first be integral by the first component, and then give a common root after reduction. The computation covers all 31,200 configurations. Degree checks take place in \(K[\xi]\), including any identically zero components.

## The first four dirty stages give two further, independent requirements

By the [three-predecessor exclusion](../erk12-late-surplus-one-adjoint-twelve-three-before-exclusion/README.md), four distinct dirty labels precede \(w\). For the first three, let \(s_1,s_2,s_3\) be their elementary symmetric functions. The [fourth-dirty determinant](../erk12-late-surplus-one-adjoint-thirteen-five-dirty-finite/README.md) gives the necessary equation
\[
     2s_1P_0^2P_2+s_2P_0P_1P_2-2s_3P_0P_2^2
                       +s_3P_1^2P_2+P_0^2P_1=0.                     \tag{2}
\]
The eleven-clock exclusion already rules out four known values for \(w\) and the first three dirty labels: its test did not involve the fourth label. We therefore require that one of these first three labels or \(w\) be \(\xi\). We allow every dirty ordering not starting at zero, including dirty zero later, and admit \(w\) among the first four labels whenever \(w\in M\).

For each ordered initial triple, we impose the [actual first-three row determinant](../erk12-late-surplus-one-adjoint-thirteen-five-dirty-variable/README.md), with no unknown physical row replaced by prescribed coefficients. If both this inlet and (2) still permit a candidate, let \(x_1,x_2,x_3,x_4\) be the four chosen dirty abscissae. The [four-point divided difference](../erk12-late-surplus-one-adjoint-thirteen-five-dirty-variable/README.md) must vanish: the four columns formed by evaluating
\[
 P(x),\quad xP(x),\quad x^2P(x),\quad \int_0^x yP(y)\,dy
\]
on those four original clocks are linearly dependent. This requires only strict triangularity and the identified third- and fourth-grade stage identities. The first three stage labels need not each occur just once.

## Exact exhaustion and the exceptional leading coefficient

After (1), the left side of (2) is a univariate polynomial over \(K\). For 368,799 initial sets its degree is preserved at the chosen place. The degree bound follows term by term from (2), using the **checked characteristic-zero degrees** of the symmetric functions and the cross-product components. At two apparent degree drops the lower degree is verified directly in \(K[\xi]\). The remaining polynomial has unit leading coefficient at that place. Thus any proposed true twelfth clock on these sets is integral.

Only clock collisions, a zero constant coefficient \(P_0\), and zero amplitudes at genuinely dirty labels are forbidden. To remove a modular gcd with one of these guards, the replay computes the *monic* gcd in \(K[\xi]\) and verifies that it has exactly the modular degree, then divides there. This is sufficient: after making the current determinant monic, each monic characteristic-zero factor is integral at the place. The reduced exact gcd must therefore be the modular gcd when the two degrees agree. This argument applies at each of the 133,285 exact factor divisions; no modular guard alone is used to discard a characteristic-zero solution.

There is one genuine leading-coefficient failure modulo the selected prime. Instead of claiming integrality, we compute the gcd of (2) and the first-three inlet **entirely over \(K\)**: it is a nonzero constant in all six orders. On the other sets the replay computes 2,105,494 inlet gcds after reduction. Only 150 four-point determinants are needed, and each final gcd is one. This excludes the three-mixed case and proves the twelve-clock theorem.

Run the shared verifier `python3 ../../tools/verify-inputs-v1.py .` at revision `0a2ba11be6c558fc3bb2c641fe80586041818df7`, then `python3 check.py | diff -u check.expected.txt -` using SymPy and python-flint 0.9.0. The latter supplies exact univariate polynomials over \(K\); complex or real floating-point computation is not used. This is a written proof and exact arithmetic certificate, not a new Lean result.
