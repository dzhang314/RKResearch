# Four absolute-stability scores for six-stage order-five ERK

For the real six-stage explicit tableaux of ordinary order five, the entire polynomial family
\begin{equation}
 R_\alpha(z)\coloneqq \sum_{j=0}^{5} z^j/j!+\alpha z^6,\qquad \alpha\in\mathbb R,
\end{equation}
is [realizable](../erk-five-six-stage-stability-polynomial-realization/README.md). We maximize negative-real reach, imaginary-axis reach (half length), radius of a left half-disk centered at zero, and radius of a disk centered on the negative real axis tangent to the imaginary axis at zero. The axis intervals must start at zero and have no unstable gaps.

**Theorem.** The four-score Pareto set, in the coordinate \(\alpha\), is \([\alpha_R,\alpha_D]\cup(1/720,\alpha_I]\). Each endpoint below is specified exactly in the proof. Each row has a unique maximizing parameter.

| Score | Maximum, rounded | Maximizing parameter, rounded |
|---|---:|---:|
| Negative-real reach | 6.2624928004 | \(\alpha_R=0.00072559042017\) |
| Tangent disk radius | 2.3766214193 | \(\alpha_D=0.00084500463\) |
| Imaginary-axis reach | 1.4913201862 | \(\alpha_I=0.008552026264\) |
| Left half-disk radius | 1.4913201862 | \(\alpha_I=0.008552026264\) |

This is a statement about the four region scores, not about a tableau-dependent roundoff objective.

## Negative-real reach

For \(x>0\), \(-x\) is stable exactly when \(L(x)\le\alpha\le U(x)\), where
\begin{equation}
 U(x)\coloneqq \frac{1-T_5(-x)}{x^6},\qquad
 L(x)\coloneqq U(x)-2/x^6,\qquad
 P(x)\coloneqq x^4-10x^3+60x^2-240x+600 .
\end{equation}
Here \(T_5\) is the degree-five Taylor polynomial of the exponential. Differentiation gives \(U'=-P/(120x^6)\) and \(L'=(1440-xP)/(120x^7)\). The identities
\[
 P=(x^2-5x+10)^2+15x^2-140x+500,\qquad
 (xP)'=5[(x-2)^4+12(x-2)^2-16(x-2)+24]
\]
make both \(P\) and \((xP)'\) positive. Thus \(L\) has its unique maximum \(\alpha_R\coloneqq L(m)\) at the positive root \(m\) of \(mP(m)=1440\). The exact interval check gives \(\alpha_R>0\). Since \(U\) decreases from infinity to zero and \(U(m)>\alpha_R\), the unique solution of \(U(x)=\alpha_R\) exceeds \(m\). This solution is the reach at \(\alpha_R\); below \(\alpha_R\) the reach is less than \(m\), and above it the reach \(U^{-1}(\alpha)\) strictly decreases.

## Imaginary reach and half-disk

The imaginary part of \(R_\alpha(iy)\) is \(y(1-y^2/6+y^4/120)\), independent of \(\alpha\). It is increasing from zero through an isolated crossing of one at \(r_I\in(1.491320186226,1.491320186227)\), since its derivative \(1-y^2/2+y^4/24\) is positive there and for smaller \(y\ge0\). A longer stable imaginary interval is impossible. To reach \(r_I\), the real part there must vanish, giving
\begin{equation}
 \alpha_I\coloneqq (1-r_I^2/2+r_I^4/24)/r_I^6 .
\end{equation}
Writing \(w=y^2>0\), the normalized imaginary defect is
\begin{equation}
 \frac{|R_\alpha(iy)|^2-1}{w^3}
 = (1/360-2\alpha)+(\alpha-1/960)w+(1/14400-\alpha/12)w^2+\alpha^2w^3.
\end{equation}
At \(\alpha_I\) it vanishes at \(w=r_I^2\) and is strictly increasing up to that point: the exact certificate verifies that the quadratic coefficient is negative and that the linear coefficient plus twice the quadratic coefficient times \(r_I^2\) is positive. Thus the entire diameter of the proposed half-disk is stable.

On the left arc of radius \(r_I\), put \(x=-\cos(\arg z)\) so \(0\le x\le1\). Set \(q_j=r_I^j/j!\) for \(j\le5\) and \(q_6=\alpha_I r_I^6\). The arc defect has the polynomial representation \(\sum_{j,k}q_jq_k C_{|j-k|}(-x)-1\), with \(C_l\) the Chebyshev polynomials. Its constant term vanishes at the imaginary contact. After dividing by \(x\), the six Bernstein coefficients on \([0,1]\) are strictly negative by the replay. The arc and diameter are stable, so the maximum modulus principle bounds the whole half-disk. The upper bound and uniqueness for the half-disk follow from those for its imaginary diameter.

## Tangent disk

For disk diameter \(x\), parametrize its upper circular boundary by
\begin{equation}
 z\coloneqq -xt+ix\sqrt{t(1-t)},\qquad 0\le t\le1 .
\end{equation}
Write \(k=120\alpha\), \(F_0=|120T_5(z)|^2-14400\), and define \(D\) by \(x^6t^3D=2\operatorname{Re}(120T_5(z)\overline{z}^6)\). The replay constructs the integer polynomials \(F_0,D\) by the recurrence for \((z^n+\overline{z}^n)/x^n\), whose initial values are \(2,-2t\) and whose recurrence coefficients are \(-2t,-t\). The scaled boundary defect is \(F_0+kx^6t^3D+k^2x^{12}t^6\). For \(x,t>0\) its minimum over \(k\) is \(M/4\), where
\begin{equation}
 M\coloneqq 4F_0-D^2 .
\end{equation}
The replay certifies the unique zero of \((M,\partial_t M)\) in the box of radius \(10^{-10}\) about \((4.753242838599,0.844493830452)\), by a contraction with center displacement below \(10^{-12}\) and derivative norm below \(0.000033\). Let \((x_*,t_*)\) denote this root and use \(k=-D(x_*,t_*)/(2x_*^6t_*^3)\) to define \(\alpha_D=k/120\).

At this diameter and parameter the boundary defect vanishes at zero and has a double root at \(t_*\), from the two equations and the minimizing choice of \(k\). The exact Bernstein coefficients of the quotient by \(t(t-t_*)^2\) are all negative on \([0,1]\). The disk is stable by the maximum modulus principle. Strict convexity in \(k\) at the nonzero contact proves that no other parameter admits this disk. Any larger tangent disk contains the contact in its interior. Equality in the modulus bound there would force \(R_\alpha\) to be constant, so no larger tangent disk is possible.

## Why these and only these parameters are undominated

At any fixed radius, the feasible parameters form an interval: each pointwise constraint on \(\alpha\) is convex. Each score is therefore nondecreasing up to a maximizing parameter and nonincreasing after it.

The tangent radius is strictly increasing up to \(\alpha_D\). Every parameter has some positive tangent radius: near the origin \(|R_\alpha(z)|^2\le1+2\operatorname{Re}z+C|z|^2\), and on a tangent disk \(|z|^2\le-2r\operatorname{Re}z\). For any \(\alpha<\alpha_D\), blend it with \(\alpha_D\). Strict convexity of the squared modulus makes every boundary inequality on the old maximal disk strict except at zero. Compactness allows a small increase in radius away from zero. Near zero the unscaled boundary defect has leading term \(-2xt\), uniformly for diameters near the old positive diameter, so the small increase works there too.

The imaginary reach is zero at every \(\alpha\le1/720\), by the constant term in the normalized defect (or its positive linear term at equality). The half-disk radius then also vanishes. For \(1/720<\alpha\le\alpha_I\) the imaginary reach is positive and strictly increasing. Indeed \((1-w/2+w^2/24)/w^3\) strictly decreases to \(\alpha_I\) on \(0<w\le r_I^2\). Thus increasing \(\alpha\) in this range reduces the squared real part, strictly for \(0<w<r_I^2\), without changing the imaginary part. At the old limiting endpoint the constraint becomes strict, so the interval extends.

Below \(\alpha_R\), \(\alpha_R\) improves the real score, also improves the tangent score, and has the same two zero scores. Above \(\alpha_I\), \(\alpha_I\) dominates by monotonicity and the strict improvement in real reach. On \((\alpha_D,1/720]\), \(\alpha_D\) dominates since the two imaginary scores are zero. Within either claimed interval, a larger parameter loses real reach and gains either tangent radius or imaginary reach. Between the intervals, the real and imaginary reaches trade in opposite directions. This proves the exact Pareto set.

## Tableau sensitivity at fixed \(\alpha\)

For the realization with \(c_3=u,\ c_4=v=240\alpha/(2-5u)\), hold \(\alpha\ne0\) fixed. The stage-4 internal residual polynomial in direct Butcher form is the fourth entry of \(z\mathbf b^{\mathsf T}(I-zA)^{-1}\). Its cubic coefficient is
\[
 b_6a_{65}a_{54}=\frac{2\alpha}{v^2(v-u)}\ \sim\ -\frac{u}{1152\alpha}.
\]
The equality follows by dividing the known length-six product for \(\alpha\) by \(a_{43}a_{32}a_{21}=v^2(v-u)/2\). A third divided difference at four fixed distinct points of any fixed nonempty stable interval bounds this coefficient by a constant times the maximum modulus there. Thus stage-residual gain, and any benchmark that includes that gain multiplied by a weight at least one, can diverge even at fixed region scores. Also, on \(x'=1,\ w'=x^5\) from zero, the one-step \(w\)-error is \(-h^6(u+v-1)/120\), by the verified six-vertex bush residual. It grows without bound along this family even in exact arithmetic.

Run `node replay.js` for the outward-rounded BigInt interval certificate. The decimals in the transcript are for orientation; all inequalities checked by the script use integer bounds. This packet is a mathematical proof with exact numerical certificates, not a Lean formalization.
