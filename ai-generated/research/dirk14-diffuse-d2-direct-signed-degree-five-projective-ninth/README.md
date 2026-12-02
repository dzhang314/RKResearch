# A rank-safe projective ninth condition in the degree-five chart

The two genuine remaining high comparisons can be chosen without dividing by the linear coefficient of the paired numerator remainder. This allows a change of which marked axis is independent. The test uses the genuine quadratic cofactor and real nonzero pair of remainder coefficients. It applies to the conditional restored projected targets and does not prove any ninth or order bound.

## Independent quotient representatives

Use the signed actual input $h=g/\lambda$ and $\lambda(Y)=1+sY+qY^2$ with $q\ne0$. As polynomials in $Y$,
$$
 P_4=\lambda P_2\oplus\langle 1,Y\rangle
$$
by Euclidean division by the degree-two cofactor. Thus the three paid marked inputs and the two raw inputs $h,hY$ give $W_8$ with no guard on the lower coefficient $s$. Keep the [degree-five paired input](../dirk14-diffuse-d2-direct-signed-degree-five-quartic/README.md) $p_\star=h\Gamma$ on the pre-anchor bank. Normalize its remainder in the stage variable:
$$
 \Gamma(\eta Y)=\lambda(Y)Q(Y)+\gamma_0+\gamma_1Y .
$$
Here $Q\in P_2$ because the actual paired numerator is quartic. The constant and linear coefficients are the actual remainder, not a fitted direction. At the origin the unweighted pairing extends by both sides being zero, so the equation also holds after multiplication by the signed weights.

For each input, the prescribed output is the unique one that retains the true first-eight values and kills the three old projected tests $U'=\langle F',XF',F\rangle$ after subtracting any scalar primitive. The unique completion refers only to the three remaining pre-anchor sites and requires the actual three-by-three allocation square. The paired input has degree five. Its actual primitive also kills $U'$ by the exact old orientation and the ordinary scalar moments through degree thirteen. Indeed $\deg((Jp_\star)U')\le12$ and the excluded old and anchor clocks are zeros of each test. Therefore the two prescribed outputs for this single input coincide by uniqueness. The original outputs at the proposed ninth coincide by the literal input equality and linearity of that true row. After subtracting the already paid scalar and three marked terms, the original high mismatches satisfy
$$
 \gamma_0\Delta_h+\gamma_1\Delta_{hY}=0.
$$

In the regular $\gamma_0^2+\gamma_1^2>0$ case define the real signed discrepancy
$$
 \mathfrak H=\frac{\gamma_1\Delta_h-\gamma_0\Delta_{hY}}{\gamma_0^2+\gamma_1^2}.
$$
Then $(\Delta_h,\Delta_{hY})=\mathfrak H(\gamma_1,-\gamma_0)$ exactly. A live literal ninth therefore pays the required high projected comparisons if and only if $\mathfrak H=0$ **and** its separate actual scalar-six discrepancy is zero. This equivalence is valid when $\gamma_1=0$ and $\gamma_0\ne0$; an $h$ equality alone is then automatic, not a new high check. At $\gamma_0=\gamma_1=0$ the lower input rank drops, and this formulation does not decide the original equations. It makes no use of $\lambda$ on the old unobserved rows and makes no whole-tableau conclusion.

## Original signed replay

The executable replays the original marked square and seven literal scalar actions (including the released scalar-six) at each of the three ninth choices of the exact positive exterior eight and each of the [two exact negative eights](../dirk14-diffuse-d2-direct-signed-degree-five-negative-eights/README.md). It computes the genuine old three-site allocation in the unreduced physical units for $h,hY$ and scalar-six independently. All nine literal low rows have live pivots; the projected $\mathfrak H$ satisfies $|\mathfrak H|>.007$ and the physical normalized scalar-six difference has absolute value $>3$ at every one. The signs of $(\mathfrak H,\Delta_6)$, in increasing candidate receiver order within each fixed eight, are:

- positive scale: $(+,+),(+,+),(-,+)$;
- first negative scale: $(+,-),(-,+),(+,-)$;
- second negative scale: $(-,+),(+,-),(+,-)$.

These are fixed-fixture checks only, not proofs of signs once true clocks move.

Use Python FLINT 0.9.0 and SymPy:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
