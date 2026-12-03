# The h-only exterior ninth moves with the actual oriented old pair

At the [exact exterior h-only ninth](../dirk14-diffuse-d2-direct-signed-degree-five-ninth-h-only/README.md), the lower equations and the actual $h$ equality extend locally as the old pair moves. The separate scalar-six discrepancy and the paired degree-six coefficient both have live derivatives. This is a new real local freedom, not a ninth with both high equalities.

Fix the actual sixth clock $t_6=39/5$ and its previously certified real height branch. Keep $\tau,d,y,\eta,x$ for the normalized seventh clock, its self, the normalized eighth, the physical scale, and a physical ninth receiver. Use the following six equations, with $a$ an external actual old clock:
$$
 100\,\delta_8=0,\quad KT(a)=KT(b)=KT(x)=0,\quad
 \widetilde{\Delta}_h=0,\quad \chi(a,b)=0 .
$$
Here $\delta_8$ is the original signed eighth mark determinant; the other original scalar equation was used to determine the eighth height. $T$ is the scalar receiver factor before its two old roots are removed. $\widetilde{\Delta}_h$ is the full-donor division of the true $h$ comparison. The final equation is exactly the [cross-product old orientation](../dirk14-diffuse-d2-direct-signed-degree-five-transverse-old-orientation/README.md), with the changing leading coefficient of $p_\star$ in its numerator. The equality $\widetilde{\Delta}_h=0$ is the actual $h$ equality under the existing separated-site guards. It is not identified with the other high directions once the old pair changes.

These analytic equations use all six Jacobi coefficients for $T$ at a moving old pair, not a frozen quartic endpoint condition. The two genuine earlier self/mark pivots, the quadratic-cofactor denominator in this nonpolar reference, the simple scalar sites, all weight and allocation divisors, the old restore guards, and the actual ninth tap determinant are live there by the pinned literal replay. They stay live in a sufficiently small neighborhood. The reference pays the five previous equations directly and $\chi=0$ by its exact old orientation.

The outward Jacobian in $(\tau,d,y,\eta,x,b)$ has determinant in $(2.0759,2.0760)10^{-16}$. The real implicit-function theorem therefore gives a local analytic branch through the reference that continues the scalar rule, the literal eight, and the literal low plus $h$ ninth. The relative old motion satisfies $db/da\in(14.894,14.895)$. Multiply the divided scalar-six residual by the actual factor $F_6(x/\eta)(x/\eta-\tau)(x/\eta-y)/\mathcal I(x)$ before differentiating. Along the branch the genuine scalar-six residual has value in $(-103.725,-103.724)$ and derivative in $(-193692,-193691)$; the normalized residual derivative is instead positive. Both the normalization and its derivative are included. The true paired scalar leading coefficient $c_7/c_6$ has derivative in $(1117,1119)$; hence the branch leaves the degree-five stratum. No sign change or even continuation to a prescribed nonzero distance follows from these pointwise tangent bounds.

Use Python FLINT 0.9.0 and SymPy:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
