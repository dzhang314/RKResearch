# Three literal ninths and an independent projected sixth-degree obstruction

Keep the [exact direct signed eight](../dirk14-diffuse-d2-direct-signed-paid-eight/README.md) fixed, including its two measured old sites $1,b$ and its final reverse anchor $a$. There are three eligible new receivers before $a$. Each admits the actual next low row, but none has the required sixth-degree scalar action for the specified old projection. These are separate results. Neither excludes other anchor designations or any moved early row.

## Original ninth

Write $F_6$ for the first six donor hull in normalized $Y$, and let $r_j$ be the actual $Y^j g$ interpolants there, $j=0,1,2$. For a candidate ninth clock $t$, the only three eligible extra taps are the actual seventh, eighth and self, at $\tau,y_8,t$. In the three marked equations their coefficients are $z^j g(z)-r_j(z)$ at those three physical donors. The right sides are the exact continued marked targets minus the actual six-scalar remainder action. Every resulting three-by-three square is strictly live, with determinant $>100000$ in the normalized units here. Solving it and the earlier six-site Vandermonde square gives a literal lower triangular ninth.

The true scalar sixth-degree read is again derived from $Y^6=F_6+r^*$, $\deg r^*\le5$: the three actual extra taps act on $F_6$, and the paid scalar action gives the remainder. With the genuine signed weights this independently replays the 7 scalar and 3 marked comparisons on each of the three possible ninths. Thus each isolated nine-prefix carries 63 scalar and 27 marked comparisons including its verified earlier eight.

## Additional old projection

For this separate test assume the [old projected sixth-degree condition](../dirk14-diffuse-d2-nonlinear-g-seven-projected-d6/README.md) $D_6\perp U'$ with $U'=\langle F',XF',F\rangle$ and $F=((X-1)(X-b)(X-a))^2$. This is the original fixed restored decoder projection, not a conclusion of the low rows.

The actual earlier seven supply a degree-five ratio numerator $T_6$ over the affine factor $1+sY$. Its continued scalar residual $w g T_6/(1+sY)$ already kills $U'$ at the ten proper pre-anchor sites: divide each test by $(X-1)(X-b)(X-a)$ and use the signed ten-site leading-cardinal sum (numerator degree at most $5+3=8$). The true eighth adds its independently paid nonzero correction. The remaining three pre-anchor sites are the only places where further scalar-six values may be assigned; $U'$ vanishes on the actual last anchor. Their exact three-by-three evaluation square is live, so it fixes all three corrections uniquely.

For the three eligible physical ninth clocks in increasing order, the true ninth output minus this required projected output is respectively in
$$
 (-991,-990),\qquad(12550,12551),\qquad(109327,109328).
$$
In particular none of the three original low ninth rows can simultaneously pay the retained old projected scalar-six condition on these fixed data. A later row does not change that unique allocation. This does not claim full order for a literal nine-prefix, nor a uniform width restriction.

Requires Python 3, SymPy and python-flint, with the exact pinned direct signed eight.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python3 -B replay.py | diff -u expected.txt -
