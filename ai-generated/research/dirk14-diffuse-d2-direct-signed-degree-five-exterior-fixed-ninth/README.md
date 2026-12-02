# Each ninth fails on the fixed exterior degree-five prefix

Keep the entire [exterior degree-five scalar and eight-row prefix](../dirk14-diffuse-d2-direct-signed-degree-five-exterior-eight/README.md) fixed. Use the restored projected targets $D_j\perp U'$ and $MW_8\perp U'$ before the last anchor, where $U'=\langle F',XF',F\rangle$, $F=B_3^2$, and $B_3=(X-1)(X-a)(X-b)$. The only possible ninth labels for this topology are the three already isolated roots other than $a,b$. All three have a live literal low row, but none matches either of the two required high targets. This excludes only this fixed geometry and target protocol.

For each output use its actual first six proper values through the seventh row, dividing by the live base $h=g/\lambda$ to fit a polynomial of degree at most five. For the $h$ action use the action itself; for scalar-six use its actual difference from the primitive $Y^7/7$. The signed cardinal identity makes both such baselines orthogonal to $U'$ on the full pre-anchor bank. Replacing the eighth with its actual value then gives a uniquely required shift on the three remaining proper sites. The determinant of the original three-test evaluation matrix on those sites lies in $(3.79,3.80)\cdot10^{-7}$, so there is no further projected choice of either target.

The literal ninth taps are determined by its live marked $3\times3$ square on the seventh, eighth and current self after the six earlier scalar taps have been eliminated. Its three marks and six original scalar outputs follow from the square. Its released scalar-six action is obtained independently by acting on the actual first-six hull. The replay checks all ten original comparisons for each receiver by the actual causally weighted row.

Write $\Delta_h,\Delta_6$ for the normalized actual-minus-required $h$ action and scalar-six residual. In increasing ninth-clock order:

| Candidate clock near | $\Delta_h$ | $\Delta_6$ |
|---|---:|---:|
| $.09079$ | $(-8.160,-8.158)$ | $(3.297,3.298)$ |
| $.54133$ | $(-28.465,-28.464)$ | $(14.534,14.535)$ |
| $.92496$ | $(1378.5,1378.6)$ | $(240.08,240.10)$ |

The checker also reconstructs the exact dependency with the omitted $hY^4$ output, which contains no scalar-six term in this degree-five stratum. In fact $\Gamma=\lambda(X/\eta)Q+\alpha+\beta X^4$ with $Q\in P_2$ and $\beta\ne0$, by the live linear remainder of $X^4$ modulo the genuine quadratic. Its scalar partner $p_\star=h\Gamma$ has degree five. Its projected primitive, the known scalar and mark equalities, and the live three-site allocation give
$$
\alpha\Delta_h+\beta\eta^4\Delta_{hY^4}=0.
$$
This is a consistency check on the choice of two independent high targets, not a way to waive scalar-six.

Run the usual exact replay using Python FLINT 0.9.0 and SymPy:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
