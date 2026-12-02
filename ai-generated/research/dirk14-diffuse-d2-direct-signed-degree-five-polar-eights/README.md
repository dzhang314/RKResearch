# Two separated actual eighths on the auxiliary-pole seventh branch

The old auxiliary seventh divisor $E=0$ is not just compatible with a local seventh. It admits two positively scaled, signed real interior attachments with the eighth's true chronological row. Each has a live genuine **negative** quadratic cofactor coefficient, all fourteen distinct scalar clocks in $[0,1]$, and all eighty original reverse comparisons. The roots are not physical clock collisions. No ninth or full order is asserted.

Use the [undivided seventh reduction](../dirk14-diffuse-d2-direct-signed-degree-five-quadratic-seventh-scale/README.md) with the original exact first-six bank and the interior degree-five old pair. Here $\tau$ moves, and $d_7$ is selected by one of the two simple radical branches of $E(d_7)=0$. The reduced actual determinant and height stay live, so $s=-1/\tau$ but the true $\lambda(\tau)=q\tau^2$ is nonzero. The [fixed polar seventh](../dirk14-diffuse-d2-direct-signed-degree-five-polar-seventh/README.md) was a separate example.

## Divide the mark columns by the whole preceding hull

The true scalar equations are the scale-first $\Psi(\eta)=0$ and the choice of one physical eighth root $x$ of the remaining quartic $R_4=KV/((X-a)(X-b))$, constructed from the six already paid proper heights. Set $y=x/\eta$. Keep the genuine sixth-donor mark interpolants $r_j$, continued numerators $U_j$, and divided cardinal integral $\mathcal I_Y(Y)=\mathcal I(\eta Y)$. Then the literal current mark column and right-hand side after multiplication by $\mathcal I_Y$ are the polynomials
$$
 D^*_j=K\eta Y^{j+1}\lambda-\mathcal I_Y r_j,\qquad
 A^*_j=K\eta Y U_j-\mathcal I_Y Jr_j,\quad j=0,1,2.
$$
Both are multiples of the original first-six hull $F_6$, by the actual first-six mark and scalar actions. At the paid seventh their evaluations are $\mathcal I_Y(\tau)\Delta_\tau$ and $\mathcal I_Y(\tau)d_7\Delta_\tau$. Hence their remainders modulo $F_7=(Y-\tau)F_6$ are $F_6$ times scalar multiples of that same original column $\Delta_\tau$. The discarded remainders do not contribute to a determinant with first column $\Delta_\tau$.

Therefore the genuine eighth mark determinant, at live separated $y$, is exactly
$$
 \left(\frac{F_7(y)}{\mathcal I(x)}\right)^2
 \det\big[\Delta_\tau,\ (\operatorname{quot}_{F_7}D^*)(y),
                          \ (\operatorname{quot}_{F_7}A^*)(y)\big].
$$
The contraction uses this last determinant, not a small raw residual from a coincident earlier clock. At the enclosed roots the original two-mark square is live, so it determines the seventh tap and eighth self; the remaining mark follows from the determinant. The lower scalar square supplies the other six taps. This argument does not promote any root with $F_7(y)=0$.

## Real existence and original replay

Each box has an exact dyadic nonsingular preconditioner, outward infinity row sum $<10^{-6}$, and strict inclusion at radius $10^{-42}$. The other three unused proper roots are isolated separately near $.401,.798,.936$. The bounds below apply at the exact enclosed solutions, with the original signed weights:

| Quantity | First branch | Second branch |
|---|---:|---:|
| $\tau$ near | $2.0101608700$ | $2.1194317310$ |
| $\eta$ near | $.07130192968$ | $.06415754687$ |
| physical $x_8$ near | $.06189553252$ | $.17562150051$ |
| $d_7$ near | $.3373391663$ | $1.290335110$ |
| quadratic coefficient $q$ near | $-.2192933306$ | $-.2080004062$ |
| $F_7(y)$ | $(.01341,.01343)$ | $(-125.71,-125.69)$ |
| seventh tap of eighth | $(-.000572,-.000571)$ | $(.94252,.94255)$ |
| eighth self | $(.91380,.91382)$ | $(.61748,.61751)$ |
| all physical gaps exceed | $.0059$ | $.0053$ |
| all signed mass magnitudes exceed | $3.05\cdot10^{-5}$ | $.000238$ |
| scalar degree-fourteen error | $(5.571,5.573)10^{-9}$ | $(5.620,5.623)10^{-9}$ |

The replay independently reconstructs the original signed cardinal integrals, all fourteen scalar moments, eleven cofactor identities, the six original low scalar outputs and actual scalar-six action in each of eight chronological rows, and all three marks in each. Both old 72-component and 200-rooted-profile checks and all required nonzero restore denominators pass. The paired remainder has a live linear part on both, but no later projected read or forward restoration is assigned here.

Use Python FLINT 0.9.0 and SymPy:

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
