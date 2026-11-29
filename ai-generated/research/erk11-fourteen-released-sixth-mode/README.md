# Fourteen real stages with a released sixth-grade donor mode

This is a changed early architecture for the real seventeen-stage/order-eleven search, not an unrestricted stage bound. Unlike the [pure-high joint witness](../erk11-fourteen-joint-positive-shifts/README.md), each of its seven high coordinates has a **nonzero, independently corrected local size-six error**. The new construction pays all three positive Beta rows through size seven, has a true dense size-six head on the first eleven, and passes respectively **180, 152, 132 of the 200 true trees through size eight** for shifts one, two, three. Every one of the 112 shapes whose children have size at most five passes on every output. In particular, this is not a replacement for the earlier joint witness (600/600); it tests a distinct mechanism with an earlier response mode.

The three actually paid grade-seven output rows, the entire physical fourteen-stage tableau, and the seven high leakages are in [the literal](literal.json). The entry [[a,b],[c,d]] means $(a+b\sqrt{D})+(c+d\sqrt D)\sqrt{11}$ with $D=51754491375871$. The generator is deterministic, and the alternate leakage sign is verified separately. No floating-point equality is used. The final three weights are not ordinary, and the tableau is not a method of ordinary order eleven.

## Making room for a real error mode

Take the seven rough strict rows from the [known seven-core](../erk11-fourteen-joint-positive-shifts/head.py) with its doubled intermediate clock fixed at $1/3$. Group the two old rows at clock $2$ by $E=2e_4^T+e_5^T$. For the normalized stage derivative $\Phi_t$ (model $X^{|t|-1}$), $E$ kills every pure defect through size five and every non-unary pure defect through size six. On the nine unary lifts of size-five children its defect values are $(4,4,4,24,4,-16,-16,-16,-96)$ in the generator's multisets enumeration. Put $d_t=E(\Phi_{[t]}-c^{|t|})/5$ for size-five children and zero on smaller children. Thus $d_t$ is an actual low-stage response, not a nominal alias selected abstractly.

Use eight scalar sites
\[
0,\ 1/6,\ 1/3,\ 1/2,\ 2/3,\ 5/6,\ (1-3/\sqrt{11})/2,\ (1+3/\sqrt{11})/2.
\]
They are distinct and lie in $[0,1]$. Write $q_k$ for their scalar cardinal weights for $\ell_k(f)=\int_0^1(1-X)^k f(X)\,dX/k!$, $\omega$ for their barycentric cofactor row, and $N_8=\prod(X-x_i)$. These sites pay the extra conditions $\ell_1(N_8)=\ell_2(N_8)=0$. The $q_1$-rule then integrates all polynomials through degree nine, and the other two rows satisfy the pointwise formulas $q_{k,i}=q_{1,i}(1-x_i)^{k-1}/k!$. No $q_{1,i}$ is zero. These claims are checked on every monomial to the stated degree.

The first high row at $x_1=1/6$ is the unique simultaneous solution for its seven old taps and $L_1$ of $a\Phi_t=x_1^{|t|}/|t|+L_1d_t$ through size five. Here $L_1=17/2592\ne0$. For free $s$ let
\[
 L_i={\omega_i x_i(\alpha+s x_i)\over q_{1,i}}
\]
with $\alpha$ fixed by $L_1$. The origin has zero leakage. Each next physical high row is initially solved on the seven old coordinates plus the first high coordinate to give the same five-grade primitive with the prescribed $L_i$. The eight old coordinates in this solve have full physical rank through five, verified by exact elimination. At each later high row one may tap its other earlier high coordinates after subtracting their exact grade-five prediction from those eight old coordinates. This gives $1+2+3+4+5=15$ independent strict corrections. None changes any of the specified high derivatives through six. Conversely any extra taps preserving the low targets are of this form, by injectivity of the eight-coordinate solve.

A flat tree (every child of size at most five) of size at most eight contains at most one child at size five. If it creates a high defect, its column is a constant times $C^j L$ with $j=0,1,2$. By the cardinal form, $q_k C^jL=0$ since $\omega$ annihilates degrees at most six (here the degree is at most six). The true origin and scalar high coordinates alone are used in each displayed output. This proves all 336 flat payouts.

**Why the two extra moments matter.** More generally on any eight distinct scalar sites including the origin, with these three cardinal outputs through degree seven and a nonzero common localized mode of this shape, the necessary $q_k C^jL=0$ for $k=1,2,3$, $j=0,1,2$ force both extra mesh moments to vanish over an ordered field. Indeed $q_k(1-C)-(k+1)q_{k+1}$ is a multiple of $\omega$ for $k=1,2$, with multiplier zero iff $\ell_k(N_8)=0$ (test the degree-seven leading monomial). If either multiplier is nonzero then $\omega L=\omega CL=0$, so the interpolant $H$ of $L$ has degree at most five: the two evaluations remove its top two coefficients. Each $H X^j$ has degree at most seven, so integrate each of the three cardinal rows separately. Thus $\ell_1(Hp)=0$ for all degree-at-most-four $p$ since $X^j(1-X)^{k-1}$ for the tested $j,k$ span that space. As $H(0)=0$, choose $p=H/X$ to obtain $\int_0^1 X(1-X)p(X)^2\,dX=0$, whence $H=0$. The Gram matrix is positive definite over every ordered field by the rational positive leading principal minors (equivalently by the rational LDL decomposition on degree at most four). This contradiction is conditional on the scalar support and the single normalized error-mode hypothesis; arbitrary early physical weights are not covered.

## A real rank drop, then exact paid and unpaid nonflat shapes

On flat shapes of size at most seven with children of size at most four, the fourteen physical columns have a two-dimensional left dependence space. Testing the remaining five-child flats on that space gives an affine two-column pencil in $s$. The exact gcd of all its two-by-two minors is
\[
 s^2-\frac{6091633}{499354303140}s+
             \frac{178891}{7382454017621760}.
\]
Its two roots are $s=6091633/998708606280\pm\sqrt{D}/1997417212560$. They are distinct and real. At each root, the first eleven have joint physical/model rank $11/11$ through full size six, the first twelve pay all five shifts there, and the first thirteen and fourteen both have flat-through-seven rank 13; **adjoining the four true scalar targets does not increase that rank**. Thus every shifted functional one through four is physically representable on first thirteen on all those flats, not just nominally dependent. This first-thirteen check is flat, not full grade seven. The full twenty distinct size-six rooted profiles are included in the first-eleven physical/model rank check.

Fix either root. The 15 taps above act linearly on all size-seven unaries of six, size-eight leaf-plus-six shapes, and size-eight unaries on flat sevens: through six the entire physical profile is fixed, as is a flat seven. A unit-coordinate finite difference is therefore the exact coefficient of each corresponding affine equation, not a numerical derivative. The displayed physical tableau solves rank-eleven equations for all 20 unaries of six at all three shifts and all 28 unaries of flat sevens at shift one; its other free coordinates are zero. This also pays the 20 leaf-plus-six shapes for shifts one and two, as attested by full literal replay (equivalently use the pointwise successive weight ratios). Including the 85 true trees through seven, the 47 flat grade-eight shapes, and those nonflat gains gives precisely the three paid counts above.

The remaining payout for this **fixed** geometry cannot be supplied by the 15 tap corrections: the simultaneous unaries of six and leaf-plus-six at all three shifts have coefficient/augmented ranks $11/12$ at both real roots. All these shapes together with the unaries of flat sevens give $14/15$. No quadratic nested-unary assumption or generic rank extrapolation was used. The other scalar sites, changed rough cores, and architectures with additional independent leakage modes are open.

## Reproduce

From this directory run `python3 -B pencil.py`, `python3 -B verify.py`, `python3 -B graft.py`, and `sha256sum -c manifest.sha256`. Only the Python standard library is needed. The shape-catalog multiset replay checks every physical target in the two real leakage branches; the independent verifier rebuilds all 200 shapes by leaf insertion and checks the literal via the unnormalized tree factorial. No native Lean endpoint is asserted for this packet.
