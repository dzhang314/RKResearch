# A real twelve-row donor attains all measured order-nine Jacobi profiles

There exists a lower-triangular **twelve-row** real donor with measured rows 1, 8, 10, 11, and 12 such that all 85 original stage profiles through size seven equal their continuous values there, all 115 size-eight defects are proportional to the required Jacobi profile, and **all 286 size-nine defects belong to the required three-dimensional Jacobi space**. The [previous twelve-row construction](../dirk14-degree-nine-four-measured-ninth-conditions/README.md) attained two of four independent tests and failed 48 of the original trees. Here the initial seven-stage tableau and ninth Cauchy pilot are changed; the result is not a retuning of its last three diagonals.

This attains a necessary old-bank condition for a disjoint degree-nine 14-old + 6-new construction. No remaining old rows, new block, or twenty-stage output rule is provided. It is not an order-fourteen method or a change in the unrestricted real stage interval.

## Determine the three new abscissae before choosing the first seven rows

Write \(x\) for the normalized abscissa of the donor with old clean sites 0 and 1, and \(y=\lambda x\) for the physical one. Use the same scale as the [original donor](../dirk14-degree-seven-cauchy-zero-whole-pool-radical-five/README.md), \(\lambda=1-\xi_2\), where \(\xi_0<\cdots<\xi_5\) are the six shifted Jacobi roots for weight \(X(1-X)\). Thus \(\lambda\simeq0.604649609\). Put
\[
 j(x)\coloneqq\lambda x J_6(1-\lambda x),\qquad h(x)\coloneqq\lambda x J_5(1-\lambda x),\qquad
 V\coloneqq\operatorname{span}\{h,j,Xj\}.                                                \tag{1}
\]
Normalize every row coefficient by the same \(\lambda\). The goal of the [quartic reduction](../dirk14-degree-nine-endpoint-seed-transfer/README.md) is to prescribe the quadrature residual in \(V\) on the entire six-dimensional space \(X(X-1)\mathbb R[X]_{\le5}\). One can choose the three new abscissae for this requirement independently of the seed or of the row taps.

Let \(z_1,z_2,z_3\) be distinct prospective normalized new sites, off the zeros of \(j\). Define
\[
 N(X)\coloneqq\prod_{i=1}^3(X-z_i),\qquad \ell_i\coloneqq\frac1{j(z_i)N'(z_i)}.          \tag{2}
\]
The row \(\boldsymbol\ell^\top\) kills the three-site evaluations of \(j,Xj\), by Lagrange interpolation. Consequently values \(f(1),f(z_1),f(z_2),f(z_3)\) agree with a member of \(V\) exactly when
\[
 \sum_{i=1}^3\ell_i\left[f(z_i)-\frac{h(z_i)}{h(1)}f(1)\right]=0.                         \tag{3}
\]
We used \(j(1)=0\) and \(h(1)\ne0\); all the profiles here vanish at zero. For a suffix block \(T\) the quadrature residual at \(z_i\) is \(\int_0^{z_i}p-\sum_{j\le i}T_{ij}p(z_j)\); at 1 it is \(\int_0^1p\). Therefore the desired condition is
\[
  \sum_{j=1}^3(\boldsymbol\ell^\top T)_j p(z_j)=
  \sum_{i=1}^3 \ell_i\left[\int_0^{z_i}p(x)\,dx-
        \frac{h(z_i)}{h(1)}\int_0^1p(x)\,dx\right] .                                       \tag{4}
\]
For \(p=X(X-1)N(X)X^k\), \(k=0,1,2\), the left side vanishes. These are three scalar equations solely in \(z_1,z_2,z_3\). On their solution the other three basis polynomials \(X(X-1)X^k\), \(k=0,1,2\), uniquely determine \(\boldsymbol\ell^\top T\) by an invertible three-point Vandermonde solve. Equation (4) then holds on the entire six-dimensional space by ordinary polynomial division by \(N\).

There is a real solution whose three **physical** abscissae satisfy
\[
 (\lambda z_1,\lambda z_2,\lambda z_3)\simeq(0.0635256700221,\;0.202386858670,\;0.392719141116). \tag{5}
\]
An outward fixed-point certificate encloses this solution in a box of radius \(10^{-66}\) with Lipschitz bound below \(10^{-26}\) and center displacement below one tenth of the radius. This is a local existence certificate, not a classification of the real cubics.

## Choose the physical Cauchy donor and build the three rows

The first nine rows of the [Cauchy construction](../dirk14-degree-nine-endpoint-seed-transfer/README.md) give a degree-four polynomial part for every stage vector modulo the four through-size-six defect columns. Let \(p_5,p_6,p_u\) denote the polynomial parts in the first, second and third rows of its canonical table (5), and define
\[
 W_5(X)\coloneqq X^5-p_5(X),\qquad W_6(X)\coloneqq X^6-p_6(X).                           \tag{6}
\]
These depend only on the Cauchy pole and its chosen branch. The residuals of \(W_5,W_6,p_u\) must be respectively zero, a multiple of \(j\), and another multiple of \(j\). At row 10 the exact \(W_5\) condition determines its diagonal and the other two residuals determine their two amplitudes. At row 11, solve the \(W_5,W_6\) conditions for its two new taps. Its \(p_u\) condition is now just **one equation in the normalized pole**. On the branch specified by the negative square root in the replay, the equation has opposite signs at endpoints of a narrow interval in \((-0.390185,-0.390183)\), with all denominators separated from zero throughout the final interval. Fix any intervening real zero. The normalized contrast and diagonal satisfy \(-1.271<\alpha<-1.270\), \(0.4076<\sigma<0.4077\).

For row 12, determine its *entire* three-tap suffix row from the already computed \(\boldsymbol\ell^\top T\) in (4), since \(\ell_3\ne0\). No division by a proposed diagonal pivot at row 12 is needed. The three low residuals above vanish at the unit anchor. They already have the required amplitudes at the first two sites, so (3) forces the same amplitudes at the third one. This is why the construction meets the lower conditions **and** the full six-dimensional requirement. It gives the following normalized suffix block, displayed approximately only:
\[
 T\simeq\begin{pmatrix}
 .10923438&0&0\\ .13879766&.12550232&0\\ .18327795&.26336862&.13512916
 \end{pmatrix}.                                                                          \tag{7}
\]

For clarity, the abscissa and pole choices above are realized by a literal seed, not an abstract moment functional. In the [endpoint-Christoffel seven-stage family](../../upper-bounds/rational/dirk_rational_seventh_order_endpoint_christoffel_seed_and_true_nonlinear_shared_pole_20261123.md), take normalized chronological knots \(0,t,4/7,v,1/3,5/7,1\). Set the free central coefficient to zero. The [fixed-pole quadratic](../dirk14-degree-seven-cauchy-three-shared-live-triple-prefix/README.md) at the chosen pole gives \(t\simeq0.213199323\), \(v\simeq0.928146521\) from the smaller root. The seven cardinal quadrature weights are nonzero, their origin mass is \(1/16\), and the primal and reflected moment construction gives the ordinary order-seven seed. Append its output as the clean eighth row and the actual Cauchy row with the above pole and diagonal as ninth. The Cauchy contrast annihilates through-size-seven defects by the [ordinary tree transport](../dirk14-degree-seven-cauchy-pilot-rank-five-old/README.md). The bound \(\dim F_7\le5\) follows from the two clean coordinates, the seed output and this contrast; the additional independent seed first-moment functional gives \(\dim F_6\le4\). The physical degree-four decoder and indicated original defect minors are nonsingular. Finally use this decoder to recover all nine taps of each new row onto the nine old donors while integrating degrees zero through four and annihilating the four original low defects.

The original order-eight and order-nine conclusions now follow from the flag of polynomial spaces in the [transport theorem](../dirk14-degree-nine-endpoint-seed-transfer/README.md), rather than from an inference that small numerical residuals are zero. In particular (4) gives the fixed quartic residual in \(V\), so the two previously unpaid ninth profiles also agree. The eight original columns in the [four-profile theorem](../dirk14-degree-nine-four-measured-ninth-conditions/README.md) have a physical minor of absolute value above \(2\cdot10^{-21}\) in normalized coordinates. Each of the seven unmeasured original coordinates remains present. The theorem therefore covers all genuine size-nine trees.

The replay independently forms all twelve triangular rows, checks their sums and all 85 + 115 + 286 original rooted profiles on the five measured sites. The magnitude of every normalized tableau coefficient is below 7.60. This is a proof with outward arithmetic, not a Lean formalization.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
