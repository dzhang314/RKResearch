# An order-fourteen Jacobi obstruction on twelve nonzero reflected clocks

The [14-old, 6-new construction](../dirk14-degree-nine-moving-twenty-order-eleven/README.md) attains order eleven. Its failure to reach order fourteen is not merely a matter of adjusting its remaining clocks or resources: **the printed defects at two rows of the original twelve-row prefix already exclude order fourteen in the entire disjoint, live-origin, degree-nine chart below**, for either real embedding. This conclusion imposes no specific positions for the two appended old rows or the six new clocks, apart from the stated chart hypotheses. It does not exclude arbitrary twenty-stage DIRK tableaux, overlapping sites, or a different old prefix.

## A general consequence of the original reverse equation

Use the [necessary six-new transfer](../dirk14-degree-nine-six-new-graded-transfer/README.md#necessary-first-raw-flag-when-all-six-new-labels-are-off) for an ordinary real order-fourteen fold. Precisely, the hypotheses used here are:

* The output is supported on seven measured old and six new coordinates whose thirteen reflected clocks \(x_i=1-c_i\) are distinct. The first reverse new physical site has clock zero; the other twelve are nonzero.
* The degree-nine decoder on old inputs agrees with the input at the seven measured old coordinates. Write \(Z(v)=v_n-D(v_o)(c_n)\) in matching new coordinates.
* With the monic thirteen-site hull \(H\), the true row \(D_2\) has new entries \(\alpha x_i/H'(x_i)\), for a nonzero \(\alpha\), and annihilates \(Z(v)\) for original profiles of sizes at most eleven. These last statements are conclusions of the linked order-fourteen transfer under its old inlet, genuine shifts, and nonzero proper off-site hypotheses; they are not properties of every DIRK tableau.

Fix an original profile \(\mathbf v\) of size \(n\le11\), or a linear combination through that size. On the twelve nonzero sites, **its entries are evaluations of a polynomial of degree at most \(n-1\)**. To see this, take \(0\le j\le11-n\). The vector with entries \(x_i^j v_i\) is again a linear combination of original profiles through size eleven: expand \(x_i^j=(1-c_i)^j\) and add the corresponding leaf pads at the root. The decoder of its old part has degree at most nine after the change \(c=1-X\). Every polynomial \(q\) of that degree satisfies
\[
 \sum_{\text{all thirteen }i}\frac{x_i q(x_i)}{H'(x_i)}=0
\]
by the leading coefficient of its cardinal interpolation. Apply the actual \(D_2Z\) equality to the padded vector, then restore its seven old entries using this identity. The result is
\[
 \sum_{\text{all thirteen }i}\frac{x_i^{j+1}v_i}{H'(x_i)}=0.
 \tag{1}
\]
The only omitted term when passing to the twelve nonzero sites is literally zero, regardless of that stage's value or output weight. Write \(S(X)\coloneqq H(X)/X\). Equation (1) becomes
\[
 \sum_{x_i\ne0}\frac{x_i^j v_i}{S'(x_i)}=0,\qquad 0\le j\le11-n .
 \tag{2}
\]
The degree-at-most-eleven interpolant of the \(v_i\) at those sites has highest coefficient zero by \(j=0\). Once that coefficient vanishes, \(j=1\) kills the next one, and so on without degree reduction modulo \(S\), because each successive product then has degree at most eleven. Thus the interpolant has degree at most \(n-1\).

## The degree-seven defect must be one specific polynomial

Apply (2) with \(n=8\) to the actual vector
\[
 \boldsymbol\rho_6\coloneqq A\mathbf c^{\odot6}-\mathbf c^{\odot7}/7 .
 \tag{3}
\]
Its restriction to the twelve nonzero reflected sites is therefore some polynomial \(U\) of degree at most seven. Ordinary order fourteen gives \(\mathbf b^\mathsf T X^j\boldsymbol\rho_6=0\) for \(0\le j\le6\), writing \(X=\operatorname{diag}(1-\mathbf c)\) in this vector expression: the two elementary-weight expressions correspond to the same exact scalar primitive, including after any permitted padding. For \(1\le j\le6\), the site at reflected zero contributes nothing, so the discrete sum is also the quadrature of \(X^j U(X)\). This scalar polynomial has degree at most thirteen. Hence
\[
 \int_0^1 X U(X)q(X)\,dX=0 \qquad(\deg q\le5).
 \tag{4}
\]
If the measured original stage of reflected clock one has zero \(\rho_6\) (true for the first physical old row here), then \(U(1)=0\). Dividing out \(1-X\) gives a polynomial of degree at most six orthogonal to \(P_5\) for the positive weight \(X(1-X)\). Its space is one-dimensional, since the inner product is positive definite on \(P_5\). Thus on **every** nonzero reflected site, old or new, the sixth primitive defect must satisfy
\[
 (\rho_6)_i=\kappa(1-x_i)J(x_i),\qquad
 J(X)\coloneqq 1-27X+225X^2-825X^3+1485X^4-1287X^5+429X^6 .
 \tag{5}
\]
Here \(J\) is the shifted \((1,1)\)-Jacobi polynomial up to scalar normalization; its six required integrals are also checked directly. No result about the unknown output weight signs, nor positivity of a signed discrete quadrature, is needed.

## Contradiction at two unchanged physical old rows

For the [actual radical-clock twelve-row prefix](../dirk14-degree-seven-cauchy-zero-whole-pool-radical-five/README.md#the-literal-radical-clock-old-donors), physical rows 10 and 11 are measured. Their reflected clocks are \(s\in(.6724,.6725)\) and \(z\in(.2825,.2827)\). On **both** embeddings, independent outward evaluation of the two rows in (3), and of the exact polynomial (5), gives
\[
 \frac{(\rho_6)_{11}}{(\rho_6)_{10}}\in(.221,.223),
 \qquad
 \frac{(1-z)J(z)}{(1-s)J(s)}\in(2.626,2.628).
 \tag{6}
\]
The actual denominator in the first ratio exceeds \(1.39\cdot10^{-5}\); the second denominator is nonzero. The replay also checks the cross product without division. Hence (5) cannot hold for any \(\kappa\). Changing later rows cannot affect either of these two original entries of a lower-triangular tableau. This rules out the entire stated order-fourteen completion with these two measured prefix rows. It does not assert impossibility of order twelve or thirteen, nor impossibility of this family with a different pair of old primitive defects.

The Python replay verifies the six rational Jacobi moments, the triangular cardinal calculation at a rational sample, and the original physical values for both algebraic embeddings. The arbitrary-node degree argument is the polynomial identity (1)–(2), not extrapolation from the sample. All input physical rows come from the sealed old-bank construction.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
