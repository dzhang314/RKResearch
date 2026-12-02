# Exact signed scalar attachment to the diffuse double-pole seven

This certifies **seven actual chronological reverse rows**, now with the
actual full fourteen-site signed scalar rule, for the eight-old,
twelve-new slot budget. Every new scalar site is distinct and every
individual new weight is live. It uses the exact
[local double-pole seven](../dirk14-diffuse-d2-double-pole-seven/README.md),
rather than imposing that geometry on a numerical fit. There is no
raw helper or repeat. No physical eighth, completed pair of forward
restores, full ordinary order, or improved twenty-stage bound is claimed.

## Physical cardinal equivalence

Let \(Y\) be the dimensionless reverse clock of the local seven:
\(0,1,1/2,u,-2,3/2,y_7\), with \(u\) and \(y_7\) exactly
as in the predecessor. There the six distinct proper clocks have hull
\(\Phi_6\) with \((Y\Phi_6)'(\zeta)=0\) at \(\zeta=-1\).
Take physical scale \(\eta=-Z\ne0\), so \(X=\eta Y\)
and \(Z=\eta\zeta\). The physical proper hull is \(B_6\);
\((XB_6)'(Z)=0\) follows by rescaling. The other eight scalar sites,
including the actual origin, will have hull \(R_8=XQ_7\).

For a proper physical clock \(X_i\) among the six, use its
ordinary Lagrange basis polynomial
\[
       \ell_i(X)={B_6(X)\over (X-X_i)B_6'(X_i)}.
\]
For \(L=B_6R_8\), the physical cardinal integral is
\(I_i=\int_0^1 L(X)/(X-X_i)\,dX\). Thus
\(\int R_8\ell_i=I_i/B_6'(X_i)\). At the live external point \(Z\),
criticality gives
\[
       (X\ell_i)'(Z)=
       {-ZB_6(Z)\over (Z-X_i)^2B_6'(X_i)}.
\]
These six polynomials are a basis of \(P_5\). Consequently the required
constant double-pole cofactor match \(I_i(X_i-Z)^2=\Theta\) at all six
proper sites is **equivalent** to
\[
 \int_0^1 XQ_7(X) f(X)\,dX=\beta (X f)'(Z)\qquad(f\in P_5),
 \qquad \Theta=-\beta Z B_6(Z).
\]
No identity is inferred by rounding a small residual.

## Selected real scalar rule

Let \(J_j\) be monic Jacobi polynomials for the positive measure \(X\,dX\)
on \([0,1]\), and \(h_j=\int_0^1 XJ_j^2\). A monic solution of the
six linear moment constraints must be
\[
 Q_7(X)=J_7(X)+\alpha J_6(X)+\beta
             \sum_{j=0}^5\frac{(XJ_j)'(Z)J_j(X)}{h_j}.
\]
The exact specified old weighted clocks are \(1,2/3\), and
\(1/3\) is the last reverse slot (the null first-forward restore
divisor in the original old orientation). Assigning these three roots
of \(Q_7\) gives the determinant
\[
 -\frac{476}{10867437009}
 \bigl(36036Z^5-75075Z^4+52800Z^3-14355Z^2+1280Z-23\bigr).
\]
The replay verifies the determinant exactly and solves the first two
linear root equations for the rational functions \(\alpha,\beta\).
Exact numerator divisibility, coprimality of denominators with the
quintic, and strict outward denominator signs verify the third equation
on the selected real root \(Z\in(.12123,.12125)\). Opposite endpoint
signs and a narrowed derivative check isolate this root. The four
other roots of \(Q_7\) are simple and lie respectively in
\[
 (.08984,.08986),\quad (.50654,.50657),\quad
 (.82098,.82102),\quad (.94260,.94264).
\]
Uniform Arb endpoint signs over the certified \(Z\)-interval give
real existence on all four intervals; narrowed derivative signs
certify simplicity. Along with the three exact distinct roots this
exhausts the degree-seven polynomial. The fourteen scalar sites and
\(Z\) are mutually separated by more than \(0.020\). Chronological
order need not be numerical order; in particular \(\eta<0\) is valid.

At every actual scalar site \(x\), take
\(b_x=I_x/L'(x)\). All fourteen are individually live. Ordinary
Lagrange interpolation gives exact degree-thirteen scalar moments
even with signs. The order-fifteen pure bush defect is
\(-\int_0^1L\), strictly nonzero in the certified intervals.
At the six proper prefix sites, the actual normalized scalar cofactor is
\[
     c_i=\frac{X_i}{I_i}
         =\frac{\eta^3}{\Theta}\,Y_i(Y_i-\zeta)^2 .
\]
Both \(\Theta\) and the common factor are live. The cofactor at the true
origin is zero, as required; no division uses it.

## Original row identities and separate old checks

Let \(\widehat A\) be the exact seven literal interpolation rows in
the predecessor. The actual weighted reverse triangle on these seven is
\(\mathcal M_{ij}=\eta b_i\widehat A_{ij}/b_j\) (zero for \(j>i\)).
The new exact cofactor ratios differ from the local ones by one common
nonzero scalar. Replacing each polynomial numerator by its inverse
common rescaling leaves the actual inputs and component vectors
unchanged. The predecessor's **exact field equalities**, this rescaling,
and the proved cardinal identities give all 49 scalar comparisons, the
independently checked actual \(G\)-to-\(H\) action, four original
\(G,YG,H,D_3\) incoming shapes, and the four polynomial numerator
incoming axes (degrees at most three and four respectively as in the
predecessor). The new arithmetic additionally checks these comparisons
outward on the actual signed weights and real branches. Interval zero
containment here corroborates those exact identities; it is not their
reason.

The separately pinned old-data replay verifies the literal 72
component checks, 200 rooted profiles, rank and copy guards at
\(a=2,s=1/3\), with actual old dirty clock in \((1.47408,1.47409)\).
The old scalar constraint is also checked over the rationals.
The exact \(1/3\) first-forward null divisor and nonzero second-forward
divisors on the four residual proper clocks are verified. These
guards do not construct either future forward restoration action.

Requirements: Python 3, SymPy, python-flint and the immutable predecessor
sources pinned by the two scripts.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
    PYTHONDONTWRITEBYTECODE=1 python3 -B old_check.py | diff -u old_expected.txt -
