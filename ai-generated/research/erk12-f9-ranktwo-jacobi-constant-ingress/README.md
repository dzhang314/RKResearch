# An exact degree-twelve scalar debit for the constant-residue Jacobi ingress

The rational two-mean old head also admits the actual first two
strict \(H_6\) donor reads with **constant** mirror numerator.
Unlike the [nonconstant pole ingress](../erk12-f9-two-mean-jacobi-causal-ingress),
this chart has no rational pole signal. It uses a prescribed
nonzero degree-twelve scalar error while preserving exact
degree eleven. This is a positive partial ingress, not an
ordinary order-twelve method.

Use \(K_3=X(X-1)(X-1/2)\), the two actual \(H_6\) inputs of
the rational head, and the same monic Jacobi \(P_5\) for
\(X(1-X)dX\). With constant \(\nu/L_8\) the true marked
parents allow polynomial high images \(K_3 f_h\),
\(\deg f_h\le4\) on the eight off-contact raw sites.
Their direct marked conditions \(T^j,\ j=1,\ldots,4\)
imply that \((K_3 f_h-Jh)/X\) is orthogonal to
\(\mathcal P_3\) for the positive measure \(X(1-X)dX\).
Write \(P_4,P_5,P_6\) for the monic Jacobi polynomials.
A fifth original mark reaches degree twelve only on the
genuine leading grade-four image. For scalar nodal
polynomial \(S=K_3N_8\), \(\int S=0\), the actual degree
twelve error is \(E_{12}=\int XS\).
The \(T^5\) condition therefore gives the exact form
\[
           K_3 f_h-Jh=X\bigl(C_hP_5+D_h(P_6-qP_4)\bigr),
           \qquad q=E_{12}/\int X(1-X)P_4^2 .
\]
In fact the leading term of \(T^5 K_3 f_h\) is \(-D_h X^{12}\),
so its scalar sum differs from the integral by \(D_h E_{12}\).
This fixes the sign of \(q\).

On the actual source with zero primitive mean at \(1/2\),
\(D_h=0\), and the first strict clean clock is the same
\(x_1=0.60458044\ldots\) certified cubic root.
For the other source, impose the *actual* primitive means
at \(1/2,1\). Solving them expresses \(C_h,D_h\) through
\(q\); the first strict clock makes one equation affine in
\(q\) after clearing the nonzero contact determinant.
The exact prescribed debit is
\(E_{12}=2.278493013628477521033\ldots\cdot10^{-8}\).
The second strict row gives a genuine cross-product
cubic after extracting \(X-x_1\), and the checked simple
root is \(x_2=0.84542133565\ldots\).
The actual two-source donor determinant is live.

Fix four remaining sites \(0.17,0.29,0.42,0.77\).
For the last pair write \(S=S_0(X)(X^2-uX+v)\).
Both \(\int S=0\) and \(\int X S=E_{12}\) are linear
in the original sum/product \(u,v\).
Their determinant is nonzero, the quadratic discriminant
is positive, and the true clock gaps exceed \(0.05\).
The actual \(\nu/L_8\) is constant, all original
six marked rows are valid on both \(H_6\) inputs, and
the three leading mirror marks vanish. The fourth
marked mirror read on the unmatched image is strictly
nonzero, as its exact grade-four polynomial predicts.
The final clean unit image is prescribed by its live
mass and the actual unmarked first moment.

With Python 3 and python-flint:

    sha256sum -c MANIFEST.sha256
    python3 -B gate_const.py | cmp - gate_const.log

Set RK_RESEARCH_DIR to the canonical research directory
when needed. Exact Jacobi polynomial identities, the
isolated real roots and two original linear nodal
equations define this partial ingress. No full
Runge–Kutta tableau or Lean result is claimed.
