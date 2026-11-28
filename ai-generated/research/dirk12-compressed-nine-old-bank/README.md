# A factorial-paid nine-row compressed DIRK bank with two genuine copies

This is an exact **old forward block and decoder**, not a complete
18-stage Runge–Kutta method. Both are over \(S=\mathbb Z[1/12!]\).
It replaces six separately pure local samples by actual linear
readouts of a nine-coordinate rooted-vector space. The two
final copy rows are physically pure through rooted size seven
and equal their literal integrated degree-five decoder rows.
A regular suffix would need 11 more rows and two whole-row
merges, so this opens a new 12-scalar-site width-18 route.
It does not by itself change a stage bound.

## First nonzero grade-six port and preserved rooted rank

Take the first five clocks \((0,7/10,2/3,1/2,1)\) and the
actual integer matrix
\[
 840A_5=\begin{pmatrix}
 0&0&0&0&0\\
 294&294&0&0&0\\
 300&400&-140&0&0\\
 231&1470&-1701&420&0\\
 110&5000&-5670&1400&0
 \end{pmatrix}.
\]
Its last row is grade-six pure even though it is not grade-seven
pure: the actual unary-root integral of the size-six bush has
residual \(-11/3600\). This equality of all lower rooted coordinates
holds on any ring with the indicated coefficient denominators
and small density integers invertible. There is rank one through
size four, but rank two through size five and rank three through
size six. Thus this is not the rank-one-through-size-five attempt
excluded by the separate two-clean-port theorem.

For a causal stage matrix satisfying the true \(A\mathbf c=\mathbf
c^2/2\) condition, set
\[
 \mathbf g=A\mathbf c^2-\mathbf c^3/3,\quad
 \mathbf h=A\mathbf c^3-\mathbf c^4/4,\quad
 \mathbf k=A\mathbf c^4-\mathbf c^5/5,\quad
 \boldsymbol\ell=A\mathbf g,\quad \mathbf m=A(C\mathbf g),\quad
 C=\operatorname{diag}(\mathbf c).
\]
All genuine residuals through grade four lie in the span of
\(\mathbf g\). Through grade five add \(C\mathbf g,\mathbf h,
\boldsymbol\ell\). Through grade six add \(C^2\mathbf g,C\mathbf h,
C\boldsymbol\ell,\mathbf k,\mathbf m,A\mathbf h,A\boldsymbol\ell\).
Indeed the first possible integrated perturbation is of child size
three. Two such children cannot appear in a tree of size at most
six; expand any root product using just one perturbed factor, and
assign the full list of unary-root reads when its child has size
at most five. In the literal first five rows, \(\mathbf h/\mathbf g\)
and \(\boldsymbol\ell/\mathbf g\) on the three dirty clocks are
values of affine polynomials \(h(X),\ell(X)\), whereas
\(\mathbf k/\mathbf g\) and \(\mathbf m/\mathbf g\) give quadratics
\(k(X),m(X)\). Maintaining these four profiles, the row sum and
\(C(2)\) therefore preserves the actual size-six rooted rank three
on further dirty rows. It is not a fit to the scalar bush alone.

For a new dirty row at \(x\) with prescribed cubic amplitude
\(G\), the actual row must send \(1,c,c^2,c^3,c^4\) to
\(J_x(1),J_x(X),J_x(X^2)+G,J_x(X^3)+h(x)G,J_x(X^4)+k(x)G\),
and \(\mathbf g,C\mathbf g\) to \(\ell(x)G,m(x)G\), respectively.
The new diagonal reads the correct actual self entries \(G,xG\).
At the sixth row there are six unknown physical taps and seven
conditions. Eliminating its diagonal yields one quadratic in \(G\)
(see `six-rank-three.py`). Select \(x=7/8\) and the paid solution
\(G=-2401/15360\); the paid six-row example has common denominator
430080. The checker tests the actual complete rooted vectors, not
just the generating equations.

## An affine physical copy gate, and the literal decoder

There are now seven unknown taps for the seventh physical row,
so the same seven equations can be solved after prescribing its
clock \(x\) and cubic amplitude. To tune for a next physical
size-seven copy at \(z\), use the degree-five scalar clock
vectors and the three actual defect vectors
\(\mathbf g,C\mathbf g,C^2\mathbf g\). In the dual use polynomials
\(P,Q\) of degrees at most five and two. Impose
\[
 P(c_i)+g_iQ(c_i)=0 \quad (0\le i<6),\qquad P(z)=0,\qquad J_z(P)=0.
\]
In this literal solution the eight equations have nullspace
rank one. The new dirty row supplies the additional annihilation
exactly by choosing \(G=-P(x)/Q(x)\), with \(Q(x)\ne0\). This is
one scalar affine choice, not a size-seven freedom imposed on a
smaller pure row. Select \(x=13/24\), \(z=5/6\),
\(G=71687/1244160\). Solve the seven forward equations, then
the eight physical copy taps against all nine (including the
one redundant) scalar/defect equations. Add the ninth physical
row at \(u=1/2\) by the analogous square system.

In the given `compressed9.json`, \(A\) has denominator
\(40236134400=2^{12}3^6 5^2 7^2 11\); the literal linear
coefficient decoder \(D\) has denominator only **1155**. The
independent exact verification checks the 37 rooted reads of
\(D\) through size six, its left inverse on each of the six
monomial vectors, and its exact identity in arbitrary input
coordinates at the four physical pure sample sites. It verifies
\(A_7=J_{5/6}D\), \(A_8=J_{1/2}D\) as true coefficient row
equalities including their causal zero positions. The actual
port rooted identities through size seven and all 85 earlier
stage vectors are checked independently. For a size-seven
rooted tree \(t\), put
\[
 f_t(X)=(D\mathbf{\Phi}_t)(X)-(7/t!)X^6 .
\]
The \(f_t\) span the full four-dimensional polynomial space
\(X(X-5/6)(X-1/2)\,P_{\le3}\): all have the three prescribed zeros
and four concrete rooted residuals are independent. This exact
span is the top-band input to a later suffix construction.

## Reproduction and native scope

Run `python3 -B verify-compressed6.py` and `python3 -B
verify-compressed9.py`. The latter uses integer partitions and
multisets, independently of the child-recursion catalogue used
by the constructor. `python3 -B construct.py` regenerates the
three literal inputs; its only external dependency is SymPy for
the exact polynomial elimination. `generate-native-nine.py`
generates the larger Lean arithmetic catalogue from the nine-row
JSON and the early enumeration. The native modules check the
actual early primitive, rooted catalogues, coefficient decoder
and literal copies, and top-band zero gates and rank lower minor
by ordinary kernel conversion. Full degree-six span follows
from degree and roots, as stated above; no executable axiom or
complete order-twelve certificate is claimed for an unfinished
suffix. See the independent four-version transcripts.
