# A joint real ninth and signed scalar rule in the shared-copy 8+12 chart

This is a **causal nine-row reverse prefix with 108 actual reads,
and a compatible exact degree-thirteen signed scalar rule**.
Every root and nonzero physical divisor used in this ingredient
is guarded. It is **not** a complete twenty-stage DIRK or an
ordinary order-fourteen claim: three chronological reverse
rows at already assigned labels remain unpaid.

The result uses a genuinely moving head, not the fixed
108-read branch whose scale-only attachment was excluded.
The selected eighth clock is \(v=3/5\), not the earlier
\(5/2\) clock. The exterior ninth is near \(347.0927149674\)
and the affine numerator has signed slope near \(-1.57132501439\).

## Original physical equations

Use the actual
[moving sixth and seventh](../dirk14-eight-old-literal-copy-overlap-moving-sixth/README.md)
with \(r=3/2,u=2\), sixth parameter \(\theta\), and the
smaller real seventh root of its exact common quadratic.
The dot \(g=1/6\) is local on the shared old-copy label
\(Y=1\); elsewhere \(g=0\). The diffuse \(h\) at a
proper unshared row is its actual tap from \(Y=1\)
divided by six.

On row eight interpolate degrees zero through five
on the first six nodes. Its remaining two taps are the
seventh tap \(k\) and the diagonal \(d\).
The actual \(g\)-equation makes \(h\) affine in \(k,d\).
If \(E_j\) is the literal residual for \(Y^j h\), then
\(E_1-vE_0\) eliminates its only quadratic self term.
Solve that affine equation for \(k\), then use the
guarded plus-radical root of the original \(E_0\)
quadratic in \(d\). Thus both original marks hold;
there is no optimization of an unearned eighth amplitude.
The three top ratio polynomials of degree at most five
are then determined on all six true off-copy contacts.

For the ninth let \(t=1/\xi\) and \(H_6\) be the
hull of those six contacts. For a new affine
\(U=1+\mu Y\), the numerator corresponding to any
previous top ratio \(T_j\) is exactly
\[
                 (1+\mu Y)T_j(Y)-\mu [Y^5]T_j\,H_6(Y).
\]
It has degree at most five and preserves every earned
top value. The original degree-six scalar equation and
the three literal combinations \(E_j-t^jE_0\),
\(j=1,2,3\), are affine in the three remaining ninth
taps and \(\eta=H_6(t)h\,\mu/(1+\mu t)\).
All four are solved by real Cramer determinants with a
strict common determinant guard. The original remaining
row equation is \(E_0=0\), not a divided proxy.
The reconstruction is
\(\mu=\eta/(H_6(t)h-t\eta)\), with its denominator,
all nine \(U(Y_i)\), every applied radical and active
amplitude guarded on the same box.

## Common root and literal scalar rule

Write \(s\) for the nonzero reflected scale \(X=sY\).
For the seven assigned off-copy proper labels use the
actual \(h_i,\mu\) above and weights
\[
                   \ell_i=-\frac{Y_i U(Y_i)}
                                  {h_i L_Y'(Y_i)}
\]
where \(L_Y\) is their normalized hull.
Let \(J_j(X)=P_j^{(1,1)}(2X-1)\) and
\(n_j=\int_0^1 X(1-X)J_j^2\).
Put \(F_j=\sum_i\ell_i J_j(sY_i)\) and
\(P_s(X)=\sum_{j=0}^5 F_jJ_j(X)/n_j\).
The [fixed Jacobi criterion](../dirk14-literal-copy-overlap-fixed-jacobi-gates/README.md)
is precisely \(F_6=0\) and \(P_s(s)=0\).
Thus the program certifies all three actual equations
\[
                         (\xi^4 E_0,\ F_6,\ P_s(s))=0
\]
at once in \((\theta,\xi,s)\). The first scalar
normalization has guarded \(\xi\ne0\).

The code uses rational centers (displayed in source),
near \((-0.107081562966877,\ 0.0028810745857742,\
0.257237785350329)\), and exact closed sup-radius
\(10^{-100}\). It applies the product, quotient and
square-root derivative rules using outward Arb balls.
For its fixed dyadic preconditioner the center offset
is below \(4.60\cdot10^{-146}\) and the sup norm
of the derivative difference from identity is below
\(3.40\cdot10^{-59}\). Hence the preconditioned
self-map is a contraction into that same closed box,
and the preconditioner is invertible. All three original
equalities hold at its real fixed point. Uniqueness in
this rational box and the guarded algebraic formulas
specify a real algebraic tuple. Independent outward checks
recompute all 108 original reads on the nine physical rows.

At that tuple, exact \(P_s(s)=0\) gives the actual
quartic \(T=P_s/(s^5(X-s))\) with nonzero leading
coefficient \(\gamma\).
It has four strict simple real root boxes inside \((0,1)\),
near \(0.0777249928,0.5024429853,0.7480533503,0.9256166729\).
Use the largest as the other reflected old copy.
The other three give the pending proper new labels.
Together with \(0,1,s\) and the seven assigned labels,
there are fourteen distinct scalar sites.

Take the exact cardinal-integral weights of their
monic hull \(X(X-1)(X-s)L_X T/\gamma\).
These integrate \(P_{13}\) exactly by interpolation.
The true fixed-Jacobi moments give the amplitude-to-weight
identity at every assigned proper read by the usual
test \(L_X/(X-X_i)\); on each pending label it defines
the required, still unearned \(h_i\).
Every cofactor mass is strictly nonzero; splitting the
overlap mass at \(s\) into equal old/new shares gives
fifteen live physical weights.
The signs need not be positive.

The original old forward bank at scale \(1-s\), with
second copy \(1-x_{\rm old}\), has all seven pole factors
and all literal copy and integration rows checked.
The first forward slot can use the smallest remaining
root, where the original Hermite restore divisor is
strictly nonzero. The restore changes only the last
physical reverse row, not any of these nine prefix rows.

## Replay

With SymPy and python-flint:

    python3 -B replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS

Executable prerequisites are the frozen moving-sixth/seventh
and its seven-row and paid-high polynomial dependencies,
plus the original eight-old bank JSON. The interval
method factors no numerical multiple root and does not
conflate exact attached scalar order with ordinary order.
