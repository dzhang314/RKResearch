# The true D3 penultimate cubic excludes all eight regular scalar survivors

This is a separate necessary-order obstruction on the
[eight exact scalar/five-row survivors](../dirk14-seven-old-asymmetric-regular-support-survivors/README.md).
Keep their literal 7+13 chart, both first-forward raw zero helpers,
full size-six restores, center repeat, last origin and local \(D_1\),
raw \(D_0=0\), and max-child-seven family. No new numerical fit, raw
row condition, or extra defect tie is imposed here. The caps outside
the regular monic-\(Q_5\) scalar-coordinate chart and any rank-loss
branch not already resolved by the linked scalar packet are outside
this packet. The order-eleven and scalar-only results remain as stated.

## Actual supported D3 and its rank

Use the notation of the scalar packet, with \(F_\ell\) its exact
last-arm quintic. The five-row conditions force the proper
\(h=N^\top d\) density to be constant \(\lambda\), and derive
\(D_2=5h/6+d/2\). This is an earlier necessary conclusion,
not a new imposed condition. At order twelve the actual
\(D_3\) annihilates \(Z_8\). Its proper pooled density is thus
a polynomial \(C_0+C_1U+C_2U^2\) by annihilation on \(B_2P_5\),
with the two helper entries zero. The center entries can split,
but the later center's entry is fixed by the two actual column
equations \(D_0=D_1=0\): it is \(-11w_C/64\). Indeed the only
visible coefficients there are self and the last origin, whose
weighted taps are \(3w_C/4\) and \(-w_C/4\).

The two support vectors \(Y_j=2Nz_j\) must be annihilated by \(D_3\),
by unary extension of the two actual size-seven input directions.
They give
\[
   A_{j0}C_0+A_{j1}C_1+A_{j2}C_2=11\kappa_j/64 .
\]
At the forced early cubic square, \(A_{01}=A_{11}=0\).
The determinant on the constant/quadratic columns is nonzero
on **every** root of \(F_\ell\), by an exact gcd with the quintic.
Using \(A_{j0}\lambda=\kappa_j/8\), this forces
\(C_0=11\lambda/8,\ C_2=0\). No rank-deficient \(D_3\) case was
discarded on this quotient.

Let \(x=(1+\ell)/2\) be the reverse clock at the last arm,
and \(s=1/2\) the later center. The original \(D_0,D_1\)
equations at this arm determine the two taps apart from its
known origin tap \(2h\). Their actual cubic read gives
\[
 D_3(x)/w_x = x^2(x^2/4-x/4-1/8)
               +(1-x)(3/2+x)h_x/w_x .
\]
Thus the value of the \(D_3\) density at \(\ell\) is
\[
 x^2(x^2/4-x/4-1/8)\Theta(\ell)+(1-x)(3/2+x)\lambda .
\]
Since \(\ell\ne0\), it determines \(C_1\). This is the
true last arm, not an additional normalization.

## A necessary penultimate cubic

At any possible penultimate arm with reverse clock \(y\),
the only visible **non-origin** clock values are \(y,x,s\).
Use \(\phi(X)=(X-y)(X-x)(X-s)\). The full original column
read on this cubic is just \(2h_y\phi(1)\), because only the
late origin is not a zero. Subtracting the primitive gives
\[
 (D_3)_y=(y+x+s)(D_2)_y+2h_y\phi(1)
                        -w_y\int_0^y\phi(X)\,dX ,
 \qquad
 \int_0^y\phi=-y^4/12+(x+s)y^3/6-xs y^2/2 .
\]
The \(D_0,D_1\) terms at this proper arm are zero. Use
\((D_2)_y=5h_y/6\) from the earlier support conclusion and
\(h_y/w_y=\lambda/\Theta(2y-1)\). Multiplying through by the
live scalar numerator gives one necessary polynomial in the
signed penultimate arm. This test holds independently of all
other remaining row variables.

Over the irreducible signed-fourth degree-fifteen number field,
work in the quotient by \(F_\ell\). The replay reconstructs
\(t=-Q_{5,0}(\ell)/Q_{5,1}(\ell)\) as an exact quotient identity.
All divisions here are by units: the earlier pivot, the last
amplitude coefficient, the scalar/trace denominators, the
even support numerator, and \(\ell\) itself. The check returns
a branch failure rather than treating undefined inverses as zero.

The four remaining arms form \(Q_4=Q_5/(U-\ell)\) with exact
zero remainder. Compute the multiplication determinant of
the necessary penultimate polynomial modulo this monic quartic.
Its gcd with \(F_\ell\) is one. Therefore at none of the
guarded algebraic last arms is any of the four physical choices
a root of the true penultimate test. All eight regular real
scalar survivors fail before full ordinary order twelve.
This says nothing about a different topology or a diffuse
first adjoint, nor does it alter the verified order-14 width bound.

    python3 -B replay.py | diff -u expected.txt -
    sha256sum -c SHA256SUMS

The executable predecessor is the linked regular scalar packet.
