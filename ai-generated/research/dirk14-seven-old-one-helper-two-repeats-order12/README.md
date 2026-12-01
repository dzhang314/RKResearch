# Exact real 20-stage order twelve with one helper and two proper repeats

This literal real lower-triangular tableau is a continuation of the
[one-helper two-repeat order-eleven fixture](../dirk14-seven-old-one-helper-two-repeats-order11/README.md)
at the **same exact scalar sites and mass splits**.
It has ordinary order exactly twelve and pays all order-fourteen
conditions whose largest root child has size at most seven.
It neither improves the existing real DIRK12 minimum of 15 nor
tightens the verified [real DIRK14 upper 21](../dirk14-twenty-one-restored/README.md).

Use the previously checked \(X=1-c,\ U=2X-1,\ B=U^2-1\),
\(I=\tfrac12\int_{-1}^1,\ Jq(U)=\tfrac12\int_U^1q(T)\,dT\),
thirteen new rows (zero-mass helper, \(a,z\) first copies, seven
distinct singleton proper rows, later \(z,a\), final \(X=0\)),
and the exact eleven-site scalar rule of degree 13.
Its old decoder is the same degree-four \(D\), with
\(A_{LO}=JD-NED\). There are twelve individually live new weights.
The first three modes and the \(Z_7\) rank are unchanged:
restore them in the first three donor columns, using the exact
two-column row at first \(a\). The quotient of \(Z_7\) has the
unique representatives \(W=\operatorname{ev}(B(U)(U-a)(U-z)P_2)\),
with helper entry zero. Both first proper copies have zero \(W\)
output by causality.

## The true new marker and its three literal tail contacts

Use the same target \(D_2=\delta(e_{a,{\rm late}}-e_{a,{\rm early}})\)
as before and \(D_0=D_1=0\). Write \(y,x,u\) for reverse \(X\)
clocks of later \(a\), later \(z\), and the last singleton.
All are strict proper and distinct. Write \(w_i\) for actual
new weights. Set \(H=N^\top D_2\) and prescribe the target
\[
 D_3=\lambda H+\eta D_2,\qquad
 \lambda=\frac{3(y-x)(2y-x)}{y^2},\qquad
 \eta=\frac{(3-\lambda)y}{2}.
\]
The prescribed \(H\) has zero helper and final entries, and on
every pooled proper label \(v\) equals \(R(v)/\Omega'(v)\),
where \(\Omega\) is the original eleven-site scalar hull
and \(R\) will have degree at most two (in fact affine).
The actual entries at the two later repeats are
\[
 H_{a,\rm late}=\frac y2\delta,\qquad
 H_{z,\rm late}/w_{z,\rm late}
                  =-\frac{y^2 x^3}{36(y-x)}.
\]
Subtract them from their respective pooled targets to obtain
the early entries. The last-singleton ratio is
\[
 \frac{H_u}{w_u}
 =\frac{u^3(2x-u)/12}{6y(y-x)(y-u)/y^3-\lambda}.
\]
The denominator is exactly nonzero in the replay.

Indeed, after the two initial anchors, a prescribed weighted
row at late \(a\) has entries \(w_{a,\rm late}H_j/\delta\).
At the \(a\)-late column its self tap is \(y/2\), and the two
available \(X\)-labels \(y,0\) give exactly \(D_{2,a}=\delta\),
\(D_{3,a}=3y\delta/2\). At the \(z\)-late column the only
available labels are \(x,y,0\) and the first three moment
defects are zero, so the true \(y\)-tap divided by \(w_z\)
is \(-x^3/[6y(y-x)]\). The cubic moment defect is
\(-w_z x^3(2y-x)/12\): the test polynomial is
\(T(T-x)(T-y)\). This gives the indicated \(H_z,\lambda\).
At the last singleton the available labels are \(u,x,y,0\).
Testing \(T(T-x)(T-u)\) isolates the \(y\)-tap and gives the
displayed ratio, using true \(D_3=\lambda H\) at that column.
Thus all needed missing-receiver conditions are paid before
performing a full weighted column solve.

## One exact extra causal contact and the literal solve

Give the first singleton \(-a\), both early copies, and
late \(a\) zero output on \(W\). The remaining eight receivers
have distinct labels; call their hull \(L_8\). Drop the first
of those eight receivers, the singleton \(-z\), to get \(L_7\).
For \(q\in W\) put \(\phi_i(q)=I(\ell_i Jq)\) on the seven
roots of \(L_7\), with the dropped component zero. This
attains all seven scalar moments. The eight-vector \(t_i=1/L_8'(U_i)\)
has all seven scalar moments zero. The additional actual marked
condition \(H^\top Nq=0\) gives the unique weighted actions
\[
 M_i q=\phi_i(q)-t_i
             \frac{\sum_j(H_j/w_j)\phi_j(q)}
                  {\sum_j(H_j/w_j)t_j},\qquad M_i=w_i N_i .
\]
The marked denominator is exactly nonzero.

The first of these rows sees only the two independent
\(W\)-evaluations at the first two singletons \(-a,-z\).
Their common kernel is spanned by
\(q_* = B(U)(U-a)(U-z)(U+a)(U+z)\).
Impose the **one linear** cofactor equation
\(\sum_j(H_j/w_j)\phi_j(q_*)=0\).
It makes the first available weighted output zero on that
kernel since its baseline component is zero. The last-singleton
ratio is the other linear cofactor equation. On singleton
proper nodes we use \(H_i/w_i=R(U_i)/\kappa(U_i)\),
where \(\kappa(U_i)=w_i\Omega'(U_i)\ne0\); on late \(z\)
use its actual fixed ratio. The two columns \(R_0,R_1\)
have exact rank two, and setting \(R_2=0\) gives nonzero
marked denominator. All later rows see three independent
\(W\)-evaluations. No approximate scalar solve or imposed
zero interval is used.

For raw columns beyond the first three, prescribe the
late \(a\)-row weighted taps from \(H\) above, and correct
the four weighted moment rows realizing \(D_0,\ldots,D_3\)
using the last two proper singletons, late \(z\), and
terminal \(X=0\). These four receiver clocks are distinct.
The unavailable correction entries are zero exactly by the
three tail contacts already checked and the final zero column.
The four moment discrepancies kill \(W\) by scalar integration
by parts and \(H,D_2\perp W\). Thus all four correction rows
preserve the assigned \(W\)-actions. At late \(a\) itself
the prescribed row also kills \(W\), because \(H\perp W\).
Restoring the first three columns leaves all those actions
unchanged.

All target pointwise defects and the actual ones annihilate
the restores: use the scalar degree-13 identity and integration
by parts on \(S_j\), whose endpoint values and integral vanish.
For \(N^\top D_2\) use the true pair with equal integrated
restores. Since the targets match beyond the first three
columns, the live restore matrix makes them exact everywhere.
This includes \(H=N^\top D_2\), not only its pooled cofactor.
Using the seven original scalar moments, \(H^\top Nq=0\)
on \(W\), and \(H^\top J S_j=0\) (degree-six endpoint-factor
polynomials), gives \(N^\top H\perp Z_7\). The cofactor
makes \(H\) kill \(BP_5\), and the true original unary case
then gives \(H\perp Z_8\). The order-twelve replay verifies
these facts against all actual original residuals through
sizes eight and nine.

## Order and exact next failure

True \(D_2\perp Z_9\): it is vertical at \(a\), so kills every
shallow pure profile. The other cases are an original unary
parent of a tree through size eight, or a size-seven child
with one extra leaf. The former reduces to \(H\perp Z_8\);
the latter multiplies its \(D_2\) action by the common forward
clock, using \(H\perp Z_7\). Equal-clock decoder corrections
cancel literally. The \(D_3\) tie now gives \(D_3\perp Z_8\).
Using the true old/new adjoint lift and a unique large child,
ordinary order twelve requires at most \(D_0,\ldots,D_4\)
on \(Z_7\), \(D_0,\ldots,D_3\) on \(Z_8\),
\(D_0,\ldots,D_2\) on \(Z_9\), and the already pointwise
zero \(D_0,D_1\) above. The exact integrated-weight comparison
with smaller trees proves them. All six additional clock pads
of the original size-seven child also stay paid through fourteen.

The literal independent four-component rational field census
checks all **7,813** ordinary conditions through twelve and
all **336** retained size-seven-child placements. Of the
12,486 size-thirteen checks, 4,649 fail. The first is the
root with four leaves and a size-eight bush, with exact defect
\[
                b^\top[c^4\odot A(c^7)]-1/104
                   =-\frac{513269}{748197777600}<0.
\]
Thus the ordinary order is exactly twelve.

Replay with Python 3, SymPy and python-flint. The only
executable predecessors are the one-helper order-eleven packet
and its old seven-row source.

    python3 -B replay.py
    sha256sum -c SHA256SUMS
