# Ordinary order-fourteen impossibility with two live proper repeated pairs

A real 20-stage tableau in the specified old-bank/local-\(D_1\) fold
cannot have ordinary order fourteen when its nine ordinary positions
have **two different repeated pairs** and otherwise distinct labels.
The proof covers every earlier/later placement of these pairs and
uses signed weights. It assumes both pooled repeated weights are
nonzero. It does not exclude additional repeated labels, a zero-pooled
ordinary group, a different old bank or a nonlocal \(D_1\), and is
not an unrestricted width bound.

## Exact original marked-moment budget

Keep the seven literal old rows and their degree-four decoder,
first two physical zero-weight raw zero helpers, and three actual
restores from the [repeated-proper fold](../dirk14-seven-old-repeated-proper-donor/README.md).
With raw lower-triangular \(N\), the literal original blocks are
\(A_{\rm new,old}=JD-NED,\ A_{\rm new,new}=N\): \(ED\) evaluates
the decoder and \(JD\) integrates it at the new clocks.
Only the old endpoints carry output mass. In the thirteen new rows
an early live proper co-site stage precedes all nine ordinary
positions; the final row is its opposite weighted mate at the same
reverse clock \(x=1-c\). All ordinary weights are nonzero.
Exactly two distinct ordinary proper labels are each repeated
twice, and their two pooled masses are live. The other five ordinary
labels are singleton; all seven distinct ordinary proper labels
differ from \(x\). The signed scalar quadrature is exact through
degree 13. No sign restrictions on the weights or monotonic
numerical clock ordering are imposed.

Use the actual reverse defects
\[
 D_j=N^\top(wX^j)-wX^{j+1}/(j+1),\quad
 X=1-c,\quad d=D_1,\quad h=N^\top d,\quad g=N^\top h.
\]
Assume \(D_0=0\) and that \(d_i=w_i x^2/2\) at the two opposite
co-site members and zero elsewhere. In particular \(d_f\ne0\).
No \(D_2\) tie or retained high adjoint condition is assumed.

The [one-repeat tail derivation](../dirk14-seven-old-repeated-proper-order14-tail-cap/README.md)
of the original-tree budgets works unchanged with two repeat labels.
For a child of size \(n\) the original \(p\)-leaf padded action and
the integrated-read comparison have size at most \(n+p+1\). With
\(c^p=(1-X)^p\), triangular elimination through \(p=1,2,3\)
at ordinary order fourteen gives actual
\[
                  d\perp Z_{12},\quad D_2\perp Z_{11},
                  \quad D_3\perp Z_{10}.
\]
The old unary decoder corrections have the endpoint factor and
degree at most five, so the first two true unary steps give
\(h\perp Z_{11},\ g\perp Z_{10}\).
The \(Z_7\) endpoint-factor polynomial plus helper span of the
literal old bank still holds: evaluation is injective on the eight
distinct proper labels including the zero-pooled co-site.
The true larger bushes extend this to \(BP_7\) inside \(Z_{10}\)
and \(BP_8\) inside \(Z_{11}\), with \(B(U)=U^2-1,\ U=2X-1\).
On the eight proper labels the scaled powers of degree \(0,\ldots,7\)
form a square Vandermonde. Consequently all pooled entries of
\(h,D_2,g,D_3\) vanish, and their helper entries vanish as well.
They have support only in the three vertical pair differences.
This precise degree budget, rather than an optional tie, is what
allows combining two columns of a repeated label.

## Last and penultimate placements

Let \(y\) be the last ordinary reverse clock. Its actual column can
reach only itself and the terminal co-site row. The true \(D_0,d\)
moments imply
\[
 h_y=d_fN_{fy}=-x^2 w_y y^2/[4(x-y)]\ne0.
\]
Thus \(y\) is the later member of one repeated pair.
If the penultimate ordinary clock \(z\) were singleton, \(h_z=0\)
would force its terminal tap to vanish. Its \(D_0,d\) moments
on \(z,y\) then give \(w_yN_{yz}/w_z=-z^2/[2(y-z)]\ne0\).
Since the remaining marked rows cannot tap that column,
\(g_z=h_yN_{yz}\ne0\), contradicting zero pooled \(g_z\).

If penultimate \(z=y\) were the earlier copy of the same label,
combine these two physical columns. Their two terminal weighted
entries sum to zero, since
\[
 w_f(N_{fj}+N_{fj'})=(w_f/d_f)(h_j+h_{j'})=0 .
\]
Their ordinary support consists of that one distinct node \(y\).
Dividing the pooled \(D_0,d\) balance by the **nonzero pooled**
weight would integrate degrees zero and one for \(\int_0^y\)
using only the node \(y\); the polynomial \(T-y\) contradicts this.
Thus \(z\) is the later copy of the **other** repeated label,
with \(z\ne y\).

## Delayed earlier copies: ordinary slots seven and six

Let \(a\) and \(b\) be the antepenultimate and fourth-last
ordinary clock positions respectively; there are nine ordinary
positions total. When combining both columns at a repeated label
\(\rho\), the terminal weighted entries cancel as above. Actual
\(D_0,d,D_2,D_3\) have zero pooled residuals there. After dividing
by the nonzero pooled ordinary mass, the combined causal support
therefore integrates all polynomials of degree at most three for
\(\int_0^\rho\).

If slot \(a\) is an earlier repeated copy, its mate is \(y\) or
\(z\). The combined ordinary support is then contained in
\(\{\rho,\sigma\}=\{y,z\}\), regardless of the other earlier copy.
The cubic \((T-\rho)(T-\sigma)^2\) vanishes on that support but
has strictly negative integral on \(0<T<\rho\), except at a
possible single zero. No such quadrature exists.

If slot \(a\) is singleton but \(b\) is an earlier repeated copy,
the combined support at repeated endpoint \(\rho\) and the
individual support at \(a\) are both contained in \(\{a,\rho,\sigma\}\).
There is no terminal tap at the singleton \(a\) either, since
\(h_a=0\). Integrating the cubic support polynomial on both
intervals therefore requires
\[
 a^2-2a(\rho+\sigma)+6\rho\sigma=0,\qquad
 \rho^2-2\rho(a+\sigma)+6a\sigma=0.
\]
Their difference is \((a-\rho)(a+\rho-8\sigma)\).
Since \(a\ne\rho\), substitution of \(\sigma=(a+\rho)/8\)
into the first expression gives \(3(a-\rho)^2/4\ne0\).
This rules out this second late placement as well.

## Both earlier copies before slots six and seven

Now \(a,b\) are two distinct singleton clocks; all of \(a,b,y,z\)
are distinct and strict positive in reverse units. The terminal
taps at \(a,b\) vanish. There are three reachable ordinary
labels \(a,y,z\) for column \(a\) and four labels \(b,a,y,z\)
for column \(b\), integrating exact degrees \(0,\ldots,3\) at
their respective endpoints. The cubic support for \(a\) implies
\[
                       A=a^2-2a(y+z)+6yz=0.
\]
For an ordinary column \(c_0\) put \(\mu_i(c_0)=w_iN_{ij}/w_j\).
The normalized \(y,z\) taps are now the corresponding exact
degree-two/three cardinal integrals. In particular
\[
 \begin{split}
 \mu_y(a)&=\frac{a^2(3z-a)}{6(y-a)(y-z)},&
 \mu_z(a)&=\frac{a^2(3y-a)}{6(z-a)(z-y)},\\
 \mu_y(b)&=-\frac{b^2 E_z}{12(y-b)(y-a)(y-z)},&
 \mu_z(b)&=-\frac{b^2 E_y}{12(z-b)(z-a)(z-y)},\\
 E_v&=b^2-2b(a+v)+6av .
 \end{split}
\]
The two earlier marked copies are too early to tap these columns.
Only the live later repeats contribute to the actual \(g\) reads
at \(a,b\), so the two rows above annihilate the same nonzero
vector \((h_y/w_y,h_z/w_z)\) because both singleton \(g\)'s are zero.
The cleared determinant numerator is
\[
 (3y-a)(z-b)E_z-(3z-a)(y-b)E_y
           =(y-z)\left[3(a-b)^3+(b-3a)A\right].
\]
All cleared denominators were differences of actual distinct
reachable sites and nonzero ordinary weights. With \(A=0\)
the numerator is strictly nonzero, contradiction. The argument
does not divide by any single \(y\) or \(z\) cardinal tap.
Together the three earlier-placement branches exhaust all physical
placements, without requiring a numerical search.

## Replay

The symbolic replay is standalone with Python 3 and SymPy.
The finite exact coefficient receipt uses stock Lean 4.36.0 with
no Mathlib; it checks the polynomial factors, not the entire analytic
tableau theorem. The earlier linked packets supply the old-bank
span and precise original defect lifts.

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
    env -u LEAN_PATH lean -j1 TwoRepeatTailReceipt.lean | diff -u expected-lean.txt -
