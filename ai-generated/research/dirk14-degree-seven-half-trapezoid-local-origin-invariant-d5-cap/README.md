# Fixed old/last shape fails the necessary fifth-defect band

Keep the selected real twelve-old Jacobi bank, its five measured
sites, and the selected last proper reverse clock \(z\) of the
[real 20-stage order-13 fold](../dirk14-degree-seven-half-trapezoid-local-origin-order13/README.md).
Use the same literal new-to-old polynomial decoder fold with
zero sixth print and allowed seventh print. The eight new reverse
clocks are \(0,x_1,\ldots,x_6,z\), with seven distinct proper
clocks disjoint from the old measured labels and all new weights
nonzero. The scalar rule is exact through degree thirteen, and
the proper weights have the actual signed cardinal value.
Keep the marker chart
\[
  D_0=D_1=0,\qquad D_2,D_3\in\theta P_2,\qquad
                       M(\theta P_2)\subseteq\theta P_3 ,
\]
where \(M=N^{\mathsf T}\) in reverse coordinates and
\(D_j=M(wX^j)-wX^{j+1}/(j+1)\). No further early-clock equalities,
no penultimate-clock choice, and no final diagonal choice are
assumed in this exclusion.

Then this fixed old/last shape cannot have ordinary order
fourteen. The obstruction is uniform in the **six earlier
proper reverse labels**, not a failure of a fixed clock sample.
It does not exclude other old/last densities or other reverse
marker charts. It is independent of the positive degree-thirteen
quadrature witness.

## The actual \(D_5\) band is necessary

Write \(X=1-c\), let \(B(X)\) be the measured five-old-site hull,
and let \(D\) be the true old decoder of degree at most seven.
If \(u\) is a true stage profile, set
\(p=D(u_{\rm old})\), \(Z(u)=u_{\rm new}-p(c_{\rm new})\).
On all measured old rows the actual action is the primitive
\(J_c p\) plus the true seventh print with coefficient
\([c^7]p\); the measured sixth print is zero. The new fold
has the same primitive and printed coefficient, plus \(NZ(u)\).
Consequently
\[
 b^{\mathsf T}X^5 A u-\tfrac16 b^{\mathsf T}X^6u
 =D_5^{\mathsf T}Z(u)+[c^7]p\, b^{\mathsf T}X^5\delta_7
\]
where \(\delta_7\) is the complete physical seventh print.
The decoder-polynomial terms cancel by integration by parts
using actual scalar precision through degree thirteen.
Under order fourteen the left side is zero for all true profiles
through size eight: expand \(X^5,X^6\) and use the original
rooted weights, or their exact elementary stage powers in
the same integration-by-parts identity. With the literal scalar
profile \(u=c^7\), there is no \(Z(u)\) and the leading
coefficient is one. Thus \(b^{\mathsf T}X^5\delta_7=0\).

In the actual old bank use the three literal discrepancies
\(d=c^3h,\ cd,\ \rho_6=A_o c^6-c^7/7\), where \(h\) is the
original size-four discrepancy. Their true new profiles are
zero: \(d,cd\) use the pure sizes through seven and a leaf
pad, and \(\rho_6\) is the actual zero new sixth print. All
their measured old values vanish as well. Their decoded
polynomials have degree at most seven and vanish at the
five old measured clocks. The replay certifies independence
on the three leading coefficients, after building the actual
twelfth old row and full decoder. Hence their true residuals
span \(BP_2\) on the new sites. The identity above gives the
necessary condition \(D_5\perp BP_2\).

## Removal of the six earlier clocks

Put \(C_6=\prod_{i=1}^6(X-x_i)\), \(Q_7=C_6(X-z)\),
and \(\mu=B(X)(X-z)\). At every proper new site set
\(\theta_i=1/[B(X_i)Q_7'(X_i)]\), and \(\theta_0=0\).
On a proper site \(\omega_i=w_i/\theta_i\) has the exact
signed cardinal identity
\[
             \omega_i=\int B(X)Q_7(X)/(X-X_i)\,dX.
\]
All integrals without limits below are over \([0,1]\).
The true full hull is \(\mu C_6\); scalar exactness
through degree thirteen gives
\(\int\mu C_6=\int X\mu C_6=0\).

Represent \(X^5\) on the first seven actual donors
(the origin and six proper clocks) by
\(a_3(X)+(\theta/w)q_2(X)\), with \(a_3\in P_3,q_2\in P_2\).
Then \(P_5=X^5-a_3\) is monic, has zero \(X^4\)
coefficient, and \(P_5(0)=0\). The proper cardinal tests
for \(\omega_iP_5(x_i)=q_2(x_i)\) are
\[
     \sum_{i=1}^6\omega_i x_i^j P_5(x_i)/C_6'(x_i)=0,
                         \qquad j=0,1,2.
\]
By the displayed cardinal identity each sum is the integral
against \(\mu\) of the remainder of \(X^j P_5\) modulo \(C_6\).
When the degree exceeds five, the quotient has degree at
most one, so the two hull moments give exactly
\[
                     \int\mu X^j P_5=0,\qquad j=0,1,2 .
\]
The resulting three-coefficient system is live at the fixed
old/last shape. It also proves the actual frame
\(P_3+(\theta/w)P_2\) is square on these seven donors:
in a null relation the scalar part vanishes at zero,
the same three moments kill its remaining coefficients,
and its marker polynomial vanishes at six distinct sites.
Thus \(P_5\) is independent of the six earlier clocks.

In the full reverse matrix,
\(wX^5-wa_3-\theta q_2\) is supported only at the last
proper coordinate \(z\). Reverse lower triangularity
makes its \(M\) output supported only there. The
actual lower scalar and marker actions therefore give
\[
             D_5=-w J_XP_5+\theta p_3+\lambda e_z,
                         \qquad p_3\in P_3.
\]
The last physical tap contributes only the last axis;
its coefficient need not be computed. Pair with
\(B(X)(X-z)\) and \(XB(X)(X-z)\). The \(\theta p_3\)
term vanishes by seven-site barycentric interpolation
after canceling \(B\), since the remaining degrees are
at most five. The last-axis term vanishes literally.
The remaining signed sum, with the old zeros of \(B\)
added, is the integral of degree at most thirteen by
the actual scalar rule. Thus the two pairings are exactly
the negatives of \(\int\mu J_XP_5\) and
\(\int X\mu J_XP_5\).

The checker solves the three shape moments and certifies
\[
 \begin{aligned}
 \int\mu J_XP_5&\in(-0.000004075056,-0.000004075054),\\
 \int X\mu J_XP_5&\in(-0.000003002506,-0.000003002504).
 \end{aligned}
\]
Either strict sign contradicts the true required band.
Changing only the six earlier clocks cannot repair it.
At least the selected old/last density \(\mu\), or the
marker/fold hypotheses, must change. This does not assert
that the same first four old copies have no other
admissible old/last root.

## Replay

The only direct executable dependency is the original
order-thirteen replay, with its exact source and manifest
pinned. Its shape checker also revalidates the earlier
penultimate cubic, although that clock is not needed for
this calculation or the theorem. No six-clock sample and
no new tableau are used in evaluating the two signs.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
