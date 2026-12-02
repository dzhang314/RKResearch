# Quiet complementary: first at ten cannot be followed by eleven

**Result.** In the real fixed literal quiet complementary rank-seventeen
chart, both physical triples \((10,11,14)\) and \((10,11,15)\)
are impossible. The three actual rough rows after \(p\) may have
any pattern of silent versus nonzero first taps. The proof keeps
the last rough in its real place on either side of \(b\); a paid
quadratic mark kills both later rough successors at the earliest
rough column. The quiet chart now has eight remaining position
triples, not a complete exclusion.

Use the actual re-anchored setup and grade from the
[preceding two-mid-rough proof](../erk12-nineteen-quiet-complementary-two-mid-rough/README.md).
The five distinct fixed positive honest clocks \(p,a,b,c,d\)
are in physical order, with \(p,a\) at 10,11 and \(c,d\) at
16,17. The third \(b\) is physical 14 or 15.
The three rough rows after \(p\) are old12, old13 and the
one remaining old14/15, with clocks \(x,\rho,\tau\), respectively.
All are true signed head contributors with nonzero \(s\)-reads,
have distinct labels, and are disjoint from \(a,b,c,d\) by the
[previous clock-separation proof](../erk12-nineteen-quiet-complementary-packed-donors/README.md).
The rough times need not be in \((0,1)\).

## 1. The entire true cubic and the literal three raw comparisons

Use the actual grade-six \(p\)-indicator \(P\), \(U_1(z)=(AP)_{i_z}\)
on later honest indices, the Cauchy denominator
\(G_p(X)(X-x)(X-\rho)(X-\tau)\), and the fixed cubics \(C_a,C_b\)
as in the cited proof. All three true raw labels are included
irrespective of the actual \(AP\)-residues there.
Since the true \(AP\) has its three paid \(sP_2\) moments,
the numerator \(N\) has degree at most three.
The first two actual rows precede all three raw labels, so
\((X-x)(X-\rho)(X-\tau)\mid P_{p,a}\). The four fixed honest
comparisons yield
\[
          -N P_{p,a}/[(X-x)(X-\rho)(X-\tau)]=C_a .
\]
Because its nonzero cubic leader \(\ell_a\) is verified, the
normalized numerator \(n=N/\xi\), \(\xi\ne0\), is the entire
fixed monic \(C_a/\ell_a\). The genuine leader relation gives
\([X^3]\xi P_{p,b}=-\ell_b\) with \(\ell_b=[X^3]C_b\).

Write \(H(X)=(X-b)(X-c)(X-d)\), \(D_{cd}(X)=(X-c)(X-d)\) and
\(u_z=n(z)/(G_p'(z)U_1(z))\). All later honest residues are
nonzero, so \(n(z),u_z\ne0\).
Set \(\sigma_z=u_z/[(z-x)(z-\rho)]\), giving the actual
\(s_{i_z}=\xi\sigma_z/(z-\tau)\).
On \(b,c,d\), the true polynomial \(\xi P_{p,b}\) has
values \(-(z-x)(z-\rho)(z-\tau)C_b(z)/n(z)\).
By cubic interpolation with its fixed leader, its reads at
the three raw labels are
\[
 \begin{aligned}
  \xi P_{p,b}(\tau)&=H(\tau)K(x,\rho),\\
  \xi P_{p,b}(\rho)&=H(\rho)K(x,\tau),\\
  \xi P_{p,b}(x)&=H(x)K(\rho,\tau),\\
  K(v,w)&=\sum_{z=b,c,d}\frac{(z-v)(z-w)C_b(z)}{n(z)H'(z)}
                                                       -\ell_b .
 \end{aligned}                                                  \tag{1}
\]
This is the same literal cardinal cancellation as in the
two-mid-rough proof, here with a third factor. In particular
it never divides by \(n\) at any rough label.
The function \(K\) is symmetric and affine in each variable.

Use \(r_z,t_z,F_z,Q_z,\mathcal S,W_{dc},G_c,G_d\) from the
[true two-adjoint calibration](../erk12-nineteen-quiet-complementary-two-mid-rough/README.md#2-literal-marked-advances-with-an-actual-two-rough-change-of-column).
In particular \(\mathcal S\) is the inverse of the fixed
two-by-two matrix with rows \((r_c,r_d),(t_c,t_d)\), and
\(G_z=g_{i_z}/\eta\).
The affine polynomial \(\ell=(\xi/\eta)L\) is interpolated
at \(c,d\) by \(G_z(z-x)(z-\rho)(z-\tau)/u_z\).
Use the scaled actual tap \(J_{z,w}=(\xi/s_{i_w})A_{i_z,i_w}/D_{cd}(w)\)
for \(w\in\{x,\rho,\tau\}\), \(z=b,c,d\). For example at \(w=\tau\)
and \(w=\rho\) the actual \(b\) taps are
\[
 J_{b,\tau}=f(b)(\tau-b)K(x,\rho),\qquad
 J_{b,\rho}=f(b)(\rho-b)K(x,\tau);
\]
at \(w=x\) interchange \(x,\rho\) in the second formula.
The two original \(\widehat bY\) and quadratic \(q_*\) rows
then give the actual \(c,d\) taps from
\[
            (J_{c,w},J_{d,w})
                =\mathcal S(\ell(w)/D_{cd}(w)-r_b J_{b,w},
                                                           -t_b J_{b,w}).
                                                                  \tag{2}
\]
The raw receivers do not contribute to those two weighted
rows. If \(b=14\) and \(\tau\) is at 15, the actual tap
\(A_{i_b,i_\tau}\) is zero by strictness; its formula is still
the same by (1), not a nonzero timing assumption.

## 2. Factoring the two true marked row differences

For \(j=0,1\), \(sC^j(C-\tau I)A=sV_j(C)\) with
\(V_j\in P_3\), by the already paid \(sP_2\) grade, the exact
\(W=K+sP_3(C)\), and the vanishing \(K\)-coefficient at
physical 18. Its literal coefficient at raw \(\tau\) in the
*input row* is zero. Its four actual values at \(b,c,d,\tau\)
are thus the same calibration as in the two-mid-rough proof:
\[
 \begin{gathered}
 U_j(\tau)=\sum_{z=b,c,d}\sigma_z z^j J_{z,\tau},\quad
 A_j=\frac{\sigma_d d^j W_{dc}}{\sigma_c(c-d)},\\
 Q_{j,\tau}(X)=(U_j(\tau)+A_j)D_{cd}(X)
                                      +(c-\tau)A_j(X-d),\\
 V_j(X)=Q_{j,\tau}(X)+\lambda_jD_{cd}(X)(X-\tau).
 \end{gathered}
\]
For the value at \(b\), explicitly
\[
 V_j(b)=\sigma_c c^j W_c^*+\sigma_d d^j W_d^*,\quad
 (W_c^*,W_d^*)=\mathcal S((b-\tau)F_b/\sigma_b+\ell(b),
                                          (b-\tau)Q_b/\sigma_b).
\]
If \(\tau\) is physically after \(b\), any extra tap
from it into column \(b\) is killed by the actual mark.
As before, \(V_j(b)-Q_{j,\tau}(b)\) is affine in \(\tau\)
and vanishes at the formal specialization \(\tau=b\), so
\[
                  \lambda_j=
             \left.\frac{V_j(b)-Q_{j,\tau}(b)}
                              {bD_{cd}(b)}\right|_{\tau=0}.
                                                                  \tag{3}
\]
In particular this calibration is symmetric in \(x,\rho\).

Here is the exact simplification of the earlier actual
column comparison. For a fixed remaining raw \(v\), define
\[
 \begin{aligned}
 A_z(v)&=G_z(z-v)/u_z \quad(z=c,d),\\
 P_0(v)&=\frac{A_d(v)/(b-d)-A_c(v)/(b-c)}{c-d},\\
 E_b(v)&= f(b)\,\partial_w K(v,w),\\
 (E_c(v),E_d^0(v))&=\mathcal S\left(
 P_0(v)-r_bE_b(v)-\frac{F_b(b-v)}{u_bD_{cd}(b)},\
          -t_bE_b(v)-\frac{Q_b(b-v)}{u_bD_{cd}(b)}\right),\\
 E_d(v)&=E_d^0(v)+\frac{W_{dc}(c-v)}{u_c(c-d)(b-c)} .
 \end{aligned}                                                  \tag{4}
\]
All three \(E_z\) are affine scalar polynomials.
For a test raw \(w\in\{x,\rho\}\) and the other \(v\), the
algebraic literal-honest discrepancy satisfies
\[
 \frac{V_j(w)}{D_{cd}(w)}
             -\sum_{z=b,c,d}\sigma_z z^j J_{z,w}
       =(\tau-w)(b-w)\sum_{z=b,c,d}\sigma_z z^j E_z(v).
                                                                  \tag{5}
\]
The derivation is bookkeeping of exact polynomial factors,
not a projection that discards any original rough weights:
* Set \(\epsilon_v(u)=[A_d(v)(d-u)-A_c(v)(c-u)]/(c-d)\).
  The two normalized \(\ell\) reads at \(\tau,w\) are
  \(\epsilon_v(w),\epsilon_v(\tau)\) respectively.
  Since \(K(v,\cdot)\) and \(\epsilon_v\) are affine,
  \((J_{z,\tau}-J_{z,w})/(\tau-w)=d_z\) is constant in
  \(\tau\), with \(d_b=f(b)K(v,b)\) and other two reads
  \(\mathcal S(-\epsilon_v'-r_b d_b,-t_b d_b)\).
  Therefore the left side of (5), divided by \(\tau-w\),
  is \(\sum \sigma_z z^j d_z-A_j/(w-c)-\lambda_j\).
* Equation (3) expands to
  \(\lambda_j=V_j(b)|_{\tau=0}/[bD_{cd}(b)]
    -U_j(0)/b-A_j/(b-c)\).
  The \(b\)-read in the combined sum is
  \(d_b+J_{b,\tau}|_{\tau=0}/b=(b-w)E_b(v)\).
  For the other two reads use the linearity of \(\mathcal S\),
  \(1/\sigma_b=(b-v)(b-w)/u_b\), and the identity
  \[
  \epsilon_v(w)/b-\epsilon_v'
       -\ell(b)|_{\tau=0}/[bD_{cd}(b)]=(b-w)P_0(v).
  \]
  The last identity follows by inserting the two actual
  interpolating coefficients \(A_c(v)(c-w)c\) and
  \(A_d(v)(d-w)d\) at \(c,d\).
  Finally \(A_j[1/(b-c)-1/(w-c)]\) contributes the last
  \(d\)-term of (4) after canceling \(b-w\), using
  \(1/\sigma_c=(c-v)(c-w)/u_c\). This gives (5).

At actual column \(\rho\) (old13), the only later rough is
\(\tau\) and the mark kills it. Thus the left side of (5)
is genuinely zero for **both** \(j=0,1\) there, giving
\[
              \sum_{z=b,c,d}\sigma_z z^j E_z(x)=0
                                                \quad(j=0,1).  \tag{6}
\]
At actual column \(x\) (old12) there is also actual old13
at \(\rho\). Use the degree-two true mark
\((C-\rho I)(C-\tau I)\), i.e. \(V_1-\rho V_0\).
It kills **both** actual later rough coefficients, whereas
neither individual row need kill the one at \(\rho\).
Subtracting \(\rho\) times the \(j=0\) identity of (5) from
the \(j=1\) one for the actual column \(x\), we obtain
\[
                      \sum_{z=b,c,d}\frac{u_z E_z(\rho)}{z-x}=0. \tag{7}
\]
All removed factors are genuine: \(x,\rho,\tau\) are pairwise
distinct; none of them equals \(b,c,d\). This step is the extra
physical-cut test; no rough tap was set to zero merely because
its weight is zero.

## 3. Two fixed univariate eliminants without a slope guard

The two genuine three-site moments (6) place
\(\sigma_z E_z(x)\) on the barycentric line \(1/H'(z)\).
In particular the three values
\[
                  L_z(x)=u_z H'(z)E_z(x)/(z-x)
\]
are proportional to \(z-\rho\).
Define \(\widehat L_z(X)=H(X)L_z(X)\), genuine polynomials
of degree at most three. Thus the collinearity condition is
\[
 T(X)=(c-b)\widehat L_d(X)-(d-b)\widehat L_c(X)
                                      +(d-c)\widehat L_b(X),
 \qquad T(x)=0 .
\]
Moreover, with \(M=\widehat L_c-\widehat L_b\) and
\(N_0=b\widehat L_c-c\widehat L_b\), the same barycentric
line gives \(M(x)\rho=N_0(x)\), including if the line
scale or \(M(x)\) is zero.
By affineness of \(E_z\), multiplying (7) by \(H(x)\) has
the form \(B_0(x)+\rho B_1(x)=0\), with
\[
 B_i(X)=H(X)\sum_{z=b,c,d}\frac{u_z[X^i]E_z(X)}{z-X}
 \quad(i=0,1);
\]
the coefficient notation takes the constant or linear
coefficient of the polynomial \(E_z\), not of its evaluation.
These two fixed \(B_i\) have degree at most two.
Multiply this identity by \(M(x)\) and substitute, obtaining
the second fixed condition
\[
                       S(x)=0,\qquad S=B_0 M+B_1N_0,\quad
                       \deg S\le 5 .
\]
There is no division by \(M\) and no unhandled zero-slope case.

[replay.py](replay.py) specializes these exact scalar formulas
at the complete split primes 479 and 1013 using rational lifts.
At each prime all 120 orientations
preserve the degree-three and degree-five leaders and give
nonzero padded resultant. The products of the \(8\times8\)
Sylvester determinants are **5** modulo 479 and **304**
modulo 1013. All original denominators are units in the replay,
and the fixed \(D/132\) roots reduce distinctly at every
extending place. Hence the original padded matrix is invertible.
A common real root would give a nonzero evaluation vector
in its kernel, even if the unknown is outside the coefficient
field. No free real rough label is reduced at either prime.

Together with the previous quiet cuts, this leaves the eight
position triples
\[
 (10,12,14),(10,13,14),(10,12,15),(10,13,15),(10,14,15),
 \quad (11,13,14),(11,13,15),(11,14,15).
\]
The existing necessary genuine first-tap support exclusions still
apply inside these triples. This is a written real exclusion in
the stated scope, not a new unrestricted width lower bound.
