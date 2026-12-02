# Quiet complementary: first at eleven, second at twelve, third at fourteen

**Result.** The real fixed literal quiet complementary rank-seventeen
chart cannot have \((i_p,i_a,i_b)=(11,12,14)\).
The proof handles both silent and nonzero first taps at the actual
post-third rough row 15. A true quadratic mark kills both rough
successors in an independent genuine adjoint test at original row12.
Other first-at-eleven or first-at-ten chronologies remain open.

Use the same actual re-anchored strict tableau and notation as the
[previous quiet packets](../erk12-nineteen-quiet-complementary-last-raw-first-tap/README.md).
Write \(p,a,b,c,d\) for the five fixed positive honest clocks in
physical order; \(c,d\) are at 16,17. Let \(\rho=c_{13}\) and
\(\tau=c_{15}\) be the two literal rough rows after \(p\).
They are distinct signed head labels, distinct also from the four
later honest labels, and both their \(s\)-reads are nonzero.
Neither rough time is assumed different from 0 or 1.
There is exactly one rough row between the first and third
honest positions, namely physical13. By the
[earliest rough-tap theorem](../erk12-nineteen-quiet-complementary-earliest-rough-tap/README.md),
its actual \(AP_{13}=A_{13,11}\ne0\) since rough15 follows third.
The genuine \(AP\)-read at 15 is allowed to be zero.

## 1. The middle rough clock lies in a fixed cubic algebra

As in the [packed-donors calculation](../erk12-nineteen-quiet-complementary-packed-donors/README.md),
the three true \(sP_2\) moments on \(AP\in E_7\) give its Cauchy
row \(N/[G_p(X)(X-\rho)(X-\tau)]\), with \(\deg N\le2\).
Both actual rough labels are included in the denominator even if
the latter residue is zero. Use the fixed comparison cubics
\(C_a,C_b\) of that calculation, with \(P_a=P_{p,a}\),
\(P_b=P_{p,b}\) the actual compared rough polynomials.
Since the actual two compared rows for \(a\) precede both rough
columns, strictness gives \((X-\rho)(X-\tau)\mid P_a\).
The four fixed honest values give the exact cubic identity
\[
 -N\,P_a/[(X-\rho)(X-\tau)]=C_a .
\]
Its checked nonzero leader forces \(\deg N=2\).
Write \(N=\xi n\), \(\xi\ne0\), \(n\) monic quadratic.
It divides the fixed cubic \(C_a\), so for its nonzero leader
\(\ell_a^*\) and one genuine root \(u\) of \(C_a\) we have
\(C_a=\ell_a^*(X-u)n\). No squarefreeness of \(C_a\) is assumed.

Strictness at \(b\) still gives \(X-\tau\mid P_b\).
The genuine cubic leader law and the three later honest contacts
give, with \(H=(X-b)(X-c)(X-d)\),
\[
            -N\,P_b/(X-\tau)=(X-\rho)C_b+\beta H .              \tag{1}
\]
The right and left have the same quartic leader by the law;
their difference after subtracting \((X-\rho)C_b\) has degree
at most three and the three roots \(b,c,d\).
Reducing (1) modulo \(n\) gives
\[
           R_X-\rho R_0+\beta R_H=0,\qquad
           R_X=\operatorname{rem}_n(X C_b),\
           R_0=\operatorname{rem}_n(C_b),\
           R_H=\operatorname{rem}_n(H).
\]
The determinant of the two coefficient columns \(R_0,R_H\)
is a unit in the cubic algebra by the exact replay below.
Thus it fixes \(\rho=\det(R_X,R_H)/\det(R_0,R_H)\) and
\(\beta=-\det(R_0,R_X)/\det(R_0,R_H)\) for every genuine \(u\).
In particular the polynomial
\[
             T_b=\bigl((X-\rho)C_b+\beta H\bigr)/n
\]
is exact, and (1) states \(\xi P_b=-(X-\tau)T_b\).
Only its evaluations at \(\rho\) and \(a\) will be needed.
They can be computed by division by \(n(\rho),n(a)\):
the first is nonzero by \(s_{13}AP_{13}\ne0\) and the second
by the actual honest residue. We never divide by \(n(\tau)\).

## 2. Two genuine marked advances and their exact affine forms

Put \(\sigma_z^0=n(z)/[(z-\rho)G_p'(z)U_1(z)]\)
for \(z=a,b,c,d\). The actual Cauchy residues give
\(s_{i_z}=\xi\sigma_z^0/(z-\tau)\).
These four fixed inverse factors are nonzero.
Use \(y_z=1-z\), \(\gamma=2y_d/3\),
\[
 r_z=\omega_z y_z,\quad t_z=r_z(y_z-\gamma),\quad
 F_z=\omega_z y_z^2/2,\quad Q_z=\omega_z y_z^2(y_z-y_d)/3 ,
\]
and let \(\mathcal S(E_1,E_2)\) solve the scalar system with rows
\((r_c,r_d)\) and \((t_c,t_d)\). Its determinant is nonzero.
These are the two original \(\widehat bY\) and
\(\widehat bY(Y-\gamma I)\) adjoints in the
[literal fixed pooling theorem](../erk12-nineteen-uncoupled-literal-fixed-merge/README.md).
They give all the exact late constants
\[
 W_{dc}=A_{17,16}=\omega_c y_c^2(y_c-y_d)/(\omega_dy_d^2),
 \qquad G_d=-F_d,\quad G_c=\omega_c y_c^2(y_c/y_d-3/2).
\]
Here \(G_z=g_{i_z}/\eta\), \(\eta=1-\kappa\ne0\).
With \(g=sL(C)\), the polynomial \(\ell_\tau=(\xi/\eta)L\)
is the affine interpolant of \(G_c(c-\tau)/\sigma_c^0\) and
\(G_d(d-\tau)/\sigma_d^0\) at \(c,d\). In particular
\(G_z=\sigma_z^0\ell_\tau(z)/(z-\tau)\).
Write \(D_{cd}(X)=(X-c)(X-d)\) and
\(\epsilon=(G_d/\sigma_d^0-G_c/\sigma_c^0)/(c-d)\), so
\(\ell_\tau(\tau)=\epsilon D_{cd}(\tau)\).

For \(j=0,1\), the genuine row \(sC^j(C-\tau I)\) kills \(E_7\),
and hence \(sC^j(C-\tau I)A\) lies in \(W=K+sP_3(C)\).
It has zero \(K\)-component since \(s_{18}=s_{19}=0\),
\(h_{18}\ne0\), and strictness gives the zero 18 read.
Let \(V_j\in P_3\) be its actual scalar output polynomial after
factoring out \(s\), as in the
[last-rough advance proof](../erk12-nineteen-quiet-complementary-last-raw-first-tap/README.md).
The grade budget is exactly the stated \(sP_2\) one.
Marking by \(C-\tau I\) is essential: any actual coefficient of
the rough row 15 is now literally zero, not projected away.

At original columns \(d,c,\tau,b\), the only remaining later
contributors in this marked row are the available honest scores.
In particular the two original corrected reverse rows at
physical15 give
\[
 (\xi A_{i_c,15}/s_{15},\,\xi A_{i_d,15}/s_{15})
      =D_{cd}(\tau)(J_c^*,J_d^*),\qquad
 (J_c^*,J_d^*)=\mathcal S(\epsilon,0).
\]
Define constants
\[
 U_j=\sigma_c^0 c^j J_c^*+\sigma_d^0 d^j J_d^*,\qquad
 U_{cj}=\frac{\sigma_d^0 d^j W_{dc}}{\sigma_c^0(c-d)} .
\]
The actual \(V_j(d),V_j(c),V_j(\tau)\) therefore agree with
\[
 Q_{j,\tau}(X)=(U_j+U_{cj})D_{cd}(X)
                        +(c-\tau)U_{cj}(X-d).
\]
This includes \(V_j(c)=(c-\tau)(c-d)U_{cj}\), because only
the actual row17 contributes at 16.
For \(b\) let \((W_c^*,W_d^*)\) be the solution
\[
 \mathcal S\bigl((b-\tau)F_b+\sigma_b^0\ell_\tau(b),\
                                      (b-\tau)Q_b\bigr).
\]
These are genuinely \((b-\tau)\) times the two literal taps into
column14 from rows16,17. The corrected weight rows have
zero at 15, and the marked \(s\)-row kills it too.
Thus
\[
 V_j(b)=\frac{\sigma_c^0 c^j W_c^*+\sigma_d^0 d^j W_d^*}{\sigma_b^0}.
\]
This expression and \(Q_{j,\tau}(b)\) are both affine functions
of \(\tau\). At the polynomial specialization \(\tau=b\), the
scaled taps are \(\sigma_b^0D_{cd}(b)(J_c^*,J_d^*)\), so their
difference vanishes exactly. It follows that
\[
 V_j(X)=Q_{j,\tau}(X)+\lambda_j D_{cd}(X)(X-\tau),\qquad
 \lambda_j=\left.
   \frac{V_j(b)-Q_{j,\tau}(b)}{D_{cd}(b)b}\right|_{\tau=0}.
                                                                  \tag{2}
\]
The true interpolation uses the four distinct \(b,c,d,\tau\);
the unrelated \(\tau=0\) is coefficient extraction and
\(bD_{cd}(b)\ne0\).

## 3. Actual columns 13 and 12 give different affine equations

At rough13 use \(\phi_0(X)=X-\tau\).
The normalized taps from \(b,c,d\) are
\[
 J_{b,\rho}= -f(b)(\rho-\tau)T_b(\rho),\qquad
 (J_{c,\rho},J_{d,\rho})
      =\mathcal S\bigl(\ell_\tau(\rho)-r_b J_{b,\rho},-t_b J_{b,\rho}\bigr).
\]
Each \(J_{z,\rho}\) means \((\xi/s_{13})A_{i_z,13}\).
The first is the actual \(P_b\) comparison and (1);
the others are the original two reverse identities on column13.
Any rough15 contribution to the **marked** \(s\)-advance is zero.
Its actual contact is therefore
\[
               E_0(\tau)=V_0(\rho)
                    -\sum_{z=b,c,d}\sigma_z^0 J_{z,\rho}=0.       \tag{3}
\]

At actual column12 use the different true mark
\(\phi(X)=(X-\rho)(X-\tau)\in P_2\).
Both genuine rough successors 13 and 15 are now killed.
The one honest tap from \(b\) is fixed by the genuine grade-six
cardinal at the earlier honest donor \(a\), exactly as in the
[one-late-rough comparison](../erk12-nineteen-quiet-complementary-one-late-rough/README.md):
\[
 W_{ba}=A_{14,12}=
 f(b)\bigl[-\sigma_a^0 T_b(a)+K_{p,b}(a)/F'(a)\bigr].
\]
The factor \(a-\tau\) has canceled from
\(s_{i_a}P_b(a)=-\sigma_a^0T_b(a)\), so this is independent of \(\tau\).
The two original reverse rows give the two other actual taps
scaled by \(a-\tau\):
\[
 (\widetilde W_{ca},\widetilde W_{da})
   =\mathcal S\bigl((a-\tau)(F_a-r_bW_{ba})+\sigma_a^0\ell_\tau(a),\
                                  (a-\tau)(Q_a-t_bW_{ba})\bigr)
\]
and \(\widetilde W_{ba}=(a-\tau)W_{ba}\).
Because \(\phi=\phi_1-\rho\phi_0\) with \(\phi_1=X(X-\tau)\),
its actual column12 identity is
\[
     E_a(\tau)= V_1(a)-\rho V_0(a)
               -\frac{\sum_{z=b,c,d}\sigma_z^0(z-\rho)
                                          \widetilde W_{za}}
                      {\sigma_a^0}=0.                           \tag{4}
\]
Here the new test is truly on an earlier honest donor; taking
two variants of (3) at the same rough column does not give this
independent constraint.

By (2)–(4), both \(E_0,E_a\) are affine in the **actual** \(\tau\)
over the fixed cubic algebra; all components of the right-hand
sides are affine, with the two \(\lambda_j\) already constant.
A common root would force the determinant of their two
coefficient rows to vanish.

## 4. Exact cubic-algebra check

[replay.py](replay.py) uses the exact fixed cardinals of the
packed-donors computation and the rank-three cubic-algebra
arithmetic of the one-late-rough replay. The split prime
1013 has five separate \(D/132\) residues \(347,468,507,546,667\).
The products of unit norms for the remainder determinant and
the final affine-coefficient determinant, over all 120 actual
clock assignments, are respectively **629** and **253**.
All other denominators are tested as units in the fixed field
or in the full three-dimensional cubic algebra; in particular
no embedding of \(u\) is discarded. The monic quotient is finite
free of rank three over the local coefficient ring at any
extending place of 1013. Invertible reduction of the actual
multiplication matrices proves the corresponding elements are
units before reduction. Thus neither determinant can vanish
at the genuine real \(u\), and no varied real \(\tau\) was
reduced. This excludes only the stated physical chronology.
