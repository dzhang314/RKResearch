# A rational seventeen-row second-Beta inlet from a four-row same-clock group

There is a strict **rational seventeen-row** tableau with second Beta true on all **1,205 original rooted trees through size ten**. Its third-Beta row on sixteen is true through size nine, and both late outputs give all four early same-clock rough coordinates exactly zero mass. This is not an ordinary order-twelve method or an unrestricted stage bound. The shape mechanism is different from the [Jacobi-amplitude inlet](../erk12-early-live-e-jacobi-inlet): an independently adjustable fifth-child amplitude lives in a physical third difference, allowing the earlier Beta targets without global Jacobi orthogonality.

Use normalized rooted profiles \(F_t\), actual primitives \(U_t=|t|AF_t\), and Beta functionals
\[
 \ell_m(f)\coloneqq\int_0^1 (1-X)^m f(X)\,dX/m!.
\]
The literal leaf/adjoint identity used below is: if \(q(C-yI)\) and \(qA\) pay the corresponding multiplied and shifted functionals through grade \(k\), then \(q\) pays through grade \(k+1\) provided each relevant nonunary admits replacement of a small child by its equivalent leaves. The small-child equality is pointwise for honest sites and is separately justified for the balanced raw group.

## 1. A genuine charge on the third difference

Keep the six rational early rows and their polynomial tape \(B\) from the [early live-e construction](../erk12-early-live-e-two-mode-inlet). Let \(e=2h,\ z=wh\). At the old raw pair at \(e\), the first two child primitives are equal; the first differences appear at child size three. An incoming row affine in the two raw rows therefore has derivatives through size five built from the same affine child-size-three and size-four primitives. Through size eight any rooted profile with children all of size at most four is at most quadratic in the affinity parameter, since at most two children can have size at least three and the smaller primitives are constant.

The old two physical copies have parameters 0 and 1; the honest affine combination is at \(1/3\). Introduce physical copies at parameters 2 and 3, at the same clock \(e\). For the two new incoming rows, add actual taps null through child size four with prescribed size-five primitive additions \(\eta_2\varepsilon_t,\eta_3\varepsilon_t\), where \(\varepsilon_t\) is the original size-five source mode. These taps exist from the two earlier actual derivative corrections at \(w\) and \(r/h\) that independently control the \(L,K\) amplitudes of the six-row tape. Their two by two pivot and all other divisions are nonzero.

The interpolation weights on parameters \(0,1,2\) are \((5/9,5/9,-1/9)\). Pad them by zero at parameter 3 and write the physical third difference \(\theta=(-1,3,-3,1)\) on the whole group. It annihilates every quadratic in the parameter, and its added fifth-child amplitude is \(\eta=\eta_3-3\eta_2\). Modify the interpolation weights by a multiple of \(\theta\) to obtain a row \(W\) that represents the honest parameter \(1/3\) on quadratics and exactly preserves the original averaged size-five amplitude. In particular \(\theta\) has zero sum and changes one genuine input mode, not the scalar clock.

Through size eight, if a nonunary contains a child of size at least five, every other child has size at most two, unless there is just a unary. Such smaller primitives agree across the raw copies. If all children have size at most four, quadratic interpolation already gives the required identity at the honest affine parameter. The two raw-group directions \(W,\theta\) therefore both support the small-child replacement used in the Beta extensions through size eight; no individual raw row is declared honest.

## 2. Four linear amplitude equations and an actual high solve

Physical stages 7 and 8 are the tape at clocks \(z,r\), with the earlier derivative tap removing the \(K\) mode at \(r\). Fix \(h=1/5,w=3/2,r=1/4,a=3/5\). The two independently controllable later ordinary sites \(a,b\) are placed physically after the parameter-2 raw row and before parameter 3. Thus the first twelve physical rows, in order after the old six, are \(z,r,e_{t=2},a,b,e_{t=3}\).

Let \(R_4=X(X-z)(X-r)(X-e)\). Prescribe the degree-five amplitude polynomial \(G\) on these four fixed sites from the original tape, and write \(G=G_{\le3}+R_4(\lambda X+\mu)\). Form a separate polynomial
\[
 B\coloneqq (X-e)G+R_4(kX^2+dX+f).
\]
Solve the four linear conditions \(\ell_5G=\ell_3B=\ell_4B=\ell_5B=0\), plus \(ka^2+da+f=0\). This is a nonsingular rational system. Set \(b=-d/k-a\), so the last term in \(B\) is \(kR_6\) on the six pooled old sites and \(k\ell_5R_6=6\ell_6G\ne0\). The ordinary rows at \(a,b\) use the earlier two derivative taps to control \(G\) while suppressing \(K\).

On the six pooled clocks let \(r_5,r_6\) start as the scalar degree-five cardinals, using \(W\) on the raw group. Then \(r_5\) is true through six and \(r_6-(\ell_6G/\eta)\theta\) is true through six. Append physical stage 13 at \(x=37/100\) using the guarded beta-five leaf/adjoint solve, taking that true \(r_6\) for the adjoint. This pays Beta five through seven. On the seven pooled sites choose the beta-four cardinals through degree six and fix their raw \(\theta\) coefficient using the actual fifth-child moment. Its next linear marked requirement is exactly \(\ell_4B=0\): at each honest coordinate \((c-e)H=B(c)\) for the actual size-five amplitude \(H\), and the same-clock raw group vanishes on that multiplied mark. Appending \(y=83/100\) by the beta-four leaf/adjoint solve uses this beta-four reference and the true beta-five row. The beta-three reference on width fourteen has one scalar freedom; its second mark is similarly \(\ell_3B=0\). These statements concern the scalar and marked roots only. The missing largest unaries of the beta-four and beta-three references must still be paid.

The high solve only adds taps in actual through-five null spaces of earlier strictly available inputs. Hence it does not alter any previously asserted low profile or scalar/mark equation. For reproducibility, the early raw amplitude at parameter 2 is fixed before this solve by the following one-dimensional causal compatibility. Let \(V_b=R_6/(X-b)\), \(V_e=R_6/(X-e)\), \(A_m=\ell_mR_6\), and set
\[
 \begin{aligned}
 j_3&=\ell_4V_b-(A_3/A_5)\ell_6V_b,&
 j_4&=\ell_5V_b-(A_4/A_5)\ell_6V_b,\\
 d_3&=\ell_3V_e-(A_3/A_5)\ell_5V_e,&
 d_4&=\ell_4V_e-(A_4/A_5)\ell_5V_e .
 \end{aligned}
\]
Use
\[
 \eta_2=9V_e(e)
   \frac{(\ell_3G) j_4-(\ell_4G)j_3}{d_3j_4-d_4j_3},
 \qquad \eta_3=3\eta_2+1/7 .
\]
In the projection corresponding to the late-old donor \(b\), the only new earlier high receiver is the parameter-3 row. Its two available coefficients are proportional to \(\eta_2 d_m/(9V_e(e))-\ell_mG\), while the two required reads are \(j_3,j_4\). The displayed scalar equality aligns these. No numerical residual or assumed rank substitutes for the subsequent exact solve.

Here is how the remaining high conditions are verified. For each physical donor row before stage 13, compute actual null vectors on its earlier profiles through five. For each such tap, evaluate its complete vector of original size-six reads. Propagate its coefficients to the reconstructed stages 13 and 14 using their literal defining adjoints. The two resulting systems, for the high unaries of the beta-four reference at thirteen and beta-three reference at fourteen, have rank five and admit the exact right-hand side. Read off rationals by row reduction, rebuild both physical receivers, and replay every original condition. This gives beta four **and** beta five through seven on thirteen, beta four through eight on fourteen, and an independent beta-three reference through seven on the same fourteen. Both rooted recursions verify these results after the high solve.

## 3. Switch off the entire raw group before the final two transfers

Let \(r_3,q_4,q_5\) denote the three actual references just obtained, and write the two proposed extra clocks as \(u,v\). Set
\[
 s_2\coloneqq (1-u)(1-v)r_3-4(2-u-v)q_4+20q_5 .
\]
Every raw-group component in these rows is a combination of the two known physical vectors \(W,\theta\). Set the two coefficients of \(s_2\) there to zero. This is a two by two linear system for \((1-u)(1-v)\) and \(2-u-v\). The exact roots give \(u=e=2/5\) and \(v=6179079637044/5680759399715\), distinct from every other honest clock and from 1. In particular the new stage at \(e\) is a new honest physical receiver, not a re-labeling of the old rough coordinates.

On the honest old coordinates divide \(s_2\) by \((C-uI)(C-vI)\); set all four old raw output masses to zero. Choose the new masses at \(u,v\) from scalar moments zero and one, and call the full row \(q_3\). Polynomial division proves scalar degree eight. Put \(s_1=q_3(C-vI)\) on the first fifteen, then set the strict rows by
\[
 s_1A_{15}=(1-v)q_4-4q_5,\qquad q_3A_{16}=q_4 .
\]
The \(s_2,s_1\) identities pay the smaller rooted conditions and the literal adjoints pay the unaries. The two newly active stages are pointwise honest through child size four, by subtracting the old honest contributions in their adjoint equations. Since the raw outputs are now zero, the ordinary small-child argument applies through size nine. The construction gives all 486 original third-Beta conditions on sixteen.

Finally \(q_{2,i}=3q_{3,i}/(1-c_i)\) on the old sixteen, with the new mass chosen from \(\ell_2(1)\), and a strict append satisfying \(q_2 A_{17}=q_3\). This has clock 1 and \(q_2(I-C)=3q_3\). Every nonunary through ten still has a child of size at most four. Thus both actual transfers and both independent rooted recursions give all 1,205 second-Beta conditions. Nothing here claims first Beta through eleven or an ordinary order-twelve output.

## Replay

Use Python 3 and python-flint, pointing RK_RESEARCH_DIR at the published research directory. The dependent early tape code is hash-pinned. The checker performs exact rational linear algebra and two literal rooted recursions rather than floating-point tests of equalities.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
