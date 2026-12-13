# Endpoint moments exclude one coincident star in the SDIRK10 row-nine case

**Theorem.** Consider a fifteen-stage strict SDIRK tableau of rooted-tree order at least ten over a characteristic-zero field, with a unique zero quadratic stage defect at original physical row nine and exactly nine distinct abscissae among the fourteen nonzero-defect stages. Work in the genuine reversed chronology, so the clean stage is row seven. Suppose the first three reversed rows form a star at three singleton nonzero-defect labels, the fourth singleton is reversed row six, and the fourth reversed row has the same abscissa as the last reversed row. These hypotheses are incompatible.

This does not exclude a fourth singleton after the clean stage, a noncoincident fourth/last abscissa, or other openings. No sign condition, ordering of numerical abscissae, or distinctness of the clean abscissa from the dirty ones is assumed. The unrestricted real interval remains 15–17. This is a written argument with exact arithmetic, not a Lean certificate.

## 1. Which scalar polynomials are invisible on the seven-stage prefix?

Use the genuine \(E_j,F_j\) from the singleton feasibility reduction, restricted to the seven-stage prefix in the reversed chronology. Grade \(j\) means tree order at most \(j+1\). At the clean row there is exact evaluation through grade five, not grade six. The row-ten argument rules out \(E_3\)-rank five or less on this prefix. In fact \(E_3\) has rank six already on the six dirty predecessors, since the invertible prefix Volterra commutator takes \(E_3\) onto \(F_5\) and \(F_5=GE_3\), with \(G=\operatorname{diag}(\mathbf g)\) invertible on the dirty slots. The clean coordinate axis belongs to \(E_4\). Thus \(E_4,E_5\) both have rank seven; \(F_4,F_5\) have ranks four and six by the same commutator identities. Through grade three the restricted ranks of \(E_j\) are \(1,2,4,6\), and those of \(F_j\) are \(0,0,1,2\).

Let \(a\) be the clean abscissa in the chosen reversed chronology, \(\gamma\) its Gauss half-weight, and use
\[
 X\coloneqq c/\gamma-1,\qquad Z\coloneqq 2g/\gamma^2,\qquad
 x_\star\coloneqq a/\gamma-1,\qquad N\coloneqq A/\gamma-I .
 \tag{1}
\]
The operators acting on polynomials below mean their actions on evaluated stage vectors. Write \(\mathcal H_j\) for ordinary scalar polynomials of degree at most \(j\) whose evaluated clock vectors lie in the restricted \(F_j\). The quotient by \(F_j\) is spanned by clock evaluations, so \(\dim\mathcal H_j=j+1-\dim E_j+\dim F_j\).

The endpoint-moment lemma applied to the actual clean probes \(\mathbf e_7^\top(A/\gamma)^k\), \(0\le k\le5-j\), gives the tests in the normalized variable
\[
              f(x_\star)=0,\qquad
              \int_{-1}^{x_\star} X^k f(X)\,dX=0
                         \quad(0\le k<5-j).
 \tag{2}
\]
The nonzero interval length is \(a/\gamma\), and all required integers through five are units. In grade three the actual invisible space is zero, even though (2) permits a line of cubic profiles. In grade four \(\mathcal H_4\) has dimension two inside the three-dimensional kernel of (2). In grade five the endpoint value is the only scalar test and saturation gives all quintics vanishing at \(x_\star\), including those of degree less than five. We now identify the grade-four two-plane in the stated star.

## 2. Use its two quartics to fix the fifth clock and its defect ratio

Write the first three clocks as \(0,u,w\), with \(w=2-u\), and put
\[
           \kappa(X)\coloneqq1+2X-X^2,\qquad
           h\coloneqq\kappa(u),\qquad
           \delta\coloneqq Z-\kappa(X).
 \tag{3}
\]
The first three singleton residuals are \(1,h,h\), with \(h\ne0\). The singleton graph is \(Z=\kappa(X)\); a stage at a doubled dirty label is off that graph by simplicity of the complete intersection. Rows four and five use different doubled labels by the six-dirty-row rank test. Call their clocks \(s,t\) and their residuals \(z_s,z_t\). All four singletons occur among the six dirty predecessors. In this subcase \(s=\ell\), the fixed last normalized clock:
\[
                    s=1/\gamma-2.
 \tag{4}
\]
In particular \(s\ne0\), because the first stage is at a singleton label.

Let \(L(X)\) be the affine interpolant of the two deviations \(\delta_s,\delta_t\) at \(s,t\), and let \(L_Z(X)\) interpolate \(z_s,z_t\) there. These are defined since \(s\ne t\). On the six dirty predecessors the polynomials
\[
     \delta(X-s)(X-t),\qquad \delta(\delta-L)
 \tag{5}
\]
vanish. Their scalar traces, up to sign, are \(\kappa(X)(X-s)(X-t)\) and \(\kappa(X)(\kappa(X)+L(X))\). Equivalently use the two traces
\[
          f_1\coloneqq\kappa(X)(X-s)(X-t),\qquad
          f_2\coloneqq\kappa(X)L_Z(X).
 \tag{6}
\]
Indeed \(\kappa+L=-(X-s)(X-t)+L_Z\) by their leading coefficient and their values at \(s,t\). Each evaluated trace is in the restriction of \(F_4\) to the six dirty rows: subtract its scalar trace from the corresponding combination of (5), leaving \(Z\) times a grade-two polynomial. Here \(F_4=\operatorname{diag}(\mathbf Z)E_2\).

Also let \(r(X)=r_0(\gamma(1+X))\), where \(r_0(c)=L_5(c)/(c-a)\) and \(L_5\) is monic shifted Legendre. The first complete-intersection relation has trace \(r\) and vanishes on the dirty rows, so its evaluated trace likewise lies in \(F_4\) there. It satisfies \(r(x_\star)\ne0\), and the exact clean row gives \(\int_{-1}^{x_\star} r(X)\,dX=r(x_\star)\): applying \(A/\gamma\) to this relation at the clean row has only its unit diagonal term. The traces \(f_1,f_2,r\) are independent. The first two are divisible by \(\kappa\) and are independent since \(f_1/\kappa\) vanishes at \(s\) while \(f_2/\kappa\) takes value \(z_s\ne0\); the remainder of \(r\) modulo \(\kappa\) is nonzero by the published star guard. Thus an explicit basis of the actual invisible two-plane is
\[
      f_i-\frac{f_i(x_\star)}{r(x_\star)}r,\qquad i=1,2.
 \tag{7}
\]
To see membership, the corresponding \(Z\)-correction works on the six dirty predecessors and both sides vanish at the clean row. The dimension in §1 then gives a basis.

Use the integral condition of (2) on (7). If
\[
  \mathcal L f\coloneqq\int_{-1}^{x_\star}f(X)\,dX-f(x_\star),\qquad
  \alpha\coloneqq\mathcal L[\kappa(X)(X-s)],\qquad
  \mu\coloneqq\mathcal L\kappa,
 \tag{8}
\]
then \(\mathcal L f_1=\mathcal L f_2=0\). The finite guard below verifies \(\alpha\ne0\) for all possible \(a\) at the fixed \(s\) in (4). The first identity fixes the fifth clock; the second fixes the ratio of the two residuals:
\[
 t=\frac{\mathcal L[X\kappa(X)(X-s)]}{\alpha},\qquad
 z_t=\xi z_s,\qquad
 \xi\coloneqq1-(t-s)\mu/\alpha .
 \tag{9}
\]
The second formula follows by writing \(L_Z=z_s+(z_t-z_s)(X-s)/(t-s)\). In any actual tableau \(\xi\ne0\) since \(z_s,z_t\ne0\); it is also checked in the replay. No absolute-value or sign test is needed.

## 3. Two genuine fifth-row constraints are affine in the remaining scalar

Define the following clock expressions:
\[
 D_x(h)\coloneqq(x-4)h+4x,\qquad
 \lambda_x\coloneqq(x-4)\kappa(x)+4x .
 \tag{10}
\]
The actual primitive identities and first-four chronology of the star give \(D_s(h)\delta_s=4s(h-\kappa(s))\) and
\[
 z_s=\frac{h\lambda_s}{D_s(h)},\qquad
 z_t=\frac{h\psi}{D_s(h)},\qquad
 \delta_t=\frac{V(h)}{D_s(h)},\qquad
 \psi\coloneqq\xi\lambda_s,\qquad V(h)\coloneqq h\psi-\kappa(t)D_s(h).
 \tag{11}
\]
The first equality follows by adding \(\kappa(s)\) to \(\delta_s\), and the second uses (9). The denominator \(D_s(h)\ne0\) because \(s(h-\kappa(s))=s(s-u)(s-w)\ne0\) at the doubled label \(s\). The residual \(z_s\ne0\) then gives \(\lambda_s\ne0\), and \(\delta_s\ne0\) because row four is off the graph.

**The first complete-intersection polynomial at row five.** Let \(R_0+R_1X=r\bmod\kappa\), and let \(v=2-R_1/R_0\) be the fourth singleton clock, as in the published star proof. Put
\[
      p_0(X)\coloneqq R_0X(X-v),\qquad
      H_0(X)\coloneqq\frac{r(X)-p_0(X)}{\kappa(X)} .
 \tag{12}
\]
The division is exact by the remainder identity with \(v\). The restriction of the complete-intersection polynomial to the graph is \(P(X,\kappa)=p_0(X)(h-\kappa(X))/h\); consequently
\[
                   P(X,Z)=r(X)-Z[H_0(X)+p_0(X)/h+q\delta] .
 \tag{13}
\]
Evaluate at the actual row four and use (11). The algebraic cancellation is
\[
 \begin{aligned}
 r(s)D_s(h)-h\lambda_s H_0(s)-\lambda_s p_0(s)
   &=(h-\kappa(s))[(s-4)p_0(s)-4sH_0(s)],\\
 q&=q_s D_s(h)/h,\qquad
 q_s\coloneqq\frac{(s-4)p_0(s)-4sH_0(s)}{4s\lambda_s}.
 \end{aligned}
 \tag{14}
\]
Here \(h-\kappa(s)\ne0\), \(s\ne0\), and \(\lambda_s,h\ne0\); the cancelled factors correspond to actual nonzero residuals/deviations. Substituting (11) and (14) into the actual row-five equation \(P(t,z_t)=0\) gives the affine equation
\[
       R(h)\coloneqq r(t)D_s(h)
                  -\psi[hH_0(t)+p_0(t)+q_s V(h)]=0 .
 \tag{15}
\]

**The actual grade-four pure primitive at row five.** Since \(XZ\) is a genuine grade-three pure column, \((I+N)(XZ)\in F_4=\operatorname{diag}(\mathbf Z)E_2\). Its quotient has the form \(Q(X)+\beta\delta\), with \(\deg Q\le2\). On the three singleton opening rows \(N(XZ)=0\), so \(Q(X)=X\) by three distinct values and nonzero \(Z\). Therefore \(N(XZ)=\beta Z\delta\) on all actual stages. On the first three rows \(XZ=hX\); strict triangularity and \(NX=\delta/2\) at row four then give \(\beta=h/(2z_s)\).

On the first four rows the evaluated input \(XZ\) is equal to \(hX+h(4-s)\delta/4\): this follows from \(XZ-hX=X\delta-X(h-\kappa(X))\) and \(D_s(h)\delta_s=4s(h-\kappa(s))\). The strictly triangular \(N\) at row five thus yields
\[
           (4-s)z_s (N\delta)_5=2\delta_t(z_t-z_s).
 \tag{16}
\]
The actual \(N\delta\) identity from the star gives \((N\delta)_5=(D_t(h)z_t-h\lambda_t)/(3h)\). Insert (11) and multiply by \(3D_s(h)^2/h\) in (16) to obtain the second affine equation
\[
 Q(h)\coloneqq(4-s)\lambda_s[\psi D_t(h)-\lambda_t D_s(h)]
                     -6(\psi-\lambda_s)V(h)=0 .
 \tag{17}
\]
These are separate necessary equations: (15) is the global algebraic membership of the fifth pair, while (17) is the genuine grade-four primitive constraint with the row-five predecessor list. They use neither grade-six clean exactness nor a feasibility assertion for the later rows.

## Exact arithmetic transfer

The standard-library checker verifies that the determinant of the two affine coefficient rows of \(R,Q\) (columns constant and linear in \(h\)) is nonzero at all five reductions of the clean Gauss node, at each of the split primes 313 and 1997. It independently derives the monic shifted \(L_5\) roots, Gauss half-weights, the polynomial quotient in (12), and the two moments for (9). It guards \(r_0(a)\), \(\gamma\), \(R_0\), \(\alpha\), \(t-s\), \(\xi\), \(s\), and \(\lambda_s\); the fixed rational denominators are prime to both primes.

All constant coefficients belong to \(\mathbb Q(a)\). At a place over either prime, the monic \(L_5\) makes \(a\) integral, the split roots are simple, and the verified constant denominators are units. The nonzero residue determinant therefore lifts to a nonzero determinant over characteristic zero. The affine system has no common scalar solution over any characteristic-zero field containing \(a\). In particular it cannot hold at the actual \(h\ne0\). The unknown \(h\), \(D_s(h)\), stage residuals, and coefficients are **not** reduced modulo a prime.

Run `sha256sum -c SHA256SUMS` and `python3 -B check.py | diff - exact-replay.log`. The prior mathematical inputs are pinned at `SOURCE-REVISION` via `PINNED.tsv`; `ENDPOINT-NOTE-SHA256` binds the [published endpoint-moment argument](../../PROOF-CORE.md#2-how-many-clock-directions-linear-tests-distinguish) at the same revision.

An independent calculation recovered both affine equations from the uncancelled stage conditions and reproduced the ten nonzero determinants. The exclusion uses membership of the two corrected quartics in the actual defect space and the paid grade-five tests; it does not require their independence as an additional hypothesis.
