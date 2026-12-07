# Complete neutral nonfixed-host exclusion in the late-surplus four/four chart

**Theorem.** There is no real strict nineteen-stage ordinary ERK12 tableau in the aligned full-spread late-surplus single-escape \((r,q)=(4,4)\) chart with ordinary neutrality and a nonfixed reverse host \(\kappa\).

The [literal suffix theorem](../erk12-nineteen-late-surplus-four-four-neutral-nonfixed-host-suffix/README.md) showed that the first two positive fixed Q-scores occupy one of the original physical index pairs \((9,10),(9,11),(10,11)\). The [nine-ten theorem](../erk12-nineteen-late-surplus-four-four-neutral-nonfixed-host-nine-ten/README.md) excluded \((9,10)\). We exclude the other two here by using the genuine eleven-label adjoint moments together with the first-six forward inlet and the grade-six honest reads.

This is the complete **neutral nonfixed-host** case of the stated four/four chart. Fixed-host neutrality and nonneutral cases are separate. The unrestricted real ERK12 interval remains 19–20.

## 1. Two additional linear conditions from the adjoint pools

Retain all notation and support conclusions of the literal suffix and nine-ten theorems. Grades equal tree size minus one. Normalize the forward head cubic \(P\) to monic and scale the pure \(w\) with it, as before. Write \(\mathcal P(X)=P(1-X)\) up to its sign, chosen monic in the reflected variable. Let \(R\) be its three distinct proper fixed reflected roots, and let \(p=1-\kappa\) be a real root of the stationary cubic \(p\mathcal P'(p)+2\mathcal P(p)=0\). Denote the two positive Q-score clocks by \(a,b\) in their physical order (here b is a scalar clock, not the ordinary weight row).

There are eleven distinct numerical h-active labels, exactly the three P-roots and eight effective model raw labels. The sum \(S_x\) of h over its complete physical fibre at forward clock \(x\) is nonzero at each; its true moments through degree nine vanish. If \(H_8\) is the monic product of the eight model clocks, the usual Lagrange interpolation identity for the eleven-node hull \(P H_8\), together with the rank-ten Vandermonde, gives a nonzero constant \(\gamma\) such that
\[
                         S_x(P H_8)'(x)=\gamma.
\]
In particular, at a P-root \(x=1-\rho\), \(\rho\in R\), its only h-active physical peer is the honest score. Its pooled ordinary weight is exactly the positive fixed Lobatto cardinal weight \(\omega_x\), by neutrality. The measured ratio from the forced seventh and finite host theorems gives
\[
     \frac{\beta_i}{h_i}=-\frac{4q_0(\rho)}{\rho(\rho-p)},
     \qquad
     h_i=-\frac{\omega_x\rho^2(\rho-p)}{4q_0(\rho)} .
\]
Here \(\beta_i=b_i(1-c_i)\) uses the original ordinary weight \(b_i\); \(q_0\) is the calibrated nonconstant affine reverse polynomial, with its one root \(\delta\) distinct from all three P-root reflections. These equalities hold on each of the three measured P-scores.

The literal suffix fixes three of the eight model labels at \(\kappa,1-\delta,1-z_*\). Thus if \(M_5\) is the forward monic hull of the other five actual model labels (all at or before physical 11),
\[
                 H_8(X)=(X-\kappa)(X-1+\delta)(X-1+z_*)M_5(X).
\]
Write \(s_1=\sum_{\rho\in R}\rho\) and
\[
 D_z=6\mathcal P(p)-p^3,\qquad
 N_z=p[3\mathcal P(p)-p^2(s_1-2p)] ,
 \qquad z_*=N_z/D_z .
\]
The literal suffix earned \(D_z\ne0\) and all relevant label-distinctness. In the equality \(h_i P'(x) H_8(x)=\gamma\), the factor \(q_0(\rho)\), up to its nonzero common slope, cancels the \(\delta-\rho\) factor of the raw hull exactly. After multiplying by the common nonzero \(D_z\), the result is that
\[
 \mathcal B_\rho M_5(1-\rho)\quad\text{is independent of }\rho\in R,
 \qquad
 \mathcal B_\rho=\omega_{1-\rho}\,\rho^2(\rho-p)^2
              P'(1-\rho)(N_z-\rho D_z).                       \tag{1}
\]
Neither \(\delta\) nor the order of the first two reverse P-scores remains in these equations. For a chosen ordering \(\rho_0,\rho_1,\rho_2\) of R define the two linear functionals
\[
 \Psi_j(M)=\mathcal B_{\rho_0}M(1-\rho_0)
                 -\mathcal B_{\rho_j}M(1-\rho_j),\qquad j=1,2 .
\]
The true early model hull satisfies \(\Psi_1(M_5)=\Psi_2(M_5)=0\).

All weights and coefficients of these functionals are algebraic in the fixed nodes and stationary host. No unknown individual raw coefficient or h-amplitude has been assumed algebraic. In the residue checker the Lobatto weight \(\omega_x\) is exactly the integral over \([0,1]\) of the seven-node cardinal polynomial at x, with the nodes \(0,1\) and all five proper fixed nodes.

## 2. Common forward moment equations

Put \(s=c_3\), \(\tau=2s\). By the original first-six and distinct-repeat theorems,
\[
                  s\ne0,\quad \tau\ne\kappa,\quad P(s)=w_3\ne0.
\]
The true \(d\) is supported only at original physical 2, so its tap at either honest a/b-score is zero by \(Ad=w_{\rm original}\).

The nine-ten theorem's definition of \(I_j(v)=J[X^jP(X)](v)\), \(0\le j\le2\), and its grade-five equal-accessory input apply to any of the three physical pairs: all pre-a raw/host peers are annihilated, and any additional model raw between a,b is also annihilated, because its \(z=P(c)-w\) and \(u,d\) reads are zero. Thus the sole contributing predecessor of that input at b is a itself. The genuine tap k from a to b and the two subsequent constants are unchanged:
\[
\begin{gathered}
 k=\frac{I_2(a)I_1(b)-I_1(a)I_2(b)}
               {P(a)a[I_2(a)-a I_1(a)]},\\
 g_j=I_j(b)-kP(a)a^j,\qquad
 r=g_1/I_1(a),\qquad C_0=(g_0-rI_0(a))/P(0),\qquad
 g_2=r I_2(a).
\end{gathered}                                                   \tag{2}
\]
All fixed denominator guards from that proof are retained. Likewise the actual taps from origin and earlier host, \(B_0(a),B_\kappa(a)\), obey
\[
\begin{aligned}
 B_0(a)&=\bigl[\kappa\tau I_0(a)-(\kappa+\tau)I_1(a)+I_2(a)\bigr]/
                                [P(0)\kappa\tau],\\
 B_\kappa(a)&=[I_2(a)-\tau I_1(a)]/
                                [P(\kappa)\kappa(\kappa-\tau)],\\
 B_\kappa(b)&=rB_\kappa(a),\qquad B_0(b)=rB_0(a)+C_0 .
\end{aligned}                                                   \tag{3}
\]
An additional model raw before b has zero z-read, so it does not change the latter two donor equations. For any polynomial \(M\), denote the four linear expressions from the nine-ten proof by
\[
\begin{aligned}
 L_0(M)&=P(\kappa)(\kappa-\tau)J[XM](a)
            -[I_2(a)-\tau I_1(a)]M(\kappa),\\
 L_1(M)&=P(0)\tau[\kappa JM(a)-J[XM](a)]
      -[\kappa\tau I_0(a)-(\kappa+\tau)I_1(a)+I_2(a)]M(0),\\
 L_2(M)&=J[XM](b)-rJ[XM](a)-kaM(a),\\
 L_3(M)&=JM(b)-rJM(a)-kM(a)-C_0M(0).
\end{aligned}                                                   \tag{4}
\]
For a degree-four hull M of all models preceding a, both \(L_0(M)=L_1(M)=0\) follow from the genuine ordinary scalar moments of degree at most five as before. The \(\tau\)-accessory has zero M-read, and the dirty tap is zero. Which of the original stages 4 or 5 is the active model at the repeat does not affect these identities.

## 3. Pair (9,11): a genuinely additional model donor

There are precisely four distinct model labels before a, namely \(s,2s,x=c_6,y\), and one new model raw with clock v between a and b. Define
\[
 M(X)=(X-s)(X-2s)(X-x)(X-y),\qquad M_5(X)=(X-v)M(X).
\]
The genuine scalar moments for \(M, XM\) at b now include the one additional actual coefficient \(A_{b,v}\) (physical indices understood). Subtracting the a-equations as in (3),(4) gives
\[
                  L_2(M)=v A_{b,v}M(v),\qquad
                  L_3(M)= A_{b,v}M(v).
\]
Consequently
\[
   [L_3(M)X-L_2(M)]M(X)=L_3(M)M_5(X),                         \tag{5}
\]
and both \(\Psi_j\) annihilate the left-hand side. No division by \(L_3(M)\), the new model tap, or \(M(v)\) is needed.

We also use the original first-six identity, invariant under our scaling,
\[
               \frac{P(x)}{P(s)}=\frac{x^2(2s-x)}{s^3},
               \qquad x\notin\{0,s,2s\}.
\]
Hence x is a common root of the quadratic remaining factor of M and the polynomial
\[
 g_s(X)=(s^3+P(s))X^2-s(sP_1+P_0)X-s^2P_0,\quad
             P(X)=P_0+P_1X+P_2X^2+X^3.                       \tag{6}
\]
Indeed \(s^3P(X)-P(s)X^2(2s-X)=(X-s)g_s(X)\) as an exact polynomial identity. The constant of \(g_s\) is nonzero at actual s, so no zero quadratic ambiguity occurs; its leading coefficient is not required nonzero.

Let the two rows \(E_j(s)\), \(j=0,1\), consist of the three entries \(L_j[X^i(X-s)(X-2s)]\), \(0\le i\le2\). Their degrees in s are at most three. The original remaining quadratic factor of M is a monic kernel vector. Form the three signed \(2\times2\) cofactors \(v^{\rm raw}(s)\) of this two-row matrix, i.e. its cross product. Every component has an exact monic factor
\[
                                 s(s-\kappa/2).
\]
At \(s=0\) the \(L_1\)-row is zero on the basis because \(\tau=0\) and the basis has zero constant. At \(s=\kappa/2\) the \(L_0\)-row is zero because \(\tau=\kappa\) and the basis vanishes at the host. The two roots are distinct, as the host is nonfixed and nonzero. Write \(v=(v_0,v_1,v_2)\) for the polynomial cross product after division by this factor; every entry has degree at most four. Set
\[
          M_v(X)=(X-s)(X-2s)\{v_0(s)+v_1(s)X+v_2(s)X^2\}.
\]
At the actual s the divided factor is nonzero. If \(v(s)=0\), all three polynomial conditions below hold automatically. Otherwise the rank is two, so \(M_v\) is a nonzero scalar multiple of the actual hull M. Hence (5),(6) imply their necessary vanishing also in this case. They are
\[
\begin{aligned}
 \mathscr R(s)&=(v_2g_0-v_0g_2)^2
                 -(v_2g_1-v_1g_2)(v_1g_0-v_0g_1),\\
 \mathscr B_j(s)&=\Psi_j\bigl([L_3(M_v)X-L_2(M_v)]M_v\bigr),
                                           \quad j=1,2 ,
\end{aligned}                                                     \tag{7}
\]
where \(g_i\) are the coefficients in X of (6). The first is the two-quadratic Sylvester determinant, valid as a necessary equation even if \(g_2=0\).

Each of the three polynomials in (7) has an **exact monic factor \(P(s)^2\)** in characteristic zero. Fix any of the three simple P-roots \(s_0\). Section 5 verifies that \(\kappa\ne2s_0\) in all fixed-host-stationary candidates of this nonfixed chart, so the preceding cofactor division does not vanish there (also \(s_0\ne0\)). At this specialization the polynomial
\[
                        M_0(X)=P(X)(X-2s_0)
\]
matches the basis factor and solves all four L-equations by the algebra in §3 of the nine-ten proof. Thus \(v(s_0)\) is either zero or is proportional to \(P(X)/(X-s_0)\) as a quadratic coefficient vector. Meanwhile \(g_{s_0}=s_0^3 P(X)/(X-s_0)\), so each of the three bracket expressions in \(\mathscr R\) vanishes at \(s_0\), proving the squared factor. In \(\mathscr B_j\), both \(M_v(1-\rho)\) for every P-root reflection and \(L_2(M_v),L_3(M_v)\) vanish at \(s=s_0\). Each term in that expression is therefore divisible by \((s-s_0)^2\). This holds at all three distinct roots, proving the common squared factor for both \(\mathscr B_j\).

The a priori degrees of \(\mathscr R,\mathscr B_1,\mathscr B_2\) are \(14,12,12\): the v degree cap is four, the \(g_i\) degree caps are \(2,2,3\), and both \(L_3(M_v)X-L_2(M_v)\) and evaluation of \(M_v\) at fixed X have s-degree at most six. After the exact squared factor removal the caps are therefore
\[
                                  8,\quad6,\quad6 .
\]
At actual s the factor is nonzero by \(P(s)=w_3\ne0\), so the three saturated polynomials must vanish.

The complete exact residue exclusion in §5 proves that these saturated equations cannot have a common characteristic-zero root. It permits rank drops or degeneracies of the individual moment rows and does not divide by any uncontrolled tableau coefficient. Pair \((9,11)\) is impossible.

## 4. Pair (10,11): the universal spurious kernel is the only kernel

There are five model labels before a and none added between a,b. Let \(M_5\) be their hull, with known factors \((X-s)(X-2s)\), and let \(N\) be the remaining monic cubic. The true scalar input \(M_5(c)\) has grade five, with zero numerical read at all predecessor model raws and the two repeat raws. Using (3) at a and b gives the ordinary moments
\[
\begin{aligned}
 JM_5(a)&=B_0(a)M_5(0)+B_\kappa(a)M_5(\kappa),\\
 JM_5(b)&=B_0(b)M_5(0)+B_\kappa(b)M_5(\kappa)+kM_5(a).
\end{aligned}
\]
We do not advance \(XM_5\) under a grade-six honesty assumption: that would require grade seven. Clear the first equation using (3) and subtract r times it from the second. This gives \(\Lambda(M_5)=0,\ L_3(M_5)=0\), where
\[
\begin{aligned}
 \Lambda(M)={}&P(0)P(\kappa)\kappa\tau(\kappa-\tau)JM(a)\\
  &-P(\kappa)(\kappa-\tau)[\kappa\tau I_0(a)-(\kappa+\tau)I_1(a)
                                                     +I_2(a)]M(0)\\
  &-P(0)\tau[I_2(a)-\tau I_1(a)]M(\kappa).
\end{aligned}                                                    \tag{8}
\]
Together with (1) these are four linear equations \(\Lambda,L_3,\Psi_1,\Psi_2\) on M. Restrict them to \(M=(X-s)(X-2s)N(X)\), with the four monomial coefficients of N, making a \(4\times4\) polynomial matrix E(s).

There is a universal kernel vector: \(N=P\), for every s. To check this, let \(U(X)\) have degree at most two and \(U(\tau)=0\). Expand \(J[PU](a)\) as the corresponding linear combination of \(I_0(a),I_1(a),I_2(a)\). The three-tap scalar relation in the nine-ten proof at \(a\), with the formal solutions (3), gives
\[
             J[PU](a)=P(0)B_0(a)U(0)+P(\kappa)B_\kappa(a)U(\kappa),
\]
since the third term is a multiple of \(U(\tau)=0\). This is a polynomial identity after the common denominator is cleared, not a new physical-model assumption. Multiplying by the denominator gives \(\Lambda(PU)=0\). Similarly (2) gives \(L_3(PU)=0\) for every such U, indeed for all degree-at-most-two U. Both \(\Psi_j(PU)=0\) by evaluation at P-roots. Taking \(U=(X-s)(X-2s)\) proves the universal kernel.

On the other hand, the *actual* N cannot be proportional to P: all five model labels of the actual \(M_5\) have nonzero w-read \(P(c)\) and hence no P-root. Thus the actual matrix E(s) has at least two independent kernel vectors and rank at most two. In particular, all four signed minors formed by any three rows of E(s) and its first three columns must vanish. Choose these four minors, in row order \(012,013,023,123\).

Every such minor has the exact characteristic-zero monic factor \(P(s)\). Indeed specialize at a P-root \(s_0\). For every polynomial \(R_1(X)\) of degree at most one, take
\[
           N=(P(X)/(X-s_0))R_1(X),\qquad
           (X-s_0)(X-2s_0)N=P(X)(X-2s_0)R_1(X).
\]
This is of the form \(PU\) just considered, with \(U(\tau)=0\). All four matrix rows vanish on this entire two-dimensional subspace of cubic coefficient vectors, so the rank is at most two at \(s_0\). Since all P-roots are distinct, the asserted factor follows.

The row degree caps in s are 4 for \(\Lambda\) (its coefficients have degree at most two in \(\tau=2s\), and the basis prefactor adds two), and 2 for the other three rows. Thus the four minors have degree caps \(8,8,8,6\), and their saturated quotients by monic P have caps
\[
                                  5,\quad5,\quad5,\quad3 .
\]
At actual s they must all vanish, because \(P(s)\ne0\). The complete exact residue table below proves the first and fourth quotients cannot have a common characteristic-zero root. Hence \((10,11)\) is impossible.

## 5. Exact complete residue table and lift to characteristic zero

Use prime 283 and its five distinct proper reflected fixed roots \(69,106,142,178,215\), as in the nine-ten proof. For each of the ten three-element subsets R of those roots and either order of the remaining two positive Q-score labels (20 cases), use the full cubic quotient
\[
              \mathbb F_{283}[p]/(p\mathcal P'(p)+2\mathcal P(p)).
\]
The companion checker uses exact integer arithmetic and explicitly checks every inverted coefficient is a unit. All ordinary fixed denominator factors in (2) remain nonzero by the nine-ten receipt (and are rechecked); all seven distinct fixed cardinal denominators and ordinary integral denominators are units. The formula \(\mathcal B_\rho\) uses \(N_z-\rho D_z\) directly and introduces no new division by an unknown host or tableau entry.

The additional guard used in §3 is \(\kappa\ne 2s_0\) for each proper P-root \(s_0\). The 60 multiplication determinants for \(1-p-2s_0\) in the cubic quotient (three roots per ordered complementary case) are nonzero, product \(6\bmod283\).

For \((9,11)\) the exact receipt verifies the three cofactor divisions by \(s(s-\kappa/2)\), their degree caps four, and the three squared-P divisions of (7), with zero remainders in every case. The three saturated degrees are exactly \((8,6,6)\); the 40 leading multiplication determinants of the two degree-six barycentric quotients are nonzero, product \(12\bmod283\). Nineteen of the twenty resultant quotient leaders are also units, but this is not needed. For every case the saturated resultant and at least one of the two saturated barycentric quotients have monic gcd 1 by Euclidean division using only unit leading coefficients. The first barycentric quotient suffices in 19 cases; in the sole remaining case (R=\(\{69,142,215\}\), \(a=106,b=178\)) the second suffices. The one nonunit resultant leader is handled by beginning the Euclidean division with the unit-leading degree-six barycentric polynomial as divisor; no inversion of that nonunit is made.

For \((10,11)\) every minor division by monic P has zero remainder, all saturated degrees reach the caps \((5,5,5,3)\), and the 80 multiplication determinants of the leaders are nonzero, product \(252\bmod283\). The first and fourth saturated quotients have monic gcd 1 in every one of the 20 cases, with all Euclidean coefficient divisions checked units.

To lift, take any place above 283 in the splitting field of the five proper fixed nodes and extend it to the actual stationary host. Their defining polynomials have unit leading coefficients 132 and 5; all these clock values are integral at the place. The tested determinant units hold on every residue root of the cubic, including extensions and possible split components; irreducibility of the reduced cubic was never assumed. The guard \(\kappa-2s_0\) therefore cannot vanish in characteristic zero. The cofactor saturations and squared-P or P factors have already been proved algebraically over the characteristic-zero field, and monic divisions preserve integral coefficients at the place. Each necessary polynomial system contains a quotient of exact degree equal to its proven upper bound, with unit leading coefficient (a barycentric polynomial for (9,11) or the first/fourth minor for (10,11)). A vanishing actual s would thus be algebraic and integral at an extension of this place. Its reduction would be a common root of the corresponding two saturated residue polynomials. The exact checked Euclidean gcd 1 is a Bézout contradiction. This explains why no integrality of arbitrary real tableau coefficients was assumed and no spurious loss of degree at reduction is permitted.

Both remaining physical chronology pairs are excluded. Together with the previous proof of \((9,10)\), this completes the original neutral nonfixed-host four/four exclusion. No native Lean theorem or unrestricted stage lower-bound improvement is claimed.
