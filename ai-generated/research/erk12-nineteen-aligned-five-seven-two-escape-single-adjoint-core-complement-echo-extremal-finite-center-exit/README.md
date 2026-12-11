# The extremal complementary echo has finitely many clocks; no central host

**Theorem.** Retain the real width-nineteen aligned full-spread \((f_5,f_6)=(5,7)\) single-clock two-escape core with \(\alpha=0,\delta=1,\beta=0\), and the genuine forward clean echo. The rank-three and shifted exits leave rank four with pairs physical \((8,9),(11,12)\). In that chart, for each fixed reverse host \(\xi\), there are finitely many possible nonquadratic clock strings. The polynomial determining the forward half-scale has degree at most 852. The entire cubic-leading-coefficient-zero echo chart and the entire central host \(\xi=1/2\) are impossible. No exclusion of the four off-center hosts is asserted here. The unrestricted real ERK12 interval remains **19–20**. Exact written proof and arithmetic, not native Lean.

## 1. A quadratic for the other two clean middle clocks

Use the [actual complementary inlet](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-inlet-late-pair-exit/README.md), the [rank-three exit](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-echo-rank-three-complete-exit/README.md) and the [shifted-pair proof](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-echo-shifted-pair-exit/README.md). The five physical middle clocks are \((\lambda,\lambda,\mu,\nu,\nu)\), with raw cubic sites 8 and 11, and clean sites 9,10,12. The three clean middle labels are distinct and avoid \(0,p,r,\xi\), where \(p=2t=c_4=c_5,\ r=tz=c_6=c_7\); the two paired clocks also differ from the earlier raw \(t\). Write
\[
 s(X)=(1-X)^2(X-\xi)^2,\quad P(X)=D_5(X)/(X-\xi),\quad
 J_5^*(X)=XP(X),\quad P_3(X)=X(X-p)(X-r).
\]
All quotients at fixed roots in this proof mean their exact polynomial synthetic quotients. Both \(P(p)\) and \(P(r)\) are nonzero by the true nonzero clean5 and echo7 reads. The scalar model of the reverse grade-four suffix-zero seed is \(s\). Its actual read at physical12 is nonzero by the genuine nonzero reverse advance at raw11. Its read at clean10 is also nonzero: otherwise the two-atom obstruction of the shifted-pair proof applies unchanged, since it only needs that multiplying the seed by \(P_3\) leaves at most two atoms, one at \(\lambda\), and that the forward first pair gives its grade-six cubic.

Let \(m_j=\int_0^1sP_3X^j\) for \(0\le j\le4\) and \(n_j=m_{j+1}-\lambda m_j\) for \(0\le j\le3\). The latter are the actual moments on the two distinct sites \(\mu,\nu\), with both weights nonzero. Consequently
\[
 \begin{aligned}
 a_2&=n_0n_2-n_1^2\ne0,&
 a_1&=n_1n_2-n_0n_3,& a_0&=n_1n_3-n_2^2,\\
 Q(X)&=a_2X^2+a_1X+a_0=a_2(X-\mu)(X-\nu),&
 C_3(X)&=(X-\lambda)Q(X).
 \end{aligned}                                                     \tag{1}
\]
These equations use no positivity of the actual weights. In particular both remaining clean clocks are roots of one true quadratic in the initial parameters \(t,z,y=\lambda/t\).

## 2. A normalized genuine clean axis from four fixed Lobatto nodes

The [echo middle row space](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-echo-raw-middle-rigidity/README.md) contains each clean coordinate row. Let \(\psi_b\) be the scalar model of the actual suffix-zero grade-five row supported on the sole middle clean coordinate \(b\), normalized so that \(\int_0^1 \psi_b P_3=1\). The global row is otherwise supported only on literal1,5,7, because its fifth coefficient is zero; those three clocks are killed by \(P_3\). Thus the normalization is possible and
\[
                 \int_0^1\psi_b P_3 u=u(b)\qquad(\deg u\le3).
\]
This row has \(\psi_b(1)=\psi_b(\xi)=0\): at the true reverse host pair the two distinct effective feature ratios force the latter when the fifth coefficient is zero, as in the echo middle proof. The seven-node fixed Lobatto rule is exact through degree eleven, and after its origin, unit and host terms vanish the four remaining nodes are the distinct roots of \(P\). As \(P_3\) is nonzero at all of them, for a polynomial \(u\) of degree at most six,
\[
   \int_0^1\psi_b u
      = (u/P_3\bmod P)(b).                                        \tag{2}
\]
Here the modular quotient is the unique degree-three polynomial agreeing with \(u/P_3\) at the four fixed roots. This applies even if \(b\) itself is one of those nodes.

For exact polynomial gates put
\[
 B_*(X)=-Q_0(X)Q_p(X)Q_r(X)\bmod P,\qquad
 Q_a(X)=\frac{P(X)-P(a)}{X-a},\qquad
 {\cal R}_\phi=B_*J[\phi]\bmod P .
\]
Then \(B_*P_3=P(0)P(p)P(r)\bmod P\), a nonzero constant. Denote \(I_P={\cal R}_{P_3}(\lambda)\), \(I_f={\cal R}_{(X-t)P_3}(\lambda)\), \(I_G={\cal R}_{J_5^*}(\lambda)\), and \(K=I_f-(\lambda-t)I_P\).

## 3. The last paired input and its two necessary scalar gates

The genuine prefix-zero grade-five model space is the direct sum of \(P_3 P_2\) and \(\mathbb R J_5^*\). For the representative with scalar model \(P_3 H\), \(H\in P_2\), its \(w\)-coefficient is zero at clean5, and its \(v\)-multiplier is \(-[tH(t)/v_3](X-p)(X-r)\), by the three earlier raw reads at \(t,p,r\). Thus its actual raw \(\lambda\) read is
\[
              (\lambda-p)(\lambda-r)
                   [\lambda H(\lambda)-t v_\lambda H(t)/v_3].
\]
For the representative with model \(J_5^*\), its clean middle projection is zero. Multiplying by \(C-\xi I\) and using the exact marker shows that its raw reads equal \(k\,v_i(c_i-t)(c_i-p)(c_i-r)/(c_i-\xi)\) on the two middle raw sites. Indeed the polynomial numerator after removing \(v\) has degree at most three and vanishes at all three inlet raw labels; this uses the marker also when the early raw \(t\) equals \(\xi\). The constant \(k\ne0\) by injectivity of the middle restriction. Both middle raw clocks differ from \(\xi\).

The actual \(\psi_\lambda\)-row after one right advance uses only raw8 on the middle, with nonzero tap \(A_{9,8}\). Formula (2) therefore gives the exact nonzero ratios \(I_G/I_f=k v_\lambda/[\lambda(\lambda-\xi)]\) and \(I_P/I_f=(\lambda-t v_\lambda/v_3)/[\lambda(\lambda-t)]\). In particular \(I_G,K\ne0\). The model
\[
               \Phi= I_G P_3(X)(X-\lambda)(X-\mu)
                         -(t-\mu)K J_5^*(X)
\]
has its actual raw8 read zero by these two formulas, and has zero clean9 and clean10 reads. Its actual middle support is therefore the final pair, and its actual left advance has support only at physical12. Pairing this advance with the clean10 row, and using (2), yields
\[
     I_G\,{\cal R}_{P_3(X)(X-\lambda)(X-\mu)}(\mu)
                     -(t-\mu)K\,{\cal R}_{J_5^*}(\mu)=0.           \tag{3}
\]

The clock pairing of the same actual input satisfies \(\int\psi (X-\nu)\Phi=0\) for every true reverse grade-five suffix-zero model \(\psi\). To get a model that does not vanish at the host, set \(q=1-\xi\), \(P_6=P_3 C_3\), and
\[
 A_0=\int_0^1(1-X)P_6,\quad
 A_1=\int_0^1(1-X)(X-\xi)P_6,\quad
 A_2=\int_0^1(1-X)(X-\xi)(X-1)P_6 .
\]
The functional \(\int \psi P_6\) vanishes on all true rows with zero fifth coefficient. These are the three-dimensional reverse fresh model subspace with the additional zero at \(X=\xi\). On the four-dimensional anchored host-zero space the functional is nonzero: by quadrature \(P_6\) is nonzero at some one of the four remaining fixed nodes, since \(P_3\) has no root there and \(C_3\) has degree three. Its identity with a nonzero multiple of the derivative condition, applied to the last two polynomials above, gives \(A_2\ne0\), and the true derivative parameter \(\rho=-q A_1/A_2-1\). The model \((1-X)[q^2 A_2-(q A_1+2A_2)(X-\xi)(X-1)]\) then belongs to the true reverse hyperplane and has host value \(q^3 A_2\).

At the seven fixed Lobatto nodes, \(J_5^*\) can contribute in this last pairing only at the host. Its weighted value there is \(1/[42\xi q^2 D_5'(\xi)]\), also verified directly by integrating \(J_5^*\) and subtracting its unit-endpoint term \(J_5^*(1)/42\). Applying the clock pairing with the preceding witness and \(a_2(\xi-\nu)=a_2(\xi+\mu)+a_1\) gives the second gate
\[
 42\xi q^2 D_5'(\xi) I_G (q^2A_0-q A_1-2A_2)
     -(t-\mu)K[a_2(\xi+\mu)+a_1]q^3=0 .                            \tag{4}
\]
Modulo \(Q(\mu)=0\), the product \((t-\mu)[a_2(\xi+\mu)+a_1]\) equals \(t(a_2\xi+a_1)+a_0+a_2(t-\xi)\mu\). Thus (4) is \(V+a_2 U\mu=0\) for known polynomials \(U,V\); its resultant with \(Q\), divided by the earned \(a_2\ne0\), is
\[
                         W=V^2-a_1VU+a_0a_2 U^2=0.              \tag{5}
\]
No leading coefficient of (4) or value of \(t-\xi\) has been assumed nonzero.

## 4. Finite clocks and the global cubic-leader exit for this chart

The actual echo \(E(t,z)=0\) and clean paired grade-six gate \(G_0(t,z,y)=0\) are those of the shifted-pair proof, §2. The formal degrees of \(E,G_0,W\) in \(t,z,y\) are \((4,3,0),(4,5,3),(36,12,12)\), checked by exact polynomial arithmetic here. Hence the original resultant \(R(t,z)=\operatorname{Res}_y(G_0,W)\) has degrees at most \((156,96)\) and \(T=\operatorname{Res}_z(E,R)\) degree at most 852. At each of the five simple split host residues modulo 491 all the eliminated degrees are attained, and \(T\) is nonzero with residue degree 708. Its characteristic-zero polynomial is therefore nonzero at every possible host.

Each possible \(t\) has at most three \(z\)-values, since the constant \(z\)-coefficient of \(E\) is \(-8P(0)\ne0\). Given \(t,z\), \(G_0\) cannot vanish identically in \(y\): at the actual echo its undeflated polynomial is \(2P(p)y^2 A_*(y,z)q(z)-16z B_*(y,z)P(ty)\). Evaluating at \(y=0\) and differentiating there would force both \(B_*(0,z)=0\) and \(B_*'(0,z)=0\), inconsistent for \(z\notin\{0,1,2\}\). Thus there are at most three \(y\)-values. Equation (1) recovers the last two clean middle clocks up to interchange.

The two reverse harmonic clocks are finite as well. In the reflected variable put \(u=q/2\), let \(e,k\) be the sum and product of the two further harmonic labels, and use \(\widetilde P(Y)=D_5(Y)/(Y-q)\). Their genuine derivative identity gives \(e=q+(1-\rho)k/q\). The harmonic quartic quotient in the [late-pair proof](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-inlet-late-pair-exit/README.md), §4, evaluated after differentiation at zero, gives
\[
 \frac{e}{k}=
   -\frac{\widetilde P'(0)}{\widetilde P(0)}
   -\frac1u
   -\frac{\widetilde P(q)/\rho+\widetilde P(0)}{q\widetilde P(0)} .
\]
This determines \(k\ne0\) uniquely from \(e/k=q/k+(1-\rho)/q\), hence the two labels up to interchange. The fixed unit, host and half, and every other clean or raw cubic clock were already specified. This is a finite recovery of every nonquadratic clock, not necessarily of the dirty quadratic clock or the tableau entries.

Write \(L_E(t)\) for the cubic leader of \(E\). Suppose it vanishes. Its unit quartic leader modulo 491 forces an actual \(t\) algebraic and integral at a place over a simple host residue. Put \(E_{\mathrm{drop}}=E-L_E z^3\). The replay checks \(\gcd(L_E,\operatorname{lc}_z E_{\mathrm{drop}})=1\) in that residue field, so \(z\) is algebraic and integral. The reduced \(\gcd(L_E,\operatorname{Res}_z(E_{\mathrm{drop}},\operatorname{lc}_y G_0))=1\) in turn makes \(y\) algebraic and integral. Finally \(\gcd(L_E,\operatorname{Res}_z(E_{\mathrm{drop}},R))=1\) in each of the five reductions. These three checks contradict a genuine leading-coefficient-zero solution. This test never reduces an unknown coefficient without an earned integral lift.

## 5. Exact central-host exclusion

For \(\xi=1/2\), compute the true integer projections \(T\) and its companion obtained by replacing \(W\) with the exact resultant in \(\mu\) of (1) and (3). The two \(t\)-degrees are 708 and 1088. Their characteristic-zero gcd has degree 384 and its entire factor product, up to a nonzero constant, is
\[
            P(2t)^{48}\operatorname{Res}_z(E,3z^2-15z+20)^6
                           L_E(t)^{36}.
\]
The replay performs those exact divisions and the remaining gcd is constant. No factor is removed without an actual guard: \(P(2t)\ne0\) at clean5; the middle resultant cannot vanish at real \(t\ne0\), since the two roots of \(3z^2-15z+20\) are nonreal and \(E=0\) there would require \(J_5^*(tz)=0\), whose roots are all real; and \(L_E=0\) was just excluded. This proves the full central-host impossibility.

## Replay

Python with python-flint computes the exact finite gate, the host identity, all five good-place cubic-leader exclusions, and the integer central-host projection gcd. Cold exact runtime 42.915 s, exit zero.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
