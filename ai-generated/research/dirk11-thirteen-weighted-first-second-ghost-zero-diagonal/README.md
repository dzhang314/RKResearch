# The second literal intervening ghost has zero diagonal

**Result and scope.** In the normalized characteristic-zero weighted-first DIRK11/13 chart, suppose the first two rows after the fourth proper reverse weight \(b=1\) are the consecutive actual \(h\)-only ghosts \(r,s\), and the fifth proper weight \(a\) is still later. Then the second intervening literal diagonal is zero, \(N_{s,s}=0\). This covers the actual **K2 and K3** chronologies; it does not require the grade-seven K3 affine read or a third intervening ghost. Under the previously proved live \(C(1)\), the second number has a cheap true linear recovery from \(r\). No contradiction for either complete generic branch and no numerical stage-bound change is asserted.

## 1. The same paid row ingress in K2 and K3

Use the [topology-independent weighted-first ingress and degree-six fits](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-fourth/README.md) and keep the common monic \(P,G,V\) scale. In the normalized reverse gauge write \(B(X)=\ell X-\mu,\ \lambda=1/4-\ell,\ R=XS,\ T_4=(X-1)S\), \(P_\gamma=P+\kappa S,\ \kappa=\lambda/B(1)\). Let \(C\) be the true quadratic \(N^2V\) fit, \(K_0\) the paid weighted \(R\) error coefficient, \(A_3=H_c/P_\gamma,\ O=-I(XR)/P_\gamma,\ K_0=-IR/P_\gamma\) in the ordinary quotient, and let \(\Lambda,\varepsilon,\nu,\Gamma=O-\varepsilon A_3-K_0\) have the usual genuine degree-six calibrations. The two weights at \(r,s\) are zero, their \(G\) entries are live, and \(V=G\) there.

At both rows, the only nonzero weighted \(R,XR\) source in the physical donor set is fourth \(b=1\): the old numbers are roots of \(R\), reverse terminal is \(0\), and both \(a\) and forward origin are later. Thus \(NW(R)=NW(XR)\) in each of the two rows. The two paid primitive errors give \(\Gamma(r)=\Gamma(s)=0\). To check the same second mark in both chronologies, at \(i=r,s\) apply the degree-two donor polynomial \((Y-X_i)(Y-r)\) to \(V\). It kills the self tap and the first ghost tap. Old \(V=0\), the fifth row is inactive, and the fourth \(V\)-tap ratio is \(\kappa K_0(X_i)\). Expanding the literal equality uses \(NV/G=B\), \(N(XV)/G=XB-C\) from \(KV=0\), and \(N(X^2V)/G=\Lambda\) on these rows. It gives
$$
\mathcal H(X_i)=0,\qquad
\mathcal H=X^2B-(X+r)C+(X-1)(r-1)\kappa K_0-\Lambda .
$$
This is exactly the [two-row paid mark](../dirk11-thirteen-invisible-pointwise-zero-z1-live-G-finite-clock/README.md#2-the-three-actual-branch-towers-over-qz). It uses neither a row after \(s\) nor any of the Radau data. The actual distinctness and first-row guards \(r\ne1,\ B(r)\ne0,\ A_3(r)\ne0\) are the existing [literal first-row checks](../dirk11-thirteen-invisible-weighted-first-lost-leader/README.md#4-additional-scale-invariant-live-first-ghost-taps) and weighted-first two-row ingress. In particular \(A_3(r)\ne0\) comes from the true local commutator value \((1-r)d_r^2G_r\) as a multiple of \(L-A_3G\), not from its being a unit in a favorable formal fibre. This check also uses no row after \(r\).

Let \(t=(r-1)/B(r),\ \rho=B(r)/B(1)\), both actual well-defined. Define the small quadratic
$$
L_2=(X-1)B-(1+t)C .
$$
The actual first-ghost cubic \(F(r)=0\) gives \(L_2(r)=0\) legitimately by the live \(B(r)\). Thus \(D_L=L_2/(X-r)\) is a literal polynomial of degree at most one.

At the actual second row put \(p_s=N_{s,b}V_b/G_s=\kappa K_0(s)\), \(q_s=N_{s,r}G_r/G_s\), and \(d_s=N_{s,s}\). The two paid observations give \(B(s)=p_s+q_s+d_s\), \(C(s)=(s-1)p_s+(s-r)q_s\). Hence
$$
(s-r)d_s=(s-r)B(s)-C(s)+(r-1)\kappa K_0(s).
$$
Using the actual identity \(\lambda K_0=B^2-(1+\ell)C\), the affine form of \(B\), and \(r-1=tB(r)\), the right side is \(\rho L_2(s)\). Therefore \(d_s=\rho D_L(s)\), with only the true distinct difference \(s-r\) cancelled.

## 2. An exact ordinary squared-diagonal identity

Let \(\delta=IR-I(XR)\), \(Q=10(2p+3)\), and
$$
\mathfrak F=(X-1)I^2P-(2+t)I^3P .
$$
In the four-sample ordinary quotient there is the explicit identity
$$
P_\gamma (X-r)D_L^2 = U_\delta\,\delta+U_F\,\mathfrak F \pmod{T_4},
$$
where
$$
U_\delta=\frac{\lambda(t-4)(p(t-3)-6)}{Q},\qquad
U_F=1-\ell t+[X^2]L_2 .
$$
No determinant rank or leading coefficient of a generic cubic is needed for this identity. **check.py** checks all four coefficients of the exact quotient after symbolic substitution below. A separate replay with cleared polynomial vectors, **check-minors.py**, records the four zero three-column minors as a cross-check.

The first-driver Möbius relation is the primitive affine polynomial \(g=c+A_\ell\ell+A_\mu\mu=0\) in \(\ell,\mu\), where
$$
c=6(p+1)+(5p+6)t-pt^2,\quad
A_\ell=2t[p(t-9)-15],\quad
A_\mu=t(t-4)[p(t-3)-6].
$$
Use \(r=(1-\mu t)/(1-\ell t)\) and \(P=X(X^2+pX+p^2/(p+6))\); \(R=(IP-BP)/\lambda\) is the exact old hull word. All ordinary source calculations in the four-coefficient equality use only the denominator factors \(p+6,\ 2p+3,\ \lambda,\ B(1),\ 1-\ell t\) and rational constants. The last is exactly \(B(1)/B(r)\) at true data and all are live. The fixed synthetic division producing \(D_L\) has no variable inverse.

The symbolic replay solves \(\mu=-(c+A_\ell\ell)/A_\mu\) only in the generic rational function field. This does **not** impose \(A_\mu\ne0\) on a tableau. Indeed \(\gcd(A_\ell,A_\mu)=t\) up to rational scalar, and \(c(p,0)=6(p+1)\), so \(g\) is primitive over the UFD \(\mathbb Q[p,t]\) and irreducible, being nonconstant affine over \(\mathbb Q(p,t)\). Its ideal is prime in \(\mathbb Q[p,t,\ell,\mu]\). An exact numerator zero after the generic \(\mu\) elimination belongs to \((g)\) after localizing \(A_\mu\); contraction gives membership in \((g)\) already, since \(A_\mu\notin(g)\). This handles both actual possibilities for loss of \(A_\mu\) with no chart removed. Ordinary identities are checked over exact rational functions, not inferred from residues.

## 3. Read the square at the literal second row

The [cleared second-marker product](../dirk11-thirteen-invisible-weighted-first-k3-marked/README.md#1-the-genuine-second-mark-in-the-common-monic-scale) is a purely arithmetic identity with no third-ghost hypothesis. With the paid fits of Section 1 it reads
$$
\mathcal H P_\gamma=\rho\mathfrak F-(1-r)\kappa\delta+\nu H_c
\pmod{T_4}.
$$
Also \(\delta/P_\gamma=\Gamma+\varepsilon A_3\), \(H_c/P_\gamma=A_3\) in the quotient. Dividing the exact squared-diagonal identity by the actual unit \(P_\gamma\) therefore expresses the degree-at-most-three representative \((X-r)D_L^2\) as a constant linear combination of \(\Gamma,\mathcal H,A_3\). Both sides are polynomials of degree at most three, so the congruence is literal equality. At \(r\), both \(\Gamma,\mathcal H\) vanish and \(A_3(r)\ne0\), forcing the auxiliary coefficient to be zero. At \(s\) the two genuine marks vanish again. Thus \((s-r)D_L(s)^2=0\); distinctness and the field structure give \(D_L(s)=0\), hence \(d_s=0\). In particular no independence of \(\Gamma,\mathcal H\) is assumed here.

For the linear clock recovery, if \(C(1)\ne0\) then \(L_2\) cannot be zero identically: evaluation at 1 would give \(t=-1\) and then \((X-1)B=0\), contrary to \(B(1)\ne0\). It already has two distinct actual roots \(r,s\), so its quadratic leader is live. Writing \(L_2=L_{2,0}+L_{2,1}X+L_{2,2}X^2\),
$$
s=-L_{2,1}/L_{2,2}-r .
$$
The live \(C(1)\) hypothesis is for this cheap recovery only, not for inferring that the diagonal is zero from the stated row fits. In the admitted normalized weighted-first chart it is the earlier checked \(C(1)\ne0\) case.

## Replay

With SymPy and python-flint:

    python3 check.py
    python3 check-minors.py

**DIRK11WeightedFirstK3SecondDiagonal.lean** checks the cleared literal diagonal factor, both-row square read (only a squared conclusion over possibly nonreduced rings), and known-root deflation. The exact ordinary coefficient identity is the separate characteristic-zero symbolic replay and proof. No subcase dependent on a favorable field reduction is used.
