# Real DIRK14 width 19: a lone off-pole head cannot occur between the fifth and sixth

Use exactly the real literal-terminal-one C(2), full-\(E_{11}\) escaping invisible \(M_5\) affine-pole chart of the [physical pole proof](../dirk14-m5-one-reverse-two-forward-invisible-pole/README.md): \(k=1,z=2,\ f_5=4,\ F_4\ne U_f,\ d\in U_r\), nonzero pooled \(q\). In the [last placement](../dirk14-m5-invisible-very-late-first-five/README.md) both exceptional classes follow the sixth weighted nonzero clean class in reverse-last order, and no off-pole head precedes the fifth. Here we exclude **exactly one intervening off-pole head**, including a distinct head class with the same numerical clock as the sixth clean class. Together with the [two-/three-head exclusion](../dirk14-m5-invisible-between-two-three/README.md), only zero or four heads between those rows remain. This is not a new unrestricted stage bound.

We continue to use the actual signed class quotient \(N'=\pi N E\) in reverse-last chronology, with \(\beta=\pi b,\ W=\pi q,\ y=1-x=1-c\). No physical rows are removed. The first six projected nonzero weighted classes are the six fixed proper roots of \(D=L_7'/56\), and the clean original origin is last. Let \(X\) be the first five of those roots and \(z\) the sixth, and define \(F_n\) as the monic hull of the first \(n\) proper roots, \(p_n=yF_n,\ I_n=Jp_n,\ Jf(y)=\int_0^y f\), for \(n=5,6\).

## 1. The five-node eigen row and a new constant test

Let \(\xi\) be the sole intervening head clock, \(M(y)=y-\xi\), and \(\rho_r=\beta_r/W(r)\) at the proper clean classes. The true projected grade-seven error of \(p_5\) is \(-W R_4\), \(\deg R_4\le4\). On the first five weighted classes it has \(R_4(r)=\rho_r I_5(r)\), and at the actual intervening head it has \(R_4(\xi)=0\), because the ordinary input is literally zero through that head. Each \(I_5(r)\ne0\) on \(X\) by the fixed replay, and the true clean ratios are nonzero. Thus \(\xi\notin X\), \(R_4=M Q_3\) with degree at most three in \(Q_3\), and
\[
                  \ell_r=\rho_r/M(r)=Q_3(r)/I_5(r)\ne0
                                      \quad(r\in X).
\]

For \(n=5,6\), denote by \(Y_n\) the diagonal of the first \(n\) proper clocks, and by \(B_n\) the ordinary anchored scalar integration matrix on those clocks: if \(v\) is a vector of values, interpolate \(v\) by \(p\in\mathcal P_n\) with \(p(0)=0\), then \(B_n v=\operatorname{ev} Jp\) on the proper clocks. This is a fixed polynomial interpolation matrix, not \(N'\). Write \(\mathsf T_n\) for the row taking the highest coefficient \([y^n]p\) of that anchored interpolant, whose \(r\)-entry is \(1/(rF'_n(r))\). These fixed matrices satisfy
\[
           [Y_n,B_n]=B_n^2+\frac{n+2}{n+1}I_n\mathsf T_n,            \tag{1}
\]
where \(I_n\) here denotes its evaluation column. Indeed, interpolating \(yp\) subtracts \([y^n]p\,p_n\), and interpolating \(Jp\) subtracts \([y^n]p\,p_n/(n+1)\). Comparing the two matrix operations using \(yJ-Jy=J^2\) gives (1).

Use actual mixed inputs \(f=y^k M\) for \(k=0,1,2\), and an anchored \(p\in\mathcal P_5\) with values \(r^k/\ell_r\) on \(X\). The two physical class inputs \(Wf,\beta p\) agree through the intervening head, including at it where \(M(\xi)=0\). They agree at the true terminal by the anchor \(p(0)=0\), and at the mask by its two zero pools. No exceptional class has occurred. As in the [mixed read proof](../dirk14-m5-invisible-between-two-three/README.md), their actual difference \(N'(Wf)-(N'(\beta p)-\beta Jp)\) is \(W\) times a polynomial of degree at most three for \(k=0,1\) and at most four for \(k=2\). It vanishes at the actual head and equals \(\beta Jp\) at the first five clean rows. Division by the head factor \(M\) shows that the five clean values \(\ell_r Jp(r)\) fit degree at most three. Thus their highest divided difference is zero for all three \(k\).

Put \(c_r=1/F_5'(r)\) on \(X\) and use the row \(a_r=c_r\ell_r\) (all five entries nonzero). The preceding three identities mean that the row with entries \((aB_5)_r/\ell_r\) annihilates the degrees \(0,1,2\) at these five knots. Its annihilator is exactly the two-dimensional space of \(c_r\) times affine polynomials, by the usual barycentric identity and Vandermonde rank. Therefore for real scalars \(A,S\),
\[
       a B_5=a(A+S Y_5),\qquad a I_5=0.                            \tag{2}
\]
The second identity uses \(\sum_{r\in X} c_r Q_3(r)=0\), because \(Q_3\) has degree at most three.

By (1) and (2),
\[
                  (1-S)aY_5B_5=a(A+S Y_5)(Y_5+A).
\]
If \(S=1\), every nonzero \(a_r\) would force \((A+r)^2=0\), impossible at distinct proper knots. Thus \(S\ne1\).

An independent actual mixed read is available **only through the fifth**, before the head. Take \(f=1\) and an anchored degree-at-most-five \(p\) with \(p(r)=1/\rho_r\) at \(r\in X\). The physical class inputs \(W,\beta p\) match through fifth since there are no heads or exceptional classes there, and the terminal and mask are again matched. Both terms in the same mixed difference lie in \(W\mathcal P_3\): \(N'(W)\) by \(M_5\to M_6\), and the scalar primitive error by actual reflected grade six. Therefore \(\sum_{r\in X} c_r \rho_r Jp(r)=0\). Let \(u(y)=A+S y\), \(d=A+S\xi\). The left side, using the preceding identity, equals
\[
 \sum_{r\in X}
       \frac{c_r\,u(r)\left(M(r)+d\right)}{(1-S)M(r)}
 =-\frac{d^2}{(1-S)F_5(\xi)} .
\]
Here \(u(r)=S M(r)+d\); the polynomial terms of degree at most one disappear in the barycentric sum, and \(\sum_{r\in X} c_r/(r-\xi)=-1/F_5(\xi)\) is the elementary partial-fraction identity for the hull. Since the denominators are nonzero, \(A=-S\xi\). Moreover \(S\ne0\): otherwise \(a B_5=0\), but \(B_5\) is invertible since \(Jp\), for anchored \(p\in\mathcal P_5\), cannot vanish on five distinct nonzero knots and at zero with multiplicity at least two unless \(p=0\).

## 2. Coincident numerical clock \(\xi=z\)

If the head shares the sixth proper clean clock, (2) now gives a nonzero common left annihilator \(a\) of \(B_5-S(Y_5-z)\) and \(I_5\). Its full \(5\times5\) determinant and the determinant with its first column replaced by \(I_5\) must both vanish at \(S\). The formal degrees are at most five and four, respectively. The fixed replay checks their exact degrees and a nonzero Sylvester resultant for each of the six five-node sets, at both split primes. Their coefficients are all fixed algebraic Lobatto data, not fits. Thus there is no such real \(S\). This case does not divide by the moving \(z-\xi\).

## 3. Distinct clock: the exact six-node rank-one term

Assume now \(\xi\ne z\). Extend \(\ell_r=\rho_r/M(r)\) to \(r=z\), so all six are nonzero. Let \(b^\flat_r=\ell_r/F'_6(r)\) be the six-entry row, using the name \(b^\flat\) only for this barycentric calculation, not for actual ordinary output weights. Embed \(a\) into six entries with zero at \(z\). Because \(F_6=(y-z)F_5\),
\[
                   a=b^\flat(Y_6-z).
\]
Also \(a B_6=a S M(Y_6)\) holds exactly: truncate any anchored input polynomial of degree six by subtracting its leading coefficient times \(p_5\). This does not change its values on \(X\), and its primitive changes there only by a multiple of \(I_5\), killed by \(a\).

Repeat the actual mixed tests \(f=y^k M\), \(k=0,1,2\), through the **sixth** weighted clean row with anchored \(p\in\mathcal P_6\) taking \(r^k/\ell_r\) on all six. They match through the intervening head and sixth clean exactly. The true scalar primitive error now lies in \(W\mathcal P_4\). The other term lies in that same cap because \(\deg f\le3\), and the actual \(Z/W\) is divisible by \(M\) from the intervening head. So \(\ell_r Jp(r)\) fits degree at most three on the six clean clocks. Both its highest divided difference and that of \(y\) times it vanish. This says that for \(m=0,1\) the rows \((b^\flat Y_6^m B_6)_r/\ell_r\) annihilate degrees \(0,1,2\) on the six proper roots. By the six-node Vandermonde rank, there are quadratics \(U,V\) (caps, not exact degrees) such that, dropping subscript six,
\[
                      b^\flat B=b^\flat U(Y),\qquad
                    b^\flat YB=b^\flat V(Y),\qquad
                  V(y)=zU(y)+S(y-\xi)(y-z).                       \tag{3}
\]
The third equation follows by subtracting \(z\) times the first from the second and comparing \(aB=aSM(Y)\); the two polynomial sides have degree at most two and agree at six points.

Set \(D_0=b^\flat I_6\). Crucially, \(D_0\ne0\) by the exact clean residue and the paid Jacobi identity, not by a guessed rank. Let \(Q_*(x)=(x-\tau)P(x)\) be the actual degree-at-most-five forward clean contrast model, and \(g_r=\beta_r G'(1-r)\). The actual clean residue gives \(\rho_r=\mu g_r Q_*(1-r)\) for a common nonzero \(\mu\). The scalar [Jacobi evaluation](../dirk14-m5-invisible-later-pole-first-diagonal/README.md), §2, gives \(g_r I_6(r)=C_0=1/(56^2\cdot429)\) at all six. Consequently
\[
 D_0=\mu C_0\sum_{D(r)=0}\frac{Q_*(1-r)}{(r-\xi)F'_6(r)}
    =-\mu C_0\,\frac{Q_*(1-\xi)}{F_6(\xi)}\ne0.                    \tag{4}
\]
For the equality, divide \(Q_*(1-y)\) by \(y-\xi\); the quotient's degree is at most four, so its six-node barycentric sum is zero. The remainder is nonzero because \(1-\xi\) is an actual off-pole head, with \(P(1-\xi)\ne0\) there and \(1-\xi\ne\tau\). Distinctness from all six proper clean clocks gives \(F_6(\xi)\ne0\).

Write \(U=u_0+u_1y+u_2y^2\) and \(D_1=a I_6\). Apply (1) on six nodes first to \(a\). With \(A=-S\xi\) it gives
\[
 (1-S)aYB=a\,S M(Y)(Y-S\xi)+(8/7)D_1\mathsf T_6 .
\]
Since \(b^\flat Y^2B=aYB+z b^\flat YB\), the same commutator applied to \(b^\flat\), using (3), yields
\[
 \begin{split}
 b^\flat K(Y)&=(8/7)\left(D_0+\frac{u_2D_1}{1-S}\right)\mathsf T_6,\\
 K(y)&=V-yU-u_0 U-u_1 V-u_2 z V
          -\frac{u_2 S}{1-S}(y-z)(y-\xi)(y-S\xi).
 \end{split}                                                       \tag{5}
\]
All terms except \(-yU\) and the last term have degree at most two. Thus \(\deg K\le3\) and \([y^3]K=-u_2/(1-S)\). If the scalar in parentheses on the right of (5) were zero, all six nonzero entries \(b^\flat_r\) would force \(K=0\), hence \(u_2=0\). This would force \(D_0=0\), contrary to (4). Therefore the scalar right multiplier is nonzero. Dividing by it shows that the six values
\[
                  \frac{\mathsf T_6(r)}{b^\flat_r}
                         =\frac{1}{r\ell_r}
\]
fit a polynomial of degree at most three.

## 4. Genuine degree refund and exclusion of its monomials

By the last conclusion, the anchored interpolation \(p(r)=1/\ell_r\) on the six proper clean clocks actually has degree at most four: it is \(y\) times the degree-three fit. Return to the true mixed read through sixth with \(f=M\) and this \(p\). Its two terms now lie in \(W\mathcal P_3\), since \(N'(WM)\) has that cap and the scalar primitive error of degree at most four is in \(W\mathcal P_2\). Its zero at the true head still forces the factor \(M\). Therefore the six values \(\ell_r Jp(r)=Jp(r)/p(r)\) fit a quadratic \(T\). The polynomial \(Jp-pT\) has degree at most six and vanishes at the six distinct proper knots and at zero, so it vanishes identically.

Since \(p\ne0,\ p(0)=0\), the exact identity \(Jp=pT\) forces \(T\) to have degree one and zero constant term (compare highest degree and order of vanishing at zero). Then equating monomial coefficients forces \(p=\kappa y^j\) for \(\kappa\ne0,\ 1\le j\le4\). But the earlier identity \(aI_5=0\) would require
\[
            \sum_{r\in X}\frac{I_5(r)}{r^j F_5'(r)}=0 .
\]
The replay tests all four sums on each five-node set and gives nonzero products. This contradicts the last possible form for \(p\). The exact proof used the clean-only signed residue to make (4) nonzero; a numerical characteristic-zero inference from the unsuccessful projective quintic rank test is not used.

## Replay

Run `python3 -B replay.py`, `lean -j1 LoneHead.lean`, and `sha256sum -c SHA256SUMS`. The standalone split-prime replay uses the six possible unordered five-node sets because their internal chronology does not enter the scalar matrices. It checks all fixed denominators, including nonzero \(I_5(r)\) on \(X\), the Jacobi constant at the six proper roots, and the four monomial guards, two collision leading coefficients, and collision resultant with products respectively
\[
 (200005,162380,11545,57840,143458,17327,102287),\qquad
 (138122,54497,45045,156840,136186,29844,14679)
\]
at \(202751,202987\). Distinct split reduction of the fixed six Lobatto roots transfers these nonzero determinants and sums to characteristic zero; no moving clock or tableau is reduced. The module-style Lean file checks two scalar algebra identities entering the eigen-row and cubic leading coefficient argument, not the full physical flags or finite replay.
