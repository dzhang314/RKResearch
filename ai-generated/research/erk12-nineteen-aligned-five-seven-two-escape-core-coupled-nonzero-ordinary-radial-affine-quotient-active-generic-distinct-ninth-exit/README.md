# A generic uncanceled radial affine pole cannot have distinct eighth and ninth clocks

**Theorem.** In the real strict nineteen-stage aligned full-spread two-escape multiclock core, assume \(Bv=hP_1(c)\ne0,\ \lambda\mu\ne0,\ N_1=\nu X\ne0,\ M_3=XM_2\), and \(M_2\) genuinely affine. Assume the literal origin is \(h\)-active and the normalized base pole \(\rho=4\beta-3\) is nonold (\(\rho\notin\{0,1,2\}\)) and uncanceled. Then the actual eighth and ninth clocks cannot be distinct. This does **not** exclude the same-clock eighth/ninth, the silent origin, or the unrestricted nineteen-stage case. Unrestricted real ERK12 remains **19–20**. Written characteristic-zero proof and exact low-degree polynomial elimination, not native Lean.

## 1. The actual harmonic cubic and the two base receivers

Use the [normalized first-five marker](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-active-paired-exit/README.md#1-the-pair-fixes-one-exact-scale-field), \(t=c_3\ne0,\ x=c/t\), and \(A=D_5(2t)\ne0,\ B=D_5(t)\). In normalized heads \(V=v/v_3,\ W=w/(t^2v_3)\), the genuine nonzero nondirty nonterminal marker is \(P=mV+W\), where \(P(X)=-4D_5(tX)/(3A)\), \(m=1/3+\beta(X-2)\), \(\beta=(A+4B)/(3A)\). The same pinned paired result excludes a repeated sixth/seventh. Thus the [actual compensated old frame](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-one-nonfixed-primitive-exit/README.md#1-the-actual-harmonic-inlet-and-where-the-parameters-enter) has two distinct harmonic anchors \(S,L\), outside \(0,1,2\), with \(f(X)=X^2(2-X)\), \(w_h(X)=X^2(X-1)(3X-7)/3\). Its base driver is
\[
 W_0(X,V)=\big[-X^3(3X^2-15X+20)+(14-3X^2-3X)V\big]/12 .
\]
For a regular base receiver its true marker gives \(V=N/D\), where \(D=-3(X-\rho)\) and \(N=(12P+X^3(3X^2-15X+20))/(X-2)\). The \(X-2\) factor is exact by the paired read. Since \(N(\rho)\ne0\), a base receiver cannot occur at \(\rho\). Numerical origin here has actual \(V=0\) and is not assigned \(N(0)/D(0)\).

The actual harmonic cubic is explicitly
\[
 H_t(X)=2+(3-40t)X-2(4752t^5-5280t^4+1800t^3-240t^2+1)X^2-528t^5X^3 .
\]
Indeed \(N-fD=4(X-1)H_t/A\) by direct division of \(P-mf-w_h\); the replay checks this exact polynomial identity. Its two distinct physical roots \(S,L\) come from the real harmonic inlet. The leftover root \(r\) is real, possibly equal to one of \(S,L\); it is nonzero by \(H_t(0)=2\) and differs from \(\rho\) by true noncancellation. Set \(Q=(X-S)(X-L)\), \(e=S+L,\ j=SL\), \(\xi=(e-2)/j\), \(U=7e-3j-16\), and \(\gamma=20-8e+3j\). Write \(J_1=a(X-r)\) with \(a=-2112t^5/A\), so \(N-fD=(X-1)QJ_1\). Vieta gives the exact relations
\[
      j=\frac1{264t^5r},\qquad
      \xi=20t-\frac32-\frac1r-528t^5r .
\]
The actual harmonic calibration earns \(j,Q(2),U\ne0\) and the true square \(\mathcal R=f+2X(X-1)(X-2-U)/U,\ q=6Q(2)X/U\). It uses the active origin \(R_3(0)=0\), not just a formal polynomial assignment at a late stage.

Let \(y=X_8,\ z=X_9\) and assume \(y\ne z\). The eighth cannot be 0 (old zero read gives a duplicate), 1 (the regular base read restores the third), or 2 (both active peers are filled by the [actual pole count](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-nonzero-marker-must-be-radial/README.md)); it cannot be the truly uncanceled \(\rho\). A harmonic read at an old anchor duplicates its local features; at any fresh legal clock it violates the original square residual \(2X^3(X-1)Q/U\). Thus eighth is nonharmonic and its true \(D_+\ne0\). The [original combined equation](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-zero-marker-raw-seven-mixed-inlet/README.md#3-a-compensated-commutator-controls-the-ninth-tap) then makes the ninth-to-eighth tap zero at distinct clocks. The same nonzero, nonharmonic, old-clock and pole guards apply to ninth. Both are actual untapped base rows, not samples of a fitted model.

## 2. Reduce the two square equations to a cubic independent of the pole

Write \(s=y+z,\ \pi=yz\), and \(\mathcal T=X^2-sX+\pi\). Equality of the two original slopes gives the first secant \(s=2+\xi\pi\), and equality at \(y,z\) of the [second slope expression](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-shared-origin-silent-fixed-exit/README.md#3-recover-both-original-heads-and-the-square)
\[
               \frac{2XD-\gamma J_1/2}{(X-2)J_1}.
\]
The scope of these slope identities is independent of which marker specifies the two physical heads. All displayed pointwise denominators are nonzero, including \(X-r\) since the actual heads are nonharmonic. In particular for some real \(\ell\) the value \(XD/(a(X-r))\) at either receiver is \(\ell(X-2)+\gamma/4\).

For clarity, the two secants have no unseen singular Cramer branch: subtract the constant polynomial part from the second slope, writing its linear numerator as \(\alpha X+\beta_*\) before division by \((X-2)(X-r)\), with the common normalization of \(2XD\) rather than \(2XD/a\). Then \(\alpha r+\beta_*=6r(\rho-r)\ne0\). The second equation is \((\alpha+\xi\beta_*)\pi=r(\beta_*+2\alpha)\). If singular it forces \(\beta_*=-2\alpha\), and then \(1-2\xi=Q(2)/j\ne0\) forces both coefficients zero, a contradiction. The proof below does not need division by this Cramer denominator.

Let
\[
 A^\sharp=(-10e+9j/2+20)X^2+(25e-21j/2-52)X-j,\quad
 Z=\ell(X-2)+\gamma/4.
\]
An exact expansion of the true square, clearing \(D^2\), multiplying by \(U\) and removing its \((X-1)Q\) factor gives
\[
             2X^3D^2+XD J_1 A^\sharp+U(X-1)QJ_1^2.
\]
At the actual receivers all removed factors are nonzero. Divide by \(a^2(X-r)^2\) there and use the second slope. Thus \(\mathcal T\) divides the **cubic**
\[
               \mathcal P=2XZ^2+A^\sharp Z+U(X-1)Q .
\]
Also \(\pi\ne j\): otherwise the first secant yields \(s=e\), so \(\mathcal T=Q\) and the two later clocks are the earlier harmonic anchors.

## 3. Exact factorization, all exceptional branches

Let \(R_0+R_1 X\) be the remainder of \(\mathcal P\) by the monic \(\mathcal T\) with \(s=2+\xi\pi\), and write \(R_1^\sharp=(R_1+\xi R_0)/(2\xi-1)\). The denominator is nonzero by \(Q(2)/j\). The exact resultant in \(\pi\) of \(R_0,R_1^\sharp\) is
\[
 \frac{jU}{16}
 (-20\xi j+9j+4\ell+2)
 (8\xi j-3j+4\ell-4)
 (-20\xi j\ell+14\xi j+9j\ell-6j+4\ell^2-4).
\]
A common root always zeros this resultant even upon a leading coefficient loss; no division by any leading coefficient in \(\pi\) takes place.

* If the first factor in \(\ell\) vanishes, substitution gives \(4R_1^\sharp=(\pi-j)(8\xi j-3j-6)\) and \(4R_0=-(\pi-j)[\xi\pi(8\xi j-3j-6)+j(20\xi-9)]\). Since \(\pi\ne j\), this forces \(\xi=9/20,\ j=10\), so \(\{S,L\}=\{4,5/2\}\).
* If the last factor vanishes, \(2R_1^\sharp=2j(\ell-U)+\pi\) times that factor in the last term, i.e. \(2R_1^\sharp=2j(\ell-U)+\pi(-20\xi j\ell+14\xi j+9j\ell-6j+4\ell^2-4)\). Hence \(\ell=U\); the last factor then becomes \(U(8\xi j-3j-6)\), so \(j=6/(8\xi-3)\) with denominator earned. The exact \(R_0\) substitution is \(-3(20\xi-9)((8\xi-3)\pi-6)/(2(8\xi-3)^2)\). Again \(\pi\ne j\) forces the same \(\{4,5/2\}\).
* Those anchors are impossible: the exact rational gcd of \(H_t(4),H_t(5/2)\) is constant. Thus only the middle factor is available, so \(\ell=\gamma/4\). The exact remainder then imposes \(C\pi+L=0\), where
\[
 C=j(112\xi^2-90\xi+18)+18-44\xi,\qquad L=j(15-36\xi)+12.
\]
No division by \(C\) is needed.

## 4. The two scale resultants

With \(\ell=\gamma/4\), the receiver quadratic before monic normalization is \(XD/a-(\gamma/4)(X-1)(X-r)\). Here \(\gamma\ne0\), since otherwise the true second slope would require \(XD=0\) at both receivers. Its constant coefficient is nonzero (\(r\ne0\)), and its two distinct real roots earn full degree two. Write \(d=-3/a=A/(704t^5)\). Comparing coefficients and using \(s=2+\xi\pi\) gives
\[
 (4d-\gamma)\pi=-\gamma r,\qquad
        4d(\rho-2)=\gamma[r(1-\xi)-1].
\]
Together with \(C\pi+L=0\) this forces \(L(4d-\gamma)-\gamma r C=0\), without dividing by \(C\), \(\pi\), or a leading coefficient. Substitute the exact \(j,\xi,d,\rho\) expressions in \(t,r\); all clearing denominators are products of known nonzero \(t,r,A\) and rational constants. Take the two resultants in \(r\) against \(H_t(r)\), one for each of the last two scalar conditions. The replay gives exact degrees 30 and 45 in \(t\), with **monic gcd \(t^{13}\)** over \(\mathbb Q\). Any physical common solution would make both resultants zero, but \(t=c_3\ne0\). This closes the distinct receiver branch and does not use finite-field reduction or test the same-clock alternative.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
