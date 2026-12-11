# Shared physical half and one shared new harmonic label: fresh zero-pool exit

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker real width-nineteen ERK12 chart, with the nonuniform square and zero \(Bv\)-pools of the [Cauchy hidden-pairing theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-cauchy-hidden-pairing/README.md). Both genuine first-seven inlets are fresh. Suppose their first-half clock is the same physical numerical label \(t=r\), and the two early singleton sets overlap in exactly one further label \(a\), so are \(\{t,a,b\}\) and \(\{t,a,c\}\), where \(b\ne c\).

**The entire stated subchart is impossible**. The shared-half all-three-overlap case was excluded earlier. This proof does not impose nonsingularity of any middle pairing. It uses two exact integer resultants and guard identities only, without large number-field certification. The remaining distinct-half two-overlap subcharts are not covered here. Unrestricted real ERK12 remains **19--20**. Exact arithmetic, not native Lean.

## 1. Four known clocks and the silent label

Here \(u=1-t\), and the two completed first-pair labels are \(p=2t,\ q=2t-1\). The four known labels \(t,p,q,a\) are pairwise distinct and nonfixed. Their monic hull is
\[
J_4=(X-t)(X-2t)(X-(2t-1))(X-a).
\]
The monic complementary quartic hull \(N\) contains \(b,c\), the one new complete middle-pair label, and the unique silent label \(\eta\). All eight labels are distinct and avoid the fixed roots of \(D=D_5\).

The same Cauchy reconstruction as in the earlier [four-known-clock theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit/README.md) applies to this \(J_4\). In the five-dimensional rational residue space modulo \(D\), solve
\[
J_4 Z\equiv 42X^2(1-X)^2D'(X)\pmod D,\qquad \deg Z\le4 .
\]
The inverse exists at the actual point because the four known labels are nonfixed. The actual solution has degree four, and its monic normalization is \(N\). The replay constructs the jointly scaled integer Cramer vector \(N_i(t,a)\), \(0\le i\le4\), by replacing each column of the multiplication matrix for \(J_4\) by the displayed right side. These polynomials have bidegree \((12,4)\). Therefore \(\mathcal N(t,a,X)=\sum_iN_i(t,a)X^i=N_4(t,a)N(X)\) at the actual point, with \(N_4\ne0\).

Normalize the actual forward harmonic reads to \(F(X)=X^2(p-X)\); the reflected reads are \(K G(X)\), \(G(X)=(1-X)^2(X-q)\), \(K\ne0\). Write \(B(X)=F(X)G(X)\). Vieta's product on both common labels \(t,a\) gives exactly the same affine compatibility as in the [all-cross theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-causal-rank3-and-all-cross-fresh-exit/README.md):
\[
B(x)/D(x)=-\frac{\kappa}{K}(x-\eta),\qquad x=t,a .
\]
The affine slope is nonzero, so this determines the silent label
\[
\eta=\frac{t B(a)D(t)-a B(t)D(a)}{B(a)D(t)-B(t)D(a)}.       \tag{1}
\]
The denominator is nonzero because \(t,a\) are distinct nonfixed labels and their affine slope is nonzero.

## 2. Three polynomial gates

Use the genuine fresh-marker polynomial
\[
K_t(S,P)=tD'(2t)P^2-(4t^2-2tS+P)((20t-2)P-tS).
\]
At the forward new pair \(a,b\) it vanishes with \(S=a+b,P=ab\). At the reflected new pair with physical clocks \(a,c\) it vanishes after complementing their clocks at scale \(1-t\). Thus the two primitive integer resultants
\[
\begin{aligned}
F_0(t,a)&=\operatorname{pp}\operatorname{Res}_X\bigl(\mathcal N(t,a,X),K_t(a+X,aX)\bigr),\\
G_0(t,a)&=\operatorname{pp}\operatorname{Res}_X\bigl(\mathcal N(t,a,X),K_{1-t}(2-a-X,(1-a)(1-X))\bigr)
\end{aligned}
\]
both vanish. Each has bidegree \((44,16)\).

Reduce the numerator and denominator of (1) by their exact polynomial common factor, writing them as \(a_\eta,b_\eta\). The divided factor is nonzero at the actual point because the original denominator is nonzero there. The condition \(N(\eta)=0\) gives the third primitive integer gate
\[
E_0(t,a)=\operatorname{pp}\sum_i N_i(t,a)a_\eta^i b_\eta^{4-i}=0 .
\]
Its bidegree is \((40,24)\).

## 3. Centered reflection invariants and two resultants

Set \(z=2t-1,\ w=2a-1\). Reflection sends \((z,w)\) to \((-z,-w)\). Since \(D(t)\ne0\), the fixed midpoint is excluded, so \(z\ne0\). After substituting \(t=(1+z)/2,\ a=(1+w)/2\) in the three integer gates and clearing powers of two, let the resulting polynomials be \(\widehat F,\widehat G,\widehat E\). They are computed exactly, and \(\widehat F(z,w)=\epsilon\widehat G(-z,-w)\) for a sign \(\epsilon\), while \(\widehat E\) has definite parity under this simultaneous reflection. Hence the even and odd polynomials \(\widehat F+\epsilon\widehat G\) and \(\widehat F-\epsilon\widehat G\), and the definite-parity \(\widehat E\), all vanish.

Put \(s=z^2,\ v=zw\). For any such polynomial of parity \(e=0\) or 1, divide by \(z^e\ne0\); every monomial becomes
\(z^{i-e}w^j=s^{(i-j-e)/2}v^j\).
A common power of the nonzero \(s\) clears the possible negative exponents. After removing integer content, the three invariant polynomial gates \(S,A,E\) have bidegrees \((30,16),(29,16),(32,24)\) in \(s,v\). All the divisions used here are earned nonzero guards, not speculative leading-coefficient divisions.

Their two exact integer resultants
\[
R(s)=\operatorname{Res}_v(S,A),\qquad T(s)=\operatorname{Res}_v(S,E)
\]
have degrees 824 and 1040. The exact gcd identity, up to a nonzero integer constant, is
\[
s^{128}(4s-1)^8
(4356s^4-6336s^3+2436s^2-156s+1)^8(33s^2-30s+5)^{16}.
\]
All factors are excluded directly by the already-earned physical clock guards:
\[
\begin{aligned}
D(t)&=\frac{z}{8}(33s^2-30s+5),\\
D(p)D(q)&=D(1+z)D(z)\\
 &=(4s-1)(4356s^4-6336s^3+2436s^2-156s+1).
\end{aligned}
\]
Both expressions are nonzero in the original chart, and \(s\ne0\). Hence the two resultants cannot have a common actual \(s\). The argument needs no claim that a resultant zero conversely gives an actual clock; all leading-degree drops are included in the common-root implication for the formal Sylvester determinants.

## Replay

The standalone Python-FLINT exact replay constructs the Cauchy coefficients, all three gates, the reflection invariants, exact integer resultants and their full gcd identity. It verifies the physical guard identities exactly. Read-only Dot cloud cold runtime 35.37s, exit 0.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
