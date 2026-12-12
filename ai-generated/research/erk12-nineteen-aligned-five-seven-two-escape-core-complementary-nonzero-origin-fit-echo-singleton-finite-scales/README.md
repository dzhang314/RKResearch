# Finite forward scale set in the clean-seven singleton-origin branch

**Theorem.** In the real nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=\lambda=0,\ \mu\ne0,\ N_1(X)=\nu X\ne0,\ R_3(0)\ne0\), suppose literal7 is clean and the numerical origin is singleton. There is a nonzero (formally specified) polynomial \(J(S)\) of degree at most 10,296 that vanishes at \(S=c_6/c_3\). In particular \(S=3\) is impossible, and the chart has at most 51,480 candidate forward scale pairs \((S,t)\), \(t=c_3\). This is finiteness of the **two scale coordinates only**, not a classification of tableau entries, a closure of this chart, or a new unrestricted lower bound. Real ERK12 remains **19–20**. Exact written proof and a small residue witness, not native Lean.

## 1. The actual six known living anchors

The original [complementary census](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-ordinary-zero-marker-exit/README.md) and [nonzero-marker geometry](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-marker-two-pairs/README.md) give eight individual nonendpoint living labels, all distinct with nonzero \(Bw\), and eight distinct raw labels with nonzero \(v=R_3(c)\), apart from compensated literal2. There are three actual living \(h\)-active labels: the three real simple roots of the actual fit \(R_3\), because \(R_3\mathcal H=\gamma/H_8\) and the raw labels are disjoint from those roots. Literal1 is \(h\)-silent by its nonzero \(R_3(0)\)-read, and its actual origin alias gives \(b_1=1/42\). The actual terminal satisfies \(c_{19}=1,\ b_{19}=1/42\).

The [original first-six calculations](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image/README.md#3-uniform-cubic-fit-and-the-genuine-sixth-stage) use singleton \(d\), uniform fit and the lower primitives: \(t\ne0\), \(S\notin\{0,1,2\}\), with genuine raw normalized values \(1,-4,S^2(2-S)\) at \(1,2,S\). Literal5 is clean at normalized \(2\) because its paired literal4 is already raw. The [four-input seventh-row calculation](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-zero-marker-raw-seven-mixed-inlet/README.md#1-the-actual-fresh-seventh-row) is marker-independent: at clean7 its roots \(0,2\) would restore padded duplicates, and \(S\) is its only remaining clock. Thus the early living anchors 5,7 have clocks \(2t,St\), with \(W_5=-4/3,\ W_7=-S^3T/12\) in normalized driver units, \(T=3S^2-15S+20>0\). The actual marker through zero forces \(D_5(2t)\ne0\) and
\[
       L(S,t)=\frac{16D_5(St)-S^3T D_5(2t)}{S-2}=0 .
\]
Exact division removes only the guarded \(S-2\). At this stage \(S=4\) is not forbidden.

Both early living anchors are \(h\)-silent because they share raw labels with nonzero \(v\), and at least one has nonzero \(\beta=b(I-C)\). In the [reverse paid comparison](../erk12-nineteen-aligned-fifth-fibre-safe/README.md#2-a-forced-matched-inlet-then-the-spectral-veto), all \(h\)-active clocks are distinct; therefore its fourth retained site is a true quiet living score at the same reflected label \(p\) as the third retained active site. This match cannot be at original origin, because literal1 is the only living origin and cannot be the first quiet score (5 or7 precedes it in reverse). The active match is raw, since the nonterminal living labels are individually distinct. The first two active retained reflected clocks \(\tau,u\) are living: the first \(\beta/h\) ratio is nonzero and the second cannot vanish by the exact pair equation
\[
                        3p^2-4p(\tau+u)+6\tau u=0 .
\]
Indeed a zero second ratio would give \(p=2\tau\) and then \(2\tau(2\tau-u)\ne0\). These two clocks are among the three reflected roots of \(R_3\); the argument does not impose the old second pair. The fourth retained quiet site cannot be 5 or7: literal19 and at most one numerical-unit living stage can be omitted that late, whereas literal2 is earlier than the already retained 5 or7. Consequently the two early anchors, the three \(R_3\)-roots and the quiet mate at \(p\) give six distinct nonendpoint living labels.

## 2. Two necessary reflected-clock polynomial equations

Use the physical cubic pencil and three known linear factors
\[
 \begin{split}
 R_0(x)&=x[(S-4)x^2+6tx-2St^2],&
 U_0(x)&=(x-t)(x-2t)(x-St),\\
 R(x)&=R_0(x)+\kappa U_0(x),&
 G(x)&=(x-2t)(x-St)(x+p-1)R(x).
 \end{split}
\]
For a true \(\kappa\), \(R(x)\) is a nonzero multiple of \(R_3(x)\) by its three early raw reads, so \(G\) is the scaled six-anchor hull. The full nonendpoint living hull is \(G K_2\) with the true remaining monic quadratic \(K_2\). Define
\[
 \ell_j(f)=42\int_0^1 x^j f(x)\,dx-f(1)-{\bf1}_{j=0}f(0),
 \qquad 0\le j\le3 .
\]
The ordinary exact scalar moments through degree eleven and the two literal endpoint weights give \(\ell_j(GK_2)=0\). In particular the matrix \([\ell_j(x^n G)]_{0\le j\le3,\ 0\le n\le2}\) has rank at most two. Let \(E_i\) be its four three-row determinants, cubic in \(\kappa\). Their four-by-four coefficient matrix in \(\kappa\) annihilates the nonzero vector \((1,\kappa,\kappa^2,\kappa^3)\). Its determinant, divided exactly by the guarded \(t^6\), gives a necessary \(A(S,t,p)=0\), of degrees \(24,48,12\) in \(S,t,p\).

Here there is a compact second polynomial without needing to identify the unused active root. Let \(x_1,x_2,x_3\) be the reflected roots of the actual cubic, and let \(r_3,r_2,r_1,r_0\) be its coefficients of reflected degrees three, two, one and zero. The product over the three unordered pairs of
\[
               3p^2-4p(x_i+x_j)+6x_i x_j
\]
vanishes by the one actual pair. Its symmetric expansion is quadratic in the three elementary symmetric functions. The replay verifies that exact expansion from the product and forms \(P_{\mathrm{pair}}\) by scaling by \(r_3^2\), using \((r_3,-r_2,r_1,-r_0)\) as the homogeneous elementary coefficients. In particular \(P_{\mathrm{pair}}(S,t,p,\kappa)\) vanishes and has degrees \(2,6,6,2\) in \(S,t,p,\kappa\). This division-free encoding does not choose an artificial pair of roots. Thus \(B(S,t,p)=\operatorname{Res}_\kappa(E_0,P_{\mathrm{pair}})/t^6\) vanishes; the division is exact and the degrees are \(18,36,24\) in \(S,t,p\).

## 3. The scale projection is nonzero with a certified degree cap

Formally set \(K(S,t)=\operatorname{Res}_p(A,B)\) and \(J(S)=\operatorname{Res}_t(K,L)\); both are necessary at the actual clocks by common-root vanishing. Their large coefficients need not be materialized. The inner resultant has degrees at most \(24\cdot24+12\cdot18=792\) in \(S\) and \(24\cdot48+12\cdot36=1584\) in \(t\), by counting the two types of row in its Sylvester determinant. The outer bound is therefore \(5\cdot792+4\cdot1584=10{,}296\), since \(L\) has degrees \(4,5\) in \(S,t\).

At \(S=3\), the exact marker \(L\) keeps degree five with unit leader modulo **1609**, and is squarefree there with factor degrees two and three. At each factor's field generator both \(A,B\) retain full degrees \(12,24\) in \(p\) and have constant gcd. These two field calculations cover all five marker roots by Frobenius symmetry. The resulting inner determinant \(K\) is nonzero at every one of those roots, so the outer determinant has nonzero reduction at \(S=3\). This proves \(J(3)\ne0\) in characteristic zero, even if its degree in \(S\) is smaller than the cap. The argument certifies nonvanishing of the full formal projection without a claim about its leading coefficient or the integrality of an arbitrary actual \(S\).

Finally \(L\) has leading term \(-10560S^3(S-4)t^5\), and at \(S=4\) it retains degree four exactly. Thus at every allowed \(S\) it is a nonzero polynomial of degree at most five. This proves the count \(5\cdot10{,}296\) of forward scale pairs; no finite count for \(p,\kappa\) or the remaining tableau entries is asserted in this packet.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -

Exact replay uses python-flint, with a byte-for-byte cold comparison below one second.
