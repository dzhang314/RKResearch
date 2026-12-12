# Terminal anchor and monic recovery of the living hull

**Theorem.** In the real aligned full-spread width-nineteen two-escape multiclock cubic core, retain a nonzero fifth-row complement \(\mu\ne0\).

* With \(Bv=0\), the full zero-weight plane, **including literal origin if it were raw**, has dimension nine. Hence literal1 has \(b_1\ne0\), and the ten living sites are precisely literal1, literal19 and the eight other original living sites. With \(Bv\ne0\), the full zero-weight plane has dimension one or two; at most one site besides literal2 is raw, necessarily \(h\)-active at the affine root of \(P_1\) in \(Bv=hP_1(c)\).
* In the \(Bv=0,\lambda=0,N_1(0)\ne0\) branch, the six genuine living anchors at physical5,7,18,17,15,13 recover the complete living hull \(L_8\), every ordinary weight (by label, with the literal endpoints distinguished), and the normalized \(W\) of all eight nonendpoint living positions. If 9 is clean, its extra known anchor reduces the recovery from a monic quadratic to a monic linear polynomial. The recovery works also if \(N_1\) shares an interior fixed root. It does not assert that every proposed set of anchors is realized by a tableau.

This is a guarded exact reduction, not a new unrestricted real ERK12 bound; the interval remains **19–20**. The written proof and rational replay are not native Lean.

## 1. Include literal origin in the raw-plane rank proof

Let \(Z_{\rm all}\) be the coordinate plane of **all** literal locations with \(b_i=0\). For any \(z\in E_6\cap Z_{\rm all}\), let \(p\) denote its actual degree-at-most-six scalar model. Then \(p(c)-z\) is in \(F_6\). The literal terminal read of every \(F_6\) vector is zero, and \(c_{19}=1,\ b_{19}=1/42\) by the true [two-escape flag](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md#1-the-entire-clock-filtration-of-the-backward-flag). In particular \(z_{19}=0\), so \(p(1)=0\), whether or not literal1 is in \(Z_{\rm all}\). The ordinary scalar moments of \(p\) through degree five vanish since \(Bz=0\). Writing \(p=(1-X)q\) and testing against \(q\) gives \(\int_0^1(1-X)q(X)^2\,dX=0\), hence \(p=0\). Thus
\[
 E_6\cap Z_{\rm all}=F_6\cap Z_{\rm all}=\ker(B|_{F_6}).
\]

The true row space \(W=hP_3+\mathbb R Bw\) restricts to just the \(hP_3\) part on \(Z_{\rm all}\), because \(Bw\) vanishes there at every individual coordinate, including 1 if raw. For \(Bv=0\) its restricted rank is four from the already earned distinct nonorigin active \(v\)-labels. Adding a possibly raw origin cannot increase the rank past four. The [nonorigin census](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-ordinary-zero-marker-exit/README.md#1-the-original-nine-position-zero-weight-plane) gives pure kernel dimension five and nine nonorigin raw sites. Hence the full coordinate plane has dimension \(5+4=9\); necessarily \(b_1\ne0\).

For \(Bv\ne0\) the actual affine \(P_1\) is nonzero. The image \(B(vP_3)\) has rank four: \(h\) has at least five active clocks, and at most one is a root of \(P_1\). The two \(B(wP_1^{\rm space})\) marks are independent modulo \(hP_4\) because \(\mu\ne0\) and \(W+WC=hP_4+\sigma P_1^{\rm space}\) is direct. Thus the actual ordinary \(F_6\)-image has rank six, with pure kernel exactly \(\mathbb R d\). At each raw position \(h_iP_1(c_i)=0\), so the restricted \(hP_3\) has rank zero or one. This proves the count. A raw literal origin would have to be \(h\)-active: otherwise the actual \(W\) annihilates its axis, making it a raw \(E_6\)-axis and hence pure by the terminal argument, which contradicts its origin read. Thus an origin exception requires \(P_1(0)=0\), and then occupies the single available active raw slot. In particular a nonzero constant \(P_1\) leaves only literal2 raw. When \(P_1(0)\ne0\), the same genuine \(W\)-formula gives \(h_1=0\) and the origin axis in \(E_6\); its [anchored alias](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-marker-two-pairs/README.md#3-the-original-origin-depending-on-the-intercept) gives \(b_1=1/42\) and the lower marker, so \(M_3,N_1\) are divisible by \(X\).

## 2. Match the six original living anchors

For the remainder assume \(Bv=\lambda=0,\ \mu\ne0,\ N_1(0)\ne0\). Use the [literal two-pair chronology](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-marker-two-pairs/README.md), not just its paid projection. In reflected units let \(\tau=1-c_{18},\ u=1-c_{17},\ p=1-c_{16}=1-c_{15}\), and \(a=1-c_{14}=1-c_{13}\). The first two are genuine living active and 15,13 are genuine living quiet p/a scores. All four of those forward living clocks are distinct. The matched ratio equations imply the convenient guarded parametrizations
\[
 u=\frac{p(3p-4\tau)}{2(2p-3\tau)},\qquad
 a=\frac{p\tau(3p-4\tau)}{p^2-2\tau^2}.
\]
Indeed the numerator \(3p^2-4p(u+\tau)+6u\tau\) at \(2p=3\tau\) is \(3\tau^2/4\ne0\). After substituting \(u\), the affine primitive denominator is \(-p(p^2-2\tau^2)/(2(2p-3\tau))\); it cannot vanish since the constant term \(\tau p u\) is nonzero at the actual primitive root.

Write \(t_0=c_3\) and \(S=c_6/t_0\). The [uniform-origin echo](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-uniform-origin-echo/README.md) gives actual forward living positions 5 and 7 at \(2t_0,St_0\). Nonorigin sites with \(v=0\) outside literal2 are living by the raw census. These two clocks, and the four reverse living clocks, belong to the eight individually distinct living nonendpoint labels already proved. The two nonzero \(R_3\)-roots are \(1-\tau,1-u\). Put \(s_c=(1-\tau)+(1-u)\), \(p_c=(1-\tau)(1-u)\). The forward quadratic from the echo supplies
\[
 s_c=-6t_0/(S-4)\ne0,\quad p_c=-2St_0^2/(S-4),\quad
 6t_0^2-4s_c t_0+3p_c=0,\quad S=4-6t_0/s_c .
\]
The guards are actual \(t_0\ne0,S\ne4\), not a generic choice of quadratic root.

One additional independent equation links the two true quiet reverse advances. The genuine \(VA^2-\beta P_4(Y)\) of the [physical cut](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-marker-two-pairs/README.md#5-restore-the-paid-labels-to-the-literal-physical-order), with \(P_4(X)=X^4/20-pX^3/8+p^2X^2/12\), has the **same** nonzero \(Bw\)-coefficient at both quiet sites, and \(VA^2=0\) at both by the established chronology (all preceding \(VA\)-reads are zero). Therefore their actual normalized \(W_i=w_i/(t_0^2v_3)\) satisfy
\[
              p^5 W_{13}=a^3(6a^2-15pa+10p^2)\,W_{15}.
\]
This uses only two reads of one original row, and is valid without dividing by the terminal marker at either site.

## 3. Recover every remaining living clock without a generic rank assumption

Let \(K_0=t_0^2v_3\ne0\), and let \(n(X)=K_0N_1(X)\). The **actual** \(W_5=-4/3\) and \(W_7=-S^3(3S^2-15S+20)/12\) are nonzero. Thus the affine \(n\) is fixed by \(n(c_i)=F(c_i)/W_i\) for \(i=5,7\), since their clocks are distinct. This reconstruction does not require \(F(c_i)\ne0\), so it allows a shared fixed host at either site.

Form the monic polynomial \(G\) of the six distinct recovered living anchors. If 9 is clean, it is the paired fresh label from the [echo result](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-uniform-origin-echo/README.md#2-the-eighth-is-raw-a-clean-ninth-has-only-the-paired-alternative); in that case include its actual clock in \(G\) as a seventh anchor. Write \(L_8=G K_m\) with the remaining monic factor of degree \(m=2\) or \(1\), respectively. The true fixed-root congruence is
\[
               L_8 \equiv k(1-X)P_6(X)n(X)\pmod{D_5},
                  \qquad k=42\delta/K_0\ne0 .
\]
At any of the five interior roots \(\xi\) with \(n(\xi)\ne0\), an individual living nonendpoint label cannot equal \(\xi\): the true equation \(F(\xi)=w_iN_1(\xi)\) and \(F(\xi)=0\) would give \(w_i=0\), contradicting the individual living census. Thus **all** known-anchor factors are nonzero there. There are at least four such roots. Use any \(m+1\) distinct ones and interpolate the values
\[
                 I(\xi)=(1-\xi)P_6(\xi)n(\xi)/G(\xi)
\]
by a polynomial \(I\) of degree at most \(m\). Since \(K_m(\xi)=k I(\xi)\) on those nodes, \(K_m=k I\) as polynomials. In particular the leading degree-\(m\) coefficient \(I_m=1/k\) is necessarily nonzero; this is earned from the actual monicity, not an assumption of generic rank. So \(K_m=I/I_m\) and \(k=1/I_m\). The remaining unshared fixed-node congruences are exact constraints. If there is a shared interior fixed root, it was **not** used for interpolation; the separate condition is \(L_8(\xi)=0\) there, already proved by the original Cauchy identity. No residue or clock that could vanish at a shared root was used as a divisor.

Consequently the remaining one or two living labels and the entire hull are determined (the quadratic may leave the physical order of its two real roots unspecified). The ordinary difference is now exactly
\[
             \mathcal B-\mathcal B_{\mathrm L}=
                       \frac{k\,n(X)}{42F(X)L_8(X)}.
\]
For an individual nonendpoint living label \(x\) with \(F(x)\ne0\), its ordinary weight is \(k n(x)/[42F(x)L_8'(x)]\); this also applies to a numerical unit peer, because the literal terminal weight already cancels the fixed terminal weight. If \(F(x)=0\), it must be an interior shared root (origin is singleton) and the actual weight is instead
\[
             b_i=\omega_x+\frac{k\,n'(x)}{42F'(x)L_8'(x)} .
\]
The roots of \(L_8\) and \(F\) used here are simple by their already earned inventories. The ordinary origin and terminal weights are \(b_1=1/42-k n(0)/(42L_8(0))\) and \(b_{19}=1/42\). Finally the original \(Bw\)-Cauchy row gives the normalized \(W_i=k/[42 b_i L_8'(x)]\) **also at the shared root**. Its denominator is earned from the living census and the simplicity of the actual hull. This recovers the ordinary weights and driver reads of every remaining candidate, without claiming the raw labels or tableau taps are thereby uniquely determined.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
