# Small invariant forward cores: the receiver and clean-axis arguments do not require Gaussian ordinary pools

**Theorems (real, scoped).** In the original ordinary real lower triangular 20-stage order-fourteen rank window \((e_6,e_7,e_{11})=(13,14,19)\), put \(k=\dim U_r,z=\dim U_f\), the invariant reverse and forward dimensions. Suppose \(k\le2\). Then:
1. \(z\le1\) is impossible for either value of ordinary moving coupling.
2. If \(z=2\), the actual \(F_3\ne U_f\) is impossible for either coupling.
3. If \(z=2,F_3=U_f\), then \(M_3\subset U_r\), for either coupling. This is impossible for \(k\le1\). For \(k=2\) it gives \(M_3=U_r\), and the already proved affine dual-endpoint exclusion rules out \(\dim M_4=3\) at nonzero coupling. The nonzero-coupling rank-four fourth adjoint at \(k=2,z=2\) is **not** excluded here.

The earlier zero-coupling proofs used ordinary Gauss pools to supply pure-zero receivers and bound weighted clean axes. Here actual exterior stage rank supplies the receivers, and the exact scalar Gram bounds the clean axes even for a non-Gauss ordinary quadrature. Their exact arithmetic is unchanged.

## 1. Literal zero-head labels from exterior rank

Use original \(C=\operatorname{diag}(\mathbf c)\), \(B=\operatorname{diag}(\mathbf b)\), genuine numerical and pure spaces \(E_j,F_j\), and \(M_j=\operatorname{Ann}E_{13-j}\). Grade means rooted tree size minus one. The [actual band and coupling theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) gives
\[
 E_6=\mathcal P_6(C)\mathbf1+U_f+\mathbf w\mathcal P_{5-z}(C),\quad
 F_7=U_f+\mathbf w\mathcal P_{6-z}(C),\quad e_6=13.
\]
The representation is a genuine coefficient direct sum by the exact positive scalar Gram and band decomposition. Every one-clock element of \(M_7\) lies in \(U_r\) by the degree cap \(6-k\) and at least \(8-k\) effective moving labels. Thus the earlier pure-factor local rank and duplicate arguments remain valid.

Suppose we omit physical rows whose \(E_6\) trace has rank at most \(r\). The retained trace has dimension at least \(13-r\). Suppose the invariant part \(U_f\) is zero there and a scalar polynomial \(D\) is nonzero on all retained labels. If the actual head is \(w_i=0\) or \(w_i=R(c_i)/D(c_i)\) everywhere retained, multiply the trace by the invertible diagonal \(D(C)\). Its image is contained in the scalar polynomial space \(D\mathcal P_6+R\mathcal P_{5-z}\) evaluated on retained rows, plus at most one correction direction for each distinct zero-head label: for a marked head polynomial \(Q\), subtract \(R(a)Q(a)\) times the indicator of the zero-head rows at label \(a\). If \(h\) is the number of distinct retained zero-head labels, then
\[
             13-r\le 1+\max(6+\deg D,5-z+\deg R)+h .
\]
This bound applies also to zero ordinary weights, multiple physical rows, and two different head values at the same numerical clock. It is just a trace rank constraint, not a proposed smaller tableau.

## 2. Invariant dimension at most one

The [small-forward small-reverse proof](../dirk14-width-twenty-small-forward-small-reverse-zero-moving-complete/README.md) already covers zero coupling and \(z\le1\). Suppose nonzero coupling. The [actual missing-line theorem](../dirk14-width-twenty-unmarked-rank-nineteen-adjoint-support-cap/README.md) gives \(M_2\subset U_r\) and \(k\ge1\). The nonzero moving multiplier degree is at most \(z-k\), so \(z=k=1\). Also \(BF_2\subset M_2\) by the actual grade \(2+11=13\) pairing. Since the nonzero moving map is injective modulo the cores, the nonzero quadratic defect \(\mathbf g=A\mathbf c-\mathbf c^{\odot2}/2\) belongs to \(U_f\), its one-dimensional local line.

Section 4 of the cited small-core proof uses only \(z=1,\mathbf g\in U_f,k\le2\) for its pure identities, mask constancy, label counts and factor identities. In its notation, \(\mathbf g\) is a scaled indicator of its support at label \(\gamma\), the genuine cubic \(\mathbf f=\mathbf w L(C)\) has nonzero \(L\) of degree at most one, and \(\mathbf f^{\odot2}=a\mathbf g+\mathbf w T(C)\), \(\deg T\le4\). The legitimate Legendre identity is \(L_7(\mathbf c)=d_0\mathbf g+\mathbf w S(C)\), \(\deg S\le5\). At any exterior zero-head row the label is Gauss, independently of actual weights.

If \(L\) is constant, or affine and not dividing \(T\), that proof makes the actual mask \(E_6\) profiles constant (cost at most one). At exterior live rows \(w_i=T(c_i)/L(c_i)^2\); no live row is at a root of \(L\). If no exterior zero-head row existed, multiplication by \(L^2(C)\) would be invertible on the exterior, and its trace dimension at most nine since \(L^2\mathcal P_6+T\mathcal P_4\subset\mathcal P_8\), contradicting its true rank at least twelve. Thus a literal exterior zero-head row exists, at a proper Gauss label. Use the first such actual row in the fixed-factor primitive argument of the earlier proof: \(\mathbf h=\mathbf f\) for constant \(L\), or \(\mathbf h=L(C)\mathbf f\) when nondivisible affine. Its univariate factor \(R\) of \(L_7\) has degree at most four. The constant mask residual contributes a multiple of \(A\mathbf g\), which vanishes at the pure-zero receiver. The scalar and marked budgets are unchanged, and the pinned first primitive cannot vanish. That argument requires no nonzero ordinary weight at the receiver.

If \(L\) is affine and divides \(T\), let \(\sigma\) be its root and \(R=T/L\). The earlier proof gives \(L L_7=RS\), with cubic \(R\) a scaled factor of \((x-\sigma)L_7\). Omit the whole \(\sigma\) fibre and the actual mask if its clock differs. If \(\gamma\ne\sigma\), the mask is constant-profile and the omitted fibre has rank at most two (\(1,w\)), for a total omitted trace rank at most three. If \(\gamma=\sigma\), omit the single fibre of rank at most three (\(1,g,w\)); no constancy there is needed. On retained rows the true head is zero or \(R(c_i)/L(c_i)\). Apply §1 with \(D=L,z=1,\deg R=3\). The scalar polynomial part has dimension at most eight and retained trace rank at least ten. Thus there are at least two distinct literal zero-head labels outside \(\sigma\), both proper Gauss roots. Select their first two distinct-label zero-head physical rows in actual chronology. The two-receiver primitives of the cited proof use \(\mathbf f\in F_3\), marks \((x-\sigma)(x-d)\) and \((x-\sigma)(x-d)(x-e)\), and the actual constant mask contribution when separate. Their marked grade and scalar degree are unchanged, and the pinned exact resultants exclude simultaneous vanishing. This proves claim 1.

## 3. A moving cubic at invariant rank two

Suppose \(z=2,F_3\ne U_f\). Sections 1–2 of the [moving-cubic proof](../dirk14-width-twenty-small-reverse-moving-cubic-zero-moving-exclusion/README.md) use only the true bands and \(k\le2\). They produce the genuine cubic head \(\mathbf f\), a local quadratic defect \(\mathbf g\), and either a separate constant-profile \(\mathbf g\)-mask with whole fibre \(\tau\) omitted, or one omitted whole fibre \(\tau\) supporting all \(U_f\). The actual square and Legendre identities and the physical duplicate budget give \(L_7=RS\) where \(R\) is cubic. On the exterior every \(f_i=0\) has a proper Gauss clock and every live \(f_i=R(c_i)\).

The omitted trace rank is at most four in both arrangements: one constant mask plus a whole fibre of rank at most three, or a single whole fibre of rank at most four. Apply §1 with head \(\mathbf f\), \(D=1,z=2,\deg R=3\). The scalar part is in \(\mathcal P_6\) of dimension seven, but retained rank is at least nine. Hence at least two distinct literal exterior zero-head labels exist outside \(\tau\), with no Gaussian ordinary-pool hypothesis. At their first two distinct-label zero-head rows \(F_7\) vanishes by the actual exterior band. The earlier moving-cubic proof's two primitives apply to these very physical rows: the marks kill the whole skipped fibre and every preceding zero-head label, a separate mask contributes a multiple of \(A\mathbf g\), and scalar degree six and marked grade seven are paid. Its pinned 1470 affine cubic-only roles prohibit both residuals. Claim 2 follows.

## 4. Weighted clean axes from the exact scalar Gram

A weighted clean axis is a physical coordinate vector \(\mathbf e_i\in E_6\) with \(b_i\ne0\). The genuine pairing of \(E_6\) with \(F_7\), which contains \(L_7(\mathbf c)\), gives \(b_i L_7(c_i)=0\), hence \(c_i\) is a proper Gauss root. The same pairing with every \(F_7\) vector gives zero pure grade-seven (and lower) values at the actual axis.

Let \(H\in\mathcal P_6\) be the scalar profile of \(\mathbf e_i\), so \(\mathbf e_i-H(\mathbf c)\in F_6\). Its actual pairing with any scalar \(P\in\mathcal P_6\) gives
\[
                  \int_0^1 H(x)P(x)\,dx=b_i P(c_i).
\]
Evaluate this **integral**, not the ordinary weights of the actual tableau, by the fixed seven-node Gaussian rule with nodes \(\xi_j\) and positive weights \(G_j\): the product degree is at most twelve. Taking its degree-six cardinal polynomials as \(P\), we get \(H=(b_i/G_j)\ell_j\) if \(c_i=\xi_j\), where \(\ell_j\) is the corresponding Gaussian cardinal. This is the scalar profile imposed by the exact Gram even if the tableau's actual numerical pools are not Gaussian.

Two weighted clean axes at a common clock are impossible because the true first axis value at the second coordinate must equal this nonzero scalar profile (the pure difference vanishes there), contradicting the zero off-axis value. At two different clocks, extend the later actual axis and evaluate at the earlier one. Triangularity gives zero; the genuine grade-seven scalar profile of the extension is the primitive of the later axis's nonzero multiple of the degree-six Gaussian cardinal, and the pure difference at the earlier axis vanishes by the grade-six/seven pairing. Thus the primitive must vanish at the earlier Gauss node. The 42-role cardinal check in the [invariant-cubic proof](../dirk14-width-twenty-rank-nineteen-k2-zero-moving-invariant-forward-cubic-exclusion/README.md) excludes every ordered pair. There is consequently at most one weighted clean axis, with no assumption of ordinary Gauss pools.

## 5. Locality for the invariant cubic, at either coupling

Suppose \(z=2,F_3=U_f\). Sections 1–3 of the [small-reverse invariant-cubic proof](../dirk14-width-twenty-small-reverse-invariant-cubic-zero-moving-exclusion/README.md) produce the two genuine disjoint grade-three masks, cleared head, and actual square moments. They use only the pure algebra, real scalar Gram, and causal forward scalar primitive projection. Each mask has zero ordinary mass by purity, so its projected scalar moments survive independently of coupling. In the case with missing constant square moment, the actual exterior origin still earns \(S(0)\ne0\).

The exterior coefficient trace is injective of dimension eleven, and the true Legendre relation is \(L_7=wS\) exterior. If \(S=0\), its total local trace rank is at most \(2+2\cdot7=16<20-k\), whether or not all seven Gauss labels are present. If \(S\ne0\), the actual localized vector \(\epsilon_\xi\) at any root of \(G=\gcd(L_7,S)\) has nonzero ordinary mass (otherwise scalar Gram and its disjoint local support add a pure invariant direction). Its true product with \(B\mathbf w\) pairs to zero by grade \(6+6\), so constant-head poles have head zero. The good/bad pole count of the cited proof uses only those mass conclusions, actual local \(U_r\) dimension, and at most one weighted clean axis. The last was just proved independently of Gaussian ordinary pools. Thus at most \(k+1\) poles are bad with the same physical support reasoning.

The remaining effective \(\theta\) moments, square interpolants \(Z\) or \(Z_x\), and local identities in the cited proof use only genuine \(M_7,M_3\) pairings. With \(G\) monic of degree \(\delta\), \(P_*=L_7/G,S_*=S/G\), and the moving numerator \(Q\in\mathcal P_{2-k}\) of any actual \(\mathbf d\in M_3\), they give
\[
       Q=S_*T,\qquad Z=P_*^2T\ \text{or}\ Z_x=xP_*^2T,\qquad
       \deg T\le\delta-k-2 .
\]
At each good pole the two distinct exterior physical head values give zero local exterior \(U_r\) component. If \(S_*\ne0\), their two nonzero offsets from \(P_*/S_*\) give the shifted square identity; comparing with the global identity forces \(Q=T=0\) there. If \(S_*=0\), then \(Q=S_*T\) makes both actual \(\mathbf d\) entries zero, and \(P_*\ne0\) again implies \(T=0\). In the shifted interpolation case the Gauss pole label is nonzero, allowing cancellation of the extra \(x\). For nonzero \(Q\) there are at least \(\delta-k-1\) good poles, strictly beyond the bound on \(\deg T\). Hence \(Q=0\), proving \(M_3\subset U_r\) for either coupling.

For \(k\le1\) this contradicts the true \(\dim M_3\ge2\). For \(k=2\) it yields \(M_3=U_r\). The Gaussian third-space contradiction from the earlier proof applies only at zero coupling, whereas the [affine dual-endpoint exclusion](../dirk14-width-twenty-rank-nineteen-k2-affine-dual-endpoints-exclusion/README.md) applies at nonzero coupling if \(\dim M_4=3\), because \(U_r=M_3\subset M_4\). The fourth-rank-four nonzero-coupling case remains open here.

## Replay and scope

The exact primitive and cardinal role checks are unchanged and pinned in the input proofs. The new replay verifies the exterior rank inequalities and strict excess of good roots. These are scoped real exclusions and a locality reduction, not an unrestricted width-twenty exclusion or a Lean-native theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
