# Nonzero coupling cannot have a three-dimensional fourth adjoint at reverse rank two

**Theorem (real, scoped).** No original real ordinary lower triangular 20-stage order-fourteen Runge–Kutta tableau with genuine \((e_6,e_7,e_{11})=(13,14,19)\) has \(\dim U_r=2,\dim M_4=3\) and nonzero ordinary moving coupling. There is no condition on the terminal clock, repeated physical clocks, or ordinary weight signs. This closes the rank-three fourth-adjoint nonzero-coupling cell, not the remaining rank-four fourth-adjoint residuals.

The missing invariant reverse direction is local at one clock. Keep that entire physical fibre rather than transferring pure products there. The actual grade-three covector pairs with its local Legendre invariant component times the raw grade-four head, paying the otherwise missing square sample. An optional exceptional forward origin is handled separately.

## 1. The actual reverse complement and the two possible special forward profiles

Use original \(C=\operatorname{diag}(\mathbf c)\), \(B=\operatorname{diag}(\mathbf b)\), genuine numerical and pure spaces \(E_j,F_j\), \(M_j=\operatorname{Ann}E_{13-j}\); grade means rooted tree size minus one. The [small-forward theorem](../dirk14-width-twenty-small-forward-coupling-independent/README.md) and the [affine dual-endpoint theorem](../dirk14-width-twenty-rank-nineteen-k2-affine-dual-endpoints-exclusion/README.md) give \(\dim U_f=3\) and \(M_3\ne U_r\): a two-dimensional forward core would force \(M_3=U_r\), and that inclusion in \(M_4\) is impossible at nonzero coupling. The [actual bands](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) are
\[
 F_6=U_f+\mathbf w\mathcal P_2(C),\quad F_7=U_f+\mathbf w\mathcal P_3(C),
 \qquad M_6=U_r+\eta\mathcal P_3(C),\quad M_7=U_r+\eta\mathcal P_4(C).
\]
Choose \(\eta\) orthogonal to \(U_r\), with at least six effective labels. The actual \(M_2=\mathbb Rq\subset U_r\) by the [missing-line theorem](../dirk14-width-twenty-unmarked-rank-nineteen-adjoint-support-cap/README.md); the strict gains and \(\dim M_4=3\) give \(\dim M_3=2\). If \(q\) had more than one clock, \(q,Cq\in M_3\cap U_r\) would span \(U_r\), impossible. Thus it is local at one clock. Choose a local complement \(r_0\) in the invariant \(U_r\), supported at one clock \(\sigma\); it may share the clock of \(q\). The true grade-three moving cap is constant, so there is a genuine \(\mathbf d=\eta+\mathbf v\in M_3\) with \(\mathbf v\in U_r\). Advancement and independence give
\[
                 M_3=\mathbb Rq+\mathbb R\mathbf d,\qquad
                 M_4=\mathbb Rq+\mathbf d\mathcal P_1(C).
\]
A local \(E_9\) vector at any clock other than \(\sigma\) thus annihilates all of \(U_r\) and \(\eta\) there: the local restriction of every invariant component outside \(\sigma\) is in \(\mathbb Rq\), and pairing with \(\mathbf d\) then pays the head. It is in \(E_6\), and if pure its local ordinary mass zero gives zero scalar profile by the exact positive scalar Gram, hence it lies in \(U_f\). We use this local grade-nine transfer at ordinary clocks only. Also each local \(U_r\) component outside \(\sigma\) is already in \(M_4\).

The genuine \(f_3=2,f_4=3\) or 4 and the invariant-fourth obstruction ensure a grade-four raw moving head \(\mathbf w_{\rm raw}\in F_4\). We use the geometry underlying the [full-fourth-rank proof](../dirk14-width-twenty-three-forward-fourth-rank-four-coupling-independent/README.md), but transfer only at ordinary clocks:
* If \(f_4=4\), \(U_f\subset F_4\) by the saturated cap, and its same-clock products transfer at every clock other than \(\sigma\). Each such component is an algebra of disjoint actual pure indicators. Products with the raw grade-four head likewise transfer there, making its value constant on each indicator.
* If \(f_4=3\), the actual plane \(K=F_3=F_4\cap U_f\) is clock-invariant, and its local pair products are in \(U_f\) already by grade six. If \(K+\operatorname{span}(KK)=U_f\), then at every ordinary clock its local triple products (grade nine) also transfer, giving the same local algebra and indicator geometry. Each indicator there has some local \(K\) member nonzero on it; multiplying that member by the raw head gives a local grade-seven pure vector in \(U_f\), hence constancy of head on the mask as before.
* If \(K+\operatorname{span}(KK)=K\), then \(K\) is an algebra of two grade-three indicators. Its earliest-pivot causal forward projection preserves scalar exactness and the true constant-line cubic primitive-error budget. The two-cubic determinant and anchored primitive pair of the cited proof force an actual base-live exterior origin \(o\) with zero head. The remaining invariant line has a representative \(\mathbf u_0\) at original clock zero and nonzero at \(o\). This geometry can be cleared without any local transfer at \(\sigma\): each \(\chi\mathbf w_{\rm raw}\) is locally in \(F_7\), hence in \(U_f\) by its degree-three moving cap. It is zero at \(o\), so has zero coefficient on \(\mathbf u_0\), and is constant on its K-mask. Clear the head by the grade-three indicators. The full Legendre identity, with nonzero coefficient \(\lambda\) on \(\mathbf u_0\) (from \(o\)), now forces \(\mathbf u_0\) constant on each K-mask, where the head is zero. Clear \(\mathbf u_0\) by those constants. Its representative is still local at zero, and on exterior origin rows
\[
                        L_7(0)1=\lambda u_0+S(0)w.
\]
If the exterior origin head is constant, it is zero there, so \(\mathbf u_0\) is a third pure indicator. Otherwise keep the varying exterior origin.

Move every invariant direction at \(\sigma\) into the full local subspace \(U_\sigma\), of dimension \(r\) (possibly zero). Do not impose an algebra property there. Let \(e=1\) only when the K-algebra construction left a varying exterior origin at zero **outside** \(\sigma\); otherwise \(e=0\). In that case put \(\mathbf u_o=\lambda\mathbf u_0\), already clear of both K-masks and supported on the exterior origin. There are exactly \(3-r-e\) other pure disjoint indicator masks outside \(\sigma\), each with ordinary mass zero. Clear the raw head on them by its constant values, obtaining \(\mathbf w\in F_6\). In the K-algebra construction the initial clearing uses grade-three masks, so the adjusted raw head is still grade four; any third constant-origin mask already has zero head. In the other constructions no shift was made at \(\sigma\), only on ordinary masks. The actual weighted head decomposition is
\[
                       B\mathbf w=\mathbf v'+\eta p(C),\qquad
                       \mathbf v'\in U_r .
\]
All clearing shifts change only \(\mathbf v'\). In every case the numerical cleared square equals the raw grade-four square minus the constant squared shifts on the ordinary masks, so \(\mathbf w^2\in E_8\) and its two marks lie in \(E_{10}\). Moreover the product of **any** pure local grade-six vector at \(\sigma\) with \(\mathbf w\) is a genuine grade-ten vector: on the full \(\sigma\)-fibre the head equals a grade-four raw representative, and the local vector is zero elsewhere. If \(e=1\), the same holds for \(\mathbf u_o\), with the true K-algebra grade-four head. These grade-ten products are paired with \(\mathbf d\in M_3\), not transferred to grade six.

## 2. Exact local quotient ranks and the \(S=0\) case

The genuine coefficient representation of \(E_6\), \(\mathcal P_6(C)\mathbf1+U_f+\mathbf w\mathcal P_2(C)\), is injective by dimension thirteen. A one-clock member of \(M_7\) lies in \(U_r\) by its degree-four moving cap on at least six effective labels. Thus the total dimension of all local trace kernels is two, and the total local \(E_6\) trace rank is \(18\). Outside the ordinary masks, the full \(\sigma\)-fibre, and the optional extra origin, the Legendre relation is \(L_7(c_i)=w_i S(c_i)\), \(\deg S\le3\); at \(\sigma\) its literal relation is
\[
                           L_7(\sigma)1=\mathbf u_\sigma+S(\sigma)\mathbf w,
                              \quad \mathbf u_\sigma\in U_\sigma.
\]
If \(e=1\), the exterior origin relation is \(L_7(0)1=\mathbf u_o+S(0)\mathbf w\). The full \(\sigma\)-trace is \(1,w,U_\sigma\); elsewhere ordinary masks contribute their separate ranks, and ordinary exterior traces are \(1,w\). The extra varying origin, if present, contributes total rank two (one invariant direction, one remaining quotient rank).

If \(S=0\) in the K-algebra geometry, an ordinary three-mask system has local rank at most \(3+14=17\), contradiction. With a varying exterior origin its total rank is at most \(2+2+14=18\), so equality forces all seven ordinary Gauss exterior fibres to vary. The exterior origin indicator belongs to \(U_f\) by its literal nonzero constant Legendre value. Every exterior Gauss-label indicator is then in \(E_6\), using its scalar Gauss cardinal and subtracting all pure mask and origin values. Thus the ordinary \(\eta\)-pools are zero on the seven Gauss exterior labels and the origin. The \(\eta w\)-pools on those eight labels have moments through degree six zero (pair \(\eta\mathcal P_4\subset M_7\) with \(\mathbf w\mathcal P_2\subset E_6\)). They are not all zero, else \(\eta\in U_r\), and barycentric uniqueness makes each nonzero. But the genuine \(\mathbf d\) pairing with \(\mathbf u_0\odot\mathbf w\in E_{10}\) kills the exterior origin pool: its local \(U_r\) component kills \(w\). Contradiction.

For the other geometries at \(S=0\) there is no extra varying origin outside \(\sigma\). If \(\sigma\) is Gauss, the total local rank is at most \(3+12+2=17\). If it is non-Gauss, \(\mathbf u_\sigma=L_7(\sigma)1\) on its full fibre, so the quotient rank beyond \(U_\sigma\) is at most one. Total rank is at most \(3+14+1=18\), and equality again requires all seven exterior Gauss fibres varying and a special quotient rank one. The full \(\sigma\)-indicator is in \(U_\sigma\). Each exterior Gauss-label indicator is in \(E_6\) by its scalar Gauss cardinal minus actual mask values and the full \(\sigma\)-indicator value. Thus the \(\eta\)-pools are zero on those seven exterior labels and on the full special fibre. The eight \(\eta w\)-pools have vanishing degree-six moments as above; at least one is nonzero since \(\eta\) annihilates all invariant directions and is otherwise not local-annihilator-valued. Their barycentric relation makes the special pool nonzero. The true grade-ten \(\mathbf d\) pairing with \(\mathbf u_\sigma\odot\mathbf w\), where \(\mathbf u_\sigma=L_7(\sigma)1\) and \(L_7(\sigma)\ne0\), kills that special pool. This is again a contradiction. Hence \(S\ne0\) in every geometry.

## 3. Actual effective samples, including a silent special fibre

Set \(G=\gcd(L_7,S)\) monic, \(\delta=\deg G\le3\), \(P_*=L_7/G,S_*=S/G\). At every root \(\xi\) of \(G\), take a scalar selector \(s\) of degree at most \(\delta-1\). The pair \((sP_*,-sS_*)\) gives the nonzero genuine exterior local \(E_6\) vector \(\epsilon_\xi\) on that label after removing ordinary mask values. At the optional extra origin (apart from \(\sigma\)), subtract \(s(0)\mathbf u_o/G(0)\in U_f\). At a nonshared \(\sigma\), subtract \(s(\sigma)\mathbf u_\sigma/G(\sigma)\in U_f\); if \(\sigma\) is a shared root different from \(\xi\), the selector itself kills it. At \(\xi=\sigma\) retain the full special fibre. These actual localized vectors have entries \(P_*(\xi)-S_*(\xi)w_i\) on their retained fibre. Coefficient injectivity proves they are nonzero and not in \(U_f\), so every ordinary pole occurs exterior and their ordinary masses are nonzero (zero mass plus locality would make them pure by scalar Gram). Their actual weighted pairing with \(\mathbf w\in F_6\) is zero by grade \(6+6\); thus constant ordinary exterior pole heads are zero.

Let \(t\) be the rank of the full \(\sigma\)-trace modulo \(U_\sigma\). Its possible values are as follows.
* If \(\eta_\sigma\ne0\), its actual local functional on the trace is nonzero, since otherwise it would be local in \(U_r\) and orthogonal to itself. It annihilates \(U_\sigma\). If \(\sigma\notin G\), the actual Legendre relation gives \(P_*(\sigma)1-S_*(\sigma)w\in U_\sigma\), hence \(t=1\). If \(\sigma\in G\), the nonzero quotient of \(\epsilon_\sigma\) is annihilated by this nonzero functional; hence \(t=2\) (only \(1,w\) extend the invariant trace).
* If \(\eta_\sigma=0\), every local vector at \(\sigma\) annihilating \(U_r\) belongs to the genuine \(E_6=\operatorname{Ann}M_7\). Thus the \(E_6\) local trace is the full localized \(E_6\) space; its pure subspace \(U_\sigma\) is exactly the kernel of ordinary mass by scalar Gram, and \(t\le1\). If \(\sigma\in G\), its nonpure \(\epsilon_\sigma\) makes \(t=1\). Also in this silent case the literal local vector \(\mathbf w|_\sigma\), zero at other clocks, belongs to \(U_\sigma\): it is in localized \(E_6\), and its ordinary mass is zero because \(B\mathbf w=\mathbf v'+\eta p(C)\) and \(\eta_\sigma=0\), so its local weighted entries sum to zero. The actual \(\mathbf d\) square pairing on the full \(\sigma\)-fibre is therefore zero, using the true grade-ten vector \((\mathbf w|_\sigma)\odot\mathbf w\) (the head on that fibre equals a grade-four raw representative). This does not assert raw constant head values at a silent shared pole.

Count ordinary exterior labels and the optional extra origin; add \(\sigma\) as a label only if \(t\ge1\). Let \(s_p\) count ordinary varying poles and add a shared \(\sigma\) precisely if \(t=2\). The local rank identity is \(18=3+m+s_p\) with \(m\) the total label count just defined: a shared \(\sigma\) contributes quotient one or two as appropriate, and a nonshared one contributes zero or one. Thus \(m=15-s_p\). Ordinary masks and ordinary constant poles have zero \(\eta\) entries by indicator (or nonzero constant \(\epsilon\)) annihilation and orthogonality to the local sum-zero subspace. Drop the \(\delta-s_p\) ordinary constant and special silent shared poles from effective labels. A silent nonshared \(\sigma\) with \(t=1\) requires one extra drop, denoted \(a=1\); otherwise \(a=0\). A silent nonshared \(\sigma\) with \(t=0\) was never counted as a label. The number of effective labels is
\[
                               n=15-\delta-a.
\]

At each effective label define \(\theta_\xi\) by
\[
 \sum_{\mathrm{ext},\,c_i=\xi}\eta_i[H(c_i)+w_iP(c_i)]
     =\theta_\xi[S_*H+P_*P](\xi),
\]
where the special sample uses the whole fibre if present. At ordinary labels this is the usual actual relation or \(\epsilon_\xi\) annihilation; at the nonshared special or optional extra origin label it follows by annihilating its true local invariant Legendre term; at the shared special label by \(\epsilon_\sigma\). Use the ordinary \(\eta\)-pool divided by \(S_*(\xi)\) when nonzero, otherwise the \(\eta w\)-pool divided by \(P_*(\xi)\ne0\). These relations and the fact that \(\eta\) kills every invariant direction imply some \(\theta\ne0\); otherwise \(\eta\) would belong to the actual local annihilator \(U_r\). The polynomial numerator span \(S_*\mathcal P_6+P_*\mathcal P_2=\mathcal P_{9-\delta}\) paired with the actual \(\eta\mathcal P_4\subset M_7\) gives all moments through \(13-\delta\). If \(a=1\) these extend through \(n-1\), contrary to a nonzero \(\theta\) by Vandermonde invertibility. Hence \(a=0,n=15-\delta\), and every effective coefficient is a common nonzero scalar times \(1/V'(\xi)\) for the actual monic effective-label hull \(V\).

## 4. The true square identity and ordinary poles

For the genuine \(\mathbf d=\eta+\mathbf v\in M_3\), interpolate
\[
                     Z(\xi)=
            \frac{\sum_{\mathrm{ext},\,c_i=\xi} d_iw_i^2}{\theta_\xi}
\]
at all effective labels. Its degree is at most \(n-4=11-\delta\) by the three square moments from §1. Omitted ordinary masks and constant poles have zero head. An omitted silent \(\sigma\) contributes zero square moment by the paid local product in §3. At any ordinary off-pole label \(S_*Z=P_*^2\) by the actual constant head and local \(U_r\) annihilation. At an effective nonshared \(\sigma\) the same equation follows without constant head: multiply its actual Legendre relation by \(d_iw_i\) and sum there. The product \(\mathbf u_\sigma\odot\mathbf w\) is a genuinely paid grade-ten vector annihilated by \(\mathbf d\). Moreover the local invariant component \(\mathbf v\) kills \(w\), so the true \(\theta_\sigma\) relation gives \(\sum d_iw_i=\theta_\sigma P_*(\sigma)\). Thus after dividing the Legendre equation by \(G(\sigma)\theta_\sigma\ne0\), \(S_*(\sigma)Z(\sigma)=P_*^2(\sigma)\). At an optional extra exterior origin outside \(\sigma\), use exactly the same calculation with \(\mathbf u_o\odot\mathbf w\in E_{10}\). This pays every off-pole sample, without transferring a local vector at \(\sigma\).

There are \(15-s_p-\delta\ge15-2\delta\) off-pole effective roots of \(S_*Z-P_*^2\), exceeding its degree \(14-2\delta\). Hence \(S_*Z=P_*^2\) identically. Coprimality forces \(S_*\) constant nonzero; comparing \(\deg P_*^2=14-2\delta\) with \(11-\delta\) gives \(\delta=3\). Thus \(P_*\) is a scaled quartic Gauss factor.

At every ordinary varying pole \(\xi\ne\sigma\), its local \(U_r\) component is in \(M_4\) (only the actual \(q\) direction can occur there). It annihilates the genuine numerical cleared square in \(E_8\). The local exterior kernel of \(1,w\) therefore forces at most two distinct exterior heads (ordinary mask-sum conditions separate their contributions even at the same label). The shifted first and square moment calculation of the full-fourth proof, using the nonzero constant moving numerator of \(\mathbf d\) and the global identity, shows that one head is formal \(P_*/S_*\). The other group supports the nonzero \(\epsilon_\xi\), has nonzero ordinary mass and zero \(\eta\)-pool. Since \(B\mathbf w-\eta p(C)\in U_r\) and its local part kills both \(1,w\), its group sum there is zero. Hence the nonformal head is zero. Constant ordinary exterior poles were already known to have zero head. No binary or local-transfer assumption is made on a shared \(\sigma\).

## 5. A single primitive through the first actual ordinary pure-zero row

Define the uniform head by
\[
        \mathbf h=S_*\mathbf w
            +\frac{\mathbf u_\sigma}{G(\sigma)}
            +\frac{\mathbf u_o}{G(0)},
\]
omitting the second term if \(\sigma\in G\), and omitting the last term if \(e=0\). Each included local term comes from the literal Legendre relation, making \(\mathbf h=P_*(\mathbf c)\) exactly on that whole special nonshared fibre or the optional extra origin. On ordinary exterior rows \(\mathbf h\) is formal \(P_*(c_i)\) or zero at a proper Gauss label. If \(\sigma\in G\), its entire actual fibre will instead be killed by a scalar factor \(x-\sigma\).

There is a genuine ordinary exterior zero-head row outside \(\sigma\) and the optional extra origin. Indeed omit the \(3-r-e\) ordinary masks and the whole special fibre of actual trace rank \(r+t\). The retained rank of \(E_6\) is at least \(13-(3-r-e)-(r+t)=10+e-t\ge8+e\). If there were no ordinary exterior zero-head row, formal equality everywhere retained (including the extra origin through its uniform relation) would put the scaled trace in \(\mathcal P_6+P_*\mathcal P_2\), plus at most \(e\) extra local dimensions from \(\mathbf u_o\) (all its clock marks are scalar multiples). Its rank would be at most \(7+e\), impossible. At an actual ordinary exterior zero-head row, the original head is zero because \(S_*\ne0\).

Choose the first such physical row at clock \(d\ne\sigma\) in original forward order. All \(F_7\) values vanish there by its literal zero head and absence of invariant support. Use \(J=x-d\) if \(\sigma\notin G\), or \(J=(x-\sigma)(x-d)\) if it is shared. The scalar input degree is at most six. The genuine marked input \(\mathbf h\odot J(\mathbf c)\) is in \(F_6\): the raw head degree is four, at most two scalar marks are used, and each clearing shift or added correction is a one-clock pure grade-six vector multiplied by a constant on its own clock. Thus its actual extension belongs to \(F_7\), as do all individual ordinary mask extensions. The residual input \((P_*(\mathbf c)-\mathbf h)\odot J(\mathbf c)\) is zero on every preceding or current exterior row, by literal firstness, exact formal values, the uniform correction on a nonshared \(\sigma\) and extra origin, or the skip factor on shared \(\sigma\). On each ordinary mask it is constant and its contribution is a multiple of the mask's zero extension. Actual triangularity therefore makes the scalar and marked outputs coincide and vanish. Scalar exactness gives
\[
                    \int_0^d P_*(x)(x-d)\,dx=0
            \quad\text{or}\quad
                    \int_0^d P_*(x)(x-\sigma)(x-d)\,dx=0 .
\]
Up to scale \(P_*\) is a product of four distinct Gauss factors; in the skipped case \(\sigma,d\) are distinct proper Gauss roots. The [already exact 392 unskipped and 1470 skipped Gauss role checks](../dirk14-width-twenty-rank-nineteen-k1-three-forward-core-zero-moving-exclusion/README.md) exclude both. This completes the rank-three fourth-adjoint nonzero-coupling exclusion.

## Replay and scope

The replay verifies the silent-fibre extra-moment count, the genuine off-pole degree excess and receiver trace and grade bounds. It reuses pinned exact Gauss primitive roles. This is a scoped real proof, not a whole-tableau Lean theorem or an unrestricted width-twenty stage lower bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
