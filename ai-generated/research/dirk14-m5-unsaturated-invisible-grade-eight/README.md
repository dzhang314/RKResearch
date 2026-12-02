# Real DIRK14 width 19, unsaturated invisible M₅: the extra grade-eight row and exact reflected cuts

Use the [literal eight-head residual](../dirk14-m5-unsaturated-nonzero-pool-eight-heads/README.md): real ordinary width-19 order 14, literal terminal-one C(2), full-\(E_{11}\) \(M_5\), \(f_5=3,\ k=1,\ z_{\rm core}=2\), nonzero numeric pooled \(q\), invisible actual reflected cubic \(0\ne d\in U_r\). The actual class algebra has 18 literal classes and one signed physical duplicate. The reverse factor \(0\ne L\in\mathcal P_1\) in \(M_4=U_r+\mathbb R(qL)\) is **not** taken to vanish at the forward complementary clock \(\tau\). All uses of a matched factor are identified below.

The valid progress is:

* The exact projected grade-eight row has an **eighth** independent component. A single exceptional contact leaves a computable debit; two actual contacts kill it.
* Regardless of \(L\), no zero-ordinary, \(q\)-live class can precede the fifth weighted proper clean class. There are either **zero or four distinct dirty clock labels** before the sixth, all after the fifth. The count is of labels, not physical rows or even classes. In the four-label case the mixed square refunds the extra mode and proves a zero original earliest proper clean diagonal, whether or not one of the four labels is \(\tau\).
* Matching \(L(x)\propto x-\tau\) is excluded for the zero-label placement and the four-label placement **containing \(\tau\)**. The four-label placement with **both complementary classes after the sixth** is held even for matching \(L\); see the precise grade-8 audit in [AUDIT.md](AUDIT.md). The uncovered cases are not an unrestricted stage-bound change.

## 1. Exact projected grade-eight space

Keep the true reverse-last class matrix \(N'=\pi N E\), where \(N\) is the actual reversed transpose, \(\pi\) sums actual covectors over each literal class, and \(E\) inserts at its **last physical reverse** representative. \(N'\) is lower triangular in that order, and \(\ker\pi=U_r\). Write \(x=c\) and \(y=1-x\); \(\lambda=1-\tau\). Use the genuine class covectors \(\beta=\pi b,\ W=\pi q\); the literal terminal is at \(y=0\), has positive ordinary weight but zero \(W\). The original forward origin is the last class, at \(y=1\). The first six projected weighted nonzero clean classes are the six interior Lobatto clocks. All seven off-pole head classes and both exceptional classes are \(W\)-live, with zero ordinary weight. The \(h\)-mask is silent in both. A read here is a literal **class** read, not a numeric clock pool.

Write \(D=L'_7/56,\ G=xD\), \(v=Ah=w+u_v\) for the actual grade-four carrier as normalized in the residue proof, and let \(u\) span the missing local core line at \(\tau\), disjoint from \(h\). Then
\[
     E_5=\mathcal P_5(c)\oplus\big(\mathbb Rh\oplus v\mathcal P_1(c)\big),
       \qquad\dim E_5=9 .
\]
The independence of the scalar part follows from exact ordinary moments and positivity of the polynomial Gram. The known \(G\)-component of \(e_s\) in the direct \(E_8\) band makes it independent of \(E_5\). Consequently \(M_8^0=\operatorname{Ann}(E_5+\mathbb R e_s)\) has dimension nine, and \(\pi M_8^0\) has dimension eight. Let \(\mathcal K\) be the clean-only barycentric row on the seven nonterminal forward clean clocks \(G(r)=0\), with value \(1/G'(r)\) there, zero elsewhere. It kills \(E_5+\mathbb R e_s\). Also \(q\mathcal P_5\subset M_8^0\): scalar moments of \(q\) vanish through ten, of \(qw\) through six, and the local core pairings and terminal entry are zero. The two sources \(W\mathcal P_5,\mathcal K\) are independent since there are seven distinct actual off-pole heads with nonzero class \(W\), where \(\mathcal K=0\).

Let the two complementary classes at \(\tau\) have true \(v\)-values \(v_1\ne v_2\). Define \(\mathcal Z\) to equal the local covector \((v_2,-v_1)/(v_2-v_1)\) on them (mass one, \(v\)-read zero), and on nonterminal clean clocks set
\[
       \mathcal Z(r)=-\frac{G(\tau)}{(\tau-r)G'(r)}\quad(G(r)=0).
\]
On all other classes it is zero. The degree-six \(G\)-cardinals give the scalar compensation \(-p(\tau)\) for all \(\deg p\le6\). It kills \(h,v,Cv,e_s\), hence lifts to \(M_8^0\). It does not kill \(u\): on the two complementary classes \(v=w+\gamma u\), with \(w,u\) independent. In particular \(\mathcal Z\) is independent of the other summands, which both annihilate \(u\). Thus the **actual** projected band is
\[
       \pi M_8^0=W\mathcal P_5(y)\oplus \mathbb R\mathcal K
                                      \oplus \mathbb R\mathcal Z . \tag{1}
\]
If \(\tau=1\), the two complementary classes are distinct from the true terminal, which is never used as a support of \(\mathcal Z\).

Use \(\mu=-1/(\eta\omega)\) with \(\eta,\omega\) the nonzero barycentric and terminal-remainder scales from the residue proof, \(g_r=\beta_r G'(1-r),\ P_r=P(1-r),\ V_r=g_rP_r,\ \rho_r=\beta_r/W(r)=\mu(\lambda-r)V_r\) at reflected nonterminal clean clocks. Then
\[
          \mathcal K(r)/W(r)=\mu(\lambda-r)P_r=\rho_r/g_r,\qquad
          \mathcal Z(r)/W(r)=\mu G(\tau)P_r .
\]
At complementary class \(i\), its independent normalized read is
\[
                       d_i:=\mathcal Z_i/W_i
                                    =\mu G(\tau)(P(\tau)-v_i).     \tag{2}
\]
For an exact calculation, let \(a_0=-S(\tau)/G(\tau)\) and \(D_\tau=(qw)_{\rm pool}(\tau)=\eta/H_{\rm off}(\tau)\ne0\). The actual unit on the complementary block is \(1=a_0w+u_0\), \(u_0\in\mathbb R u\). Thus \(\sum W_i=a_0D_\tau,\ \sum W_i v_i=D_\tau\). The square gives \(\sum W_i v_i^2=P(\tau)D_\tau\); substituting its exact two-node linearization yields \(P(\tau)=v_1+v_2-a_0 v_1v_2\). In particular \(W_i(v_i-v_j)=D_\tau(1-a_0v_j)\), a nonzero read for \(j\ne i\). Since \(\mathcal Z_i(v_i-v_j)=-v_j\) and \(\omega H_{\rm off}(\tau)=G(\tau)(1-a_0 P(\tau))\), division gives \(d_i/\mu=G(\tau)(1-a_0P(\tau))v_j/(1-a_0v_j)\). The square identity \(P(\tau)-v_j=v_i(1-a_0v_j)\) gives (2). In particular \(d_1\ne d_2\). No numerical pool is substituted for either actual \(W_i\).

## 2. The actual mixed square with one, two, or no exceptional contacts

Let \(X\) be the first five proper weighted clean clocks in reverse-last order and \(z\) the sixth. All six are the fixed interior roots of \(D\). Set \(F_5(y)=\prod_{r\in X}(y-r),\ F_6=(y-z)F_5=D/429,\ p_5=yF_5,\ I=Jp_5\), where the reflected \(J\) integrates from zero. The true grade-seven projected primitive error of \(\beta p_5\) is \(-W R\), \(\deg R\le4\), with \(R(r)=\rho_r I(r)\) on \(X\). At every actual zero-ordinary \(W\)-live class strictly before the sixth, it's an actual zero: \(R(y_i)=0\). There is one root per distinct seen clock, even if two classes share it. The finite fixed tests give \(I(r)\ne0\) at all six proper clean knots.

For an anchored degree-\(\le6\) polynomial \(p\), prescribe \(p(r)=R(r)/\rho_r\) on all six. Then the two inputs \(W R,\beta p\) match through the sixth, including at all earlier dirty classes, the silent mask, and the true terminal (by \(p(0)=0\)). The genuine mixed difference is
\[
 \mathcal X=N'(W R)-\big(N'(\beta p)-\beta Jp\big)
                        = W T +\chi \mathcal K+\nu\mathcal Z,
                        \qquad \deg T\le5.                         \tag{3}
\]
Indeed the first term advances the actual \(qR\in M_7^0\) to \(M_8^0\); the true terminal cut is preserved by \(Ae_s=0\). Class insertion only introduces a \(U_r\) correction, whose advance is in \(M_4\). The second term has the actual projected grade-seven cap \(W\mathcal P_4\). By causality \(\mathcal X=\beta Jp\) on the entire prefix. On a seen off-pole head this gives \(T=0\), on a seen complementary class \(i\) it gives \(T(\lambda)+\nu d_i=0\), and at the six clean knots
\[
   \rho_r Jp(r)=T(r)+\chi\mu(\lambda-r)P_r+\nu\mu G(\tau)P_r .     \tag{4}
\]
If both complementary classes are seen, (2) gives \(\nu=T(\lambda)=0\). If only one is seen, setting \(\Delta=V_z I(z)-R(z)/[\mu(\lambda-z)]\), the precise refund reads
\[
           -\frac{\Delta^2}{V_z p_5(z)F'_6(z)}
                           = \frac{\nu G(\tau)v_i}{F_6(\lambda)} . \tag{5}
\]
Here no definite sign of the quotient is assumed. To verify it, divide (4) by \(\mu(\lambda-r)\). The numerator on its right, regarded as a polynomial of degree at most five in \(r\), has value \(\nu G(\tau)v_i\) at \(\lambda\) by (2) and the actual zero at class \(i\). Thus the leading six-node divided difference of \(V_r Jp(r)\) equals the right side of (5) by the elementary partial fractions of \(1/F_6(\lambda)\). Its left side is the usual scalar square: \(p\) and \(I\) agree at \(0\) and \(X\), so \(I-p=(y/7+\ell)p_5\), \(\ell+z/7=\Delta/[V_z p_5(z)]\). Since \(\tau\) is seen, \(R\) has factor \(\lambda-y\) and \(V_r I(r)=R(r)/[\mu(\lambda-r)]\) on \(X\), with a degree-three fit. The Jacobi identity \(g_rJ[yF_6](r)=C_0=1/(56^2\cdot429)\) and \(J^2p_5=yI-J[yp_5]\) yield the displayed square as in the [older six-clean derivation](../dirk14-m5-invisible-later-pole-first-diagonal/README.md), §2. All denominators are nonzero by the distinct true knots and \(\tau\notin G^{-1}(0)\). In particular a **single observed class with actual \(v_i=0\)** suffices to refund the old square, even without a second contact. In general one observation does not imply \(\nu=0\).

One can also read the debit from a genuine forward advance. Pair (3) with the local class-constant \(u\). Both \(W\mathcal P_5\) and \(\mathcal K\) kill \(u\). The insertion error paired against \(Au\in F_7\subset B_\infty\) also vanishes. Thus, writing \(Au=u'+w A_3(c)\) in the true \(F_7\), the exact \(qw\) moments through six and its monic-hull seventh moment \(\eta\) give
\[
              \nu\mathcal Z(u)
                     =\eta [y^4]R\, [x^3]A_3 .                    \tag{6}
\]
There is no hypothesis about equality of \(L\)'s root and \(\tau\) in (1)–(6).

## 3. Four seen labels force the square and zero diagonal, even with one or no pole

Suppose four **distinct** \(W\)-live zero-ordinary labels precede the sixth. Then \(R\) has exact degree four. Either all four are off-pole, or three are off-pole and at least one complementary class is actually seen at \(\lambda\).

The new fixed rank statement on each five-node \(X\) is
\[
       (g_r I(r),\ r g_r I(r),\ r^2g_r I(r),\ 1,\ r)_{r\in X}
              \quad\text{is invertible}.                          \tag{7}
\]
The replay tests every one of the six choices exactly in two distinct split reductions; determinant products are \(61235,197821\). This is a fixed real Lobatto matrix claim and imposes no modular reduction on \(\lambda\) or any unknown coefficient.

Write \(I-p=(y/7+\ell)p_5\). The exact Jacobi identity just used gives, on **all six** proper knots,
\[
        Jp(r)=(r-\ell-8z/7) I(r)-8C_0/(7g_r).                    \tag{8}
\]
If all four seen labels are off-pole, their actual zeros of \(T\) imply \(T=R L_1\) for an affine \(L_1\). The first five equations (4), (8), multiplied by \((\lambda-r)g_r\) after dividing by \(\rho_r\), become
\[
 g_r I(r)(\lambda-r)(r-\ell-8z/7-L_1(r))
                +(-8C_0/7-\chi)(\lambda-r)-\nu G(\tau)=0.
\]
If three labels are off-pole and one is the pole, \(B_3=R/(\lambda-y)\) is a nonzero scale of their actual cubic hull. The three head zeros give \(T=B_3 U_2\), \(\deg U_2\le2\). On the same five knots the first term in the last display is replaced by
\[
                  g_r I(r)\big((\lambda-r)(r-\ell-8z/7)-U_2(r)\big).
\]
In either case the two grouped multiplier polynomials have degrees at most two and one. Thus (7) forces each polynomial zero, and in particular
\[
              \nu=0,\quad\chi=-8C_0/7,\quad
              T(y)=R(y)(y-\ell-8z/7).
\]
At \(z\), (4), (8) give \((-\ell-z/7)(\rho_z I(z)-R(z))=0\). The literal anchor of \(p\) gives \(\rho_z I(z)-R(z)=(\ell+z/7)\rho_z p_5(z)\), so \(\rho_z I(z)=R(z)\). The true degree-six weighted input \(\beta p_5\) first becomes nonzero at the sixth weighted class, and its actual output there is zero. The original first proper forward clean diagonal at \(\alpha=1-z\) is therefore zero. It is exactly the diagonal of \(N'\) there, since other physical copies of the class are earlier in reverse and cannot receive the last-representative insertion. Moreover (6) now shows \(Au\in F_6\), an actual one-grade forward refund. None of this invokes the invalid stronger second-primitive equality discussed in [AUDIT.md](AUDIT.md).

## 4. Exhaustive degree-at-most-seven chronology through the sixth

For the first five weighted proper clean clocks, let \(X_4\) be the first four, \(e\) the fifth, and \(F_j,p_j=yF_j,I_j=Jp_j\) the true nodal tests. The projected errors for \(p_4,p_5\) are \(-WR_3,-WR\) with caps three and four. All earlier zero-ordinary \(W\)-live labels are compulsory common roots. The [first-five proof](../dirk14-m5-invisible-very-late-first-five/README.md), §§1–3, depends only on these distinct roots, not on which type of dirty class supplies each root:

* At zero/one/two/three earlier labels, the mixed input \(W f\) is compared with \(\beta p\) using \(f\) divisible by their actual hull. All their physical class occurrences are zero, including both complementary amplitudes if both are present at the same label. The ordinary anchor clears the true terminal; a coincident dirty class there is separately cleared by the factor if necessary.
* The weighted reads are the actual \(\rho_r I_j(r)\) on \(X_j\). There are at most three distinct earlier dirty labels because \(R_3\ne0\); the checked \(I_4,I_5\) guards ensure no division by a zero weighted reading.
* The mixed advance for degree \(\le2\) is in \(W\mathcal P_3\), for degree \(\le3\) in \(W\mathcal P_4\), by \(M_5\to M_6\) and \(M_6\to M_7^0\), not by \(M_8^0\). The signed insertion climbs only to \(M_4\). Thus the older two-/three-root scalar determinants and single-root projective quintics have exactly the same hypotheses and proof on this full dirty set.

They exclude every such root before the fifth, including a lone exceptional at that time. Between fifth and sixth there are at most four distinct dirty labels by \(R\). The [two-/three-label tests](../dirk14-m5-invisible-between-two-three/README.md), §§1–3, likewise only match the true hull and degree-\(\le7\) caps, so they exclude counts two and three regardless of whether that hull includes \(\lambda\).

For one distinct label \(\xi\), the [nested one-head proof](../dirk14-m5-invisible-between-one-exclusion/README.md) transfers as follows. Put \(M=y-\xi,\ \ell_r=\rho_r/M(r)\) on \(X\); these are nonzero because \(R(r)=\rho_r I(r)\ne0\). The mixed probes multiply by \(M\), thus clear every earlier dirty class, even two observed amplitudes of the same exceptional clock. They give the same first-five relations \(aB_5=a(A+S Y_5),\ aI_5=0,\ A=-S\xi,\ S\ne1\), with \(a_r=\ell_r/F'_5(r)\). The constant probe through fifth really is available because there are no earlier dirty classes. If \(\xi=z\) the older fixed collision gate applies (an exceptional label cannot equal \(z\)). Otherwise extend \(\ell\) to the sixth. Exactly the same mixed overlaps give \(b^\flat B_6=b^\flat U(Y)\), \(b^\flat YB_6=b^\flat V(Y)\), with \(b^\flat_r=\ell_r/F'_6(r)\), \(\deg U,\deg V\le2\) and \(V=zU+S(y-\xi)(y-z)\). The rank-one commutator comparison in the cited §3 gives (with \(u_2=[y^2]U\))
\[
 b^\flat K(Y)=\tfrac87\big(D_0+u_2D_1/(1-S)\big)\mathsf T_6,\qquad
 [y^3]K=-u_2/(1-S),\qquad D_0=b^\flat J[yF_6],\quad D_1=a J[yF_6].
\]
If its right coefficient is nonzero, the older genuine-degree refund and fixed four monomial tests apply unchanged: they use the displayed coefficient's nonzeroness, not its source. If it is zero, all six nonzero entries give \(K=0\) and \(u_2=0\). For an off-pole label the exact residue gives \(D_0=-\mu C_0 Q_*(1-\xi)/F_6(\xi)\ne0\), \(Q_*=(x-\tau)P\), the older contradiction. For an exceptional label \(\xi=\lambda\), however, \(D_0=0\) **exactly**, so this reasoning alone would fail. Now \(U=u_0+u_1y\) and \(K=(1-u_1)V-(y+u_0)U\). At \(z\), \(K(z)=-U(z)^2\) implies \(U=u_1(y-z)\); \(u_1\ne0\) by invertibility of \(B_6\) (an anchored primitive cannot have all six proper roots and a double zero at zero). Inserting \(V\) gives
\[
      (1-u_1)(z u_1+S(y-\lambda))-u_1(y-u_1 z)=0
\]
as an exact affine identity. Its leading term gives \((1-u_1)S=u_1\), and its constant term then gives \(u_1(z-\lambda)=0\), impossible. This covers one or two early complementary **classes** sharing the sole dirty clock, with no use of (1). This completes the zero-or-four count for every \(L\).

## 5. What is and is not excluded for matching \(L\)

Let \(a,b_*\) be the first two projected weighted proper clean clocks. They have exact nonzero \(\rho\) and no doubling. With \(A_a=a^3(a-2b_*)\rho_a,\ A_b=b_*^3(2a-b_*)\rho_{b_*}\), define \(d_*=A_a+A_b,\ n_*=b_* A_a+a A_b\). The true first-two contact from the eight-head residual says \(L(1-y)\) is proportional to \(n_*-d_* y\) (including the constant case \(d_*=0\)); these two coefficients cannot both be zero from the distinct nonzero weighted contacts. In the matching case \(L(x)\propto x-\tau\) it demands \(d_*\lambda=n_*\), with \(d_*\ne0\).

* **No dirty label through sixth.** The [nested no-head proof](../dirk14-m5-invisible-through-sixth-no-head/README.md), §§1–2, uses only the true reflected caps through grade seven. Therefore the clean ratios up to scale are \(\rho_r=r^{-j}\) for \(j=1,2,3\), or one of the fixed spectral lines \(\rho_r=F'_6(r)c_r(t)\) described there, for the degree-five determinant in \(t\) and the selected sixth knot \(z\). Independently of \(L\), this is a finite list of at most 33 projective clean ratio arrays (including nonreal candidates in the count): interpolate \(\widetilde Q(y)=Q_*(1-y)\) from the six \(\rho_r/g_r\) and \(\lambda\) must be one of its at most five roots. If \(L\) matches, the first-two condition fixes the root by \(d_*\lambda=n_*\); the old exact homogenized monomial and spectral norms exclude it. No grade-eight mode is used here.
* **Four labels through sixth, including \(\tau\), and matching \(L\).** This is a later exceptional arrival, after fifth. By §3 the actual \(R\) equals \(\mu(\lambda-y)T_3\) and the fit \(T_3(r)=V_r I(r)\) in degree three is paid at **all six** proper knots. Matching gives the fixed first-two row on \(P\); these three homogeneous rows are the [later fixed pencil](../dirk14-m5-invisible-later-pole-exclusion/README.md), §§1–2. No off-pole head precedes fifth by §4. The same grade-seven input \(C(C-\alpha)\Theta\), where \(\Theta=(C-\tau)(P(c)-v-\gamma h)\) is the true grade-five clean contrast, is zero through \(\alpha\) and through the earliest physical representative of each of the seven off-pole heads. Its actual grade-eight advance has the genuine \(H_8=L_6+L_7\) scalar leak, fixed by its zero at \(\alpha\). To pay the grade-nine commutator, the **numerical** vector \(w_\tau\) obtained by retaining \(w\) only at \(\tau\) belongs to actual \(E_9=\operatorname{Ann}(U_r+qL)\) and has nonzero \(q\)-read. Hence \(E_9=B_9\oplus\mathbb R w_\tau\) numerically. We need not call \(w_\tau\) pure: \(b\odot w_\tau\in U_r\) by the actual class weights and \(bw\in U_r\), so it contributes zero to all weighted moments. Thus for any true \(F_9\) vector, the scalar part in the numerical representation is orthogonal to degrees through four and is anchored at the actual origin. It lies in \(\operatorname{span}(H_8,L_5+L_6)\), exactly what the later grade-nine forward commutator proof uses. Away from \(\tau\) its extra term is zero, so the seven actual head zeros and the clean \(\alpha\) zero give precisely the fixed remainder conditions in that source. Its cubic determinant and quartic gcd exclude this matching early-\(\tau\) placement. This proof does **not** impose \(J[x^2Q_*](\alpha)=0\) or \(D_1=D_0\).
* **Four off-pole labels through sixth, both exceptional classes later.** The zero diagonal, \(Au\) refund, and true first primitive \(J[xQ_*](\alpha)=0\) are valid. Neither the old rank-50 four-head exit nor a new rank-50 shared-root argument is used: both would require the unpaid \(J[x^2Q_*](\alpha)=0\). These cases remain open here. The four-label placement containing \(\tau\) with **nonmatching** \(L\) also remains open; the spectral-pencil proof above needs the matching factor.

## Replay and scope

    python3 -B replay.py
    lean -j1 GradeEight.lean
    sha256sum -c SHA256SUMS

The replay independently verifies (7), reruns byte-pinned authentic degree-at-most-seven leaves, and reruns the 720 later zero-head pencil placements at both split primes. The new module verifies six scalar identities including the single-pole debit and the new lone-pole affine obstruction. The original signed RK chronology is mathematical. No unsupported grade-seven upgrade, polynomial saturation of a moving tableau, or unrestricted stage bound is claimed.
