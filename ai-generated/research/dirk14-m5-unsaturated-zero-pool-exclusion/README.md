# Real DIRK14 width 19 M₅: the unsaturated fifth with zero-pooled reverse head is impossible

**Scoped result.** Use the real ordinary width-19 order-14, literal terminal-one C(2), full-\(E_{11}\) \(M_5\) chart of the [rank ledger](../dirk14-width-nineteen-full-eleven-dispatch/README.md), with its true endpoints, \(e_s\in E_7\), \(Ae_s=0\), \(D_1=D_2=0\), and \((\dim E_7,\ldots,\dim E_{11})=(14,15,17,18,19)\). Let \(U_r,U_f\) be the actual clock-invariant reverse and forward cores, of dimensions \(k=1,z=2\), and let \(q\) be the chosen head orthogonal to \(U_r\) on every numerical clock block. If \(f_5=\dim F_5=3\), some numerical-clock pool of \(q\) must be nonzero. This is a branch exclusion, not an unrestricted improvement to the 19–21 interval.

First we identify the unsaturated **true** forward bands, regardless of the pools. Then we derive the exact signed class count from the zero-pool assumption. Only then do we use the fixed earlier chronological scalar gate. In particular, neither \(U_f\subset F_5\) nor \(w\in F_5\) is assumed. The proof does not use any purported numerical \(E_9\) equality at real \(M_5\).

## 1. The actual grade-five band

Write \(C=\operatorname{diag}(c)\), \(F_j\) for the genuine zero-model stage vectors, and \(\mathcal P_j\) for scalar polynomials of degree at most \(j\). The [unchanged reverse/forward bands](../dirk14-m5-reverse-core-zero-pools/README.md) give \(F_3\subset U_f\), \(F_4\subset U_f+\mathbb Rw\), \(F_5\subset U_f+w\mathcal P_1(c)\), \(F_6=U_f\oplus w\mathcal P_2(c)\), and \(F_7=U_f\oplus w\mathcal P_3(c)\). The canonical head \(w\) is orthogonal to \(U_f\) in each numerical clock block. At least eight distinct clock labels support \(w\) by the true numerical closure
\[
 B_\infty=\operatorname{Ann}U_r=\mathcal P_7(c)\oplus U_f\oplus w\mathcal P_7(c).
\]
The bounds \(2\le f_4<f_5\) give \(f_4=2\).

Here is the exact two-debut step ruling out \(F_4=U_f\). If equal, cancel \(U_f\) using earliest echelon pivots independently within each clock block. With \(\pi\) the resulting quotient, \(E\) zero insertion at the pivots, and \(Q=I-E\pi\), the operator \(N=\pi AE\) is lower triangular in the retained order. This follows by arranging each echelon basis vector to vanish before its leading pivot and at the other deleted pivots. The cancellation commutes with scalar clock evaluations, so \(\pi p(c)=\beta p(c)\) for \(\beta=\pi\mathbf1\). Scalar ordinary moments still pass through \(\pi\) since \(b^\top Q=0\). There are at least two distinct nonzero labels with \(\beta\ne0\): otherwise the squared hull of those labels and 0 gives a positive exact integral but a zero quadrature (degree at most four). Use their two earliest distinct debuts \(a,b\). For \(p=x(x-a)(x-b)T\), \(T\in\mathcal P_1\), the entire input \(\beta p(c)\) is zero up to and including the second debut. Both the actual primitive discrepancy \(A p(c)-(Jp)(c)\) and the correction \(AQp(c)\) are in \(F_5\); \(Jp(x)=\int_0^x p\). Thus the two rescaled debut values of \(Jp\) are in the projection of \(\pi F_5\), whose dimension would be one. But the map from \(T\) to those values is injective: if both vanish, \(Jp\) has double roots at \(0,a,b\), despite degree at most five. This is a contradiction.

The true cubic \(h=Ac^2-c^3/3\) is nonzero and belongs to \(U_f\). Since \(h,Ch\) belong to \(F_4\), \(h\) has one numerical clock \(\sigma\); otherwise these two vectors span \(U_f=F_4\). The first original nonzero clock is \(\sigma\ne0\): C(2) forces the diagonal there to be \(\sigma/2\) and the actual \(h\)-value to be \(\sigma^3/6\). Before the next distinct nonzero clock \(a\), the same \(h\)-value is forced at every earlier row at \(\sigma\), because \(c^2=\sigma c\) on its whole causal prefix. At \(a\), \(h=0\), so the sum \(T\) of its actual taps to earlier \(\sigma\) rows satisfies \(\sigma(\sigma-a)T=-a^3/6\), by subtracting \(a\) times the true \(Ac\) row from the \(Ac^2\) row. Consequently \(v=Ah\) is nonzero there. It is independent of \(h\), and cannot be in \(U_f\) since \(F_4\ne U_f\). Rescale the canonical numerical \(w\) so that \(v=w+u_v\), with \(u_v\in U_f\). Independence of \(w,Cw\) modulo \(U_f\) now gives the exact bands
\[
 F_4=\operatorname{span}(h,v),\quad
 F_5=\mathbb Rh\oplus v\mathcal P_1(c),\quad
 F_6=U_f\oplus v\mathcal P_2(c),\quad
 F_7=U_f\oplus v\mathcal P_3(c).
\]
In particular the extra forward core is **not** in \(F_5\) modulo the line of \(h\). Concretely \(F_5\cap U_f=\mathbb Rh\).

## 2. Zero pools force two literal masks and eighteen classes

Assume all numeric \(q\) pools vanish. The [sharp zero-pool reduction](../dirk14-m5-reverse-core-zero-pools/README.md) gives
\[
 e_s=G(c)+u_s,\qquad u_s\in U_f,\quad
 G=xD,\quad D=L_7'/56=[1,-27,225,-825,1485,-1287,429]_{\rm asc}.
\]
The pooled \(b\)-rule is the fixed positive Lobatto rule on \(0,1\) and the six simple interior roots of \(D\). At any raw \(q\)-active label its \(qw\) pool is nonzero; there are at least eight such labels. As \(G\) has only seven roots, choose an active label \(\tau\notin G^{-1}(0)\). The indicator \(I\) of its full nonterminal block belongs to \(U_f\), by localizing the terminal equation by clock and dividing by \(-G(\tau)\). If \(\tau=1\), \(I\) excludes the literal terminal (where \(u_s=0\)); all members of \(U_f\) and \(w\) vanish at both literal endpoints.

The new low-grade refund is
\[
                    h^2\in U_f,\qquad hv\in U_f .
\]
Indeed both are supported at the one clock \(\sigma\), with true pure grades six and seven, respectively. The degree-two and degree-three head bands give no head term in a localized vector: by local orthogonality its head polynomial must vanish at every other actual head label. These are genuine products, not a low-grade assignment to \(hw\). If \(\sigma\ne\tau\), then \(h,I\) span \(U_f\), \(hI=0\), and multiplication by \(h\) preserves \(U_f\) by the paid square. If \(\sigma=\tau\) and \(h,I\) are independent, the same follows from \(hI=h\) and the square. If \(h\) is proportional to \(I\), multiplication by \(I\) is the projection onto this clock on \(U_f\), even at 1 since all core vectors vanish at the literal terminal. In all cases
\[
   hw=hv-hu_v\in U_f,\qquad hw\perp U_f
\]
by symmetry of the coordinate multiplier by \(h\). Therefore \(hw=0\).

If \(\sigma\ne\tau\), \(h^2\) is now a multiple of \(h\), so \(h=\mu H\) for a genuine literal indicator \(H\) and \(\mu\ne0\); take \(K=I\). If \(\sigma=\tau\), \(h\) cannot be proportional to \(I\) since \(w\) is active there. Thus \(h^2=\alpha h+\delta I\), giving at most two observed amplitudes on the nonterminal block. There is a zero amplitude since \(hw=0\) and there is an active \(w\)-entry. One amplitude is nonzero, since \(h\ne0\). Hence again \(h=\mu H\); now take \(K=I-H\). In either case \(H,K\) are disjoint actual masks spanning \(U_f\), \(w\) vanishes on \(H\), and \(K\) is at \(\tau\) with nonzero \(w\). The restriction of \(q\) to \(H\) annihilates \(B_\infty\): its sum there is \(q(H)=0\) and the mask is one clock with \(w=0\) and \(U_f\) constant. Thus \(q|_H\in U_r\), and pairing with \(q\perp U_r\) gives \(q_i=0\) on \(H\).

Nonterminal rows at any non-\(G\) label belong to the masks by the literal terminal equation. Thus \(w\) can use only the seven \(G\)-roots and \(\tau\), and every raw active \(q\)-label is one of these with nonzero \(qw\) pool. All eight are necessary. The true pure square \(v^2\in F_8\) vanishes at the endpoints and therefore
\[
                         v^2=u_2+wP(c),\qquad \deg P\le4 .
\]
In the actual \(E_8\) band its scalar term in \(\mathcal P_7\) can only be a multiple of \(L_6+L_7\): the moments through degree five vanish and the term vanishes at the literal origin. The terminal value eliminates it. At each \(G\)-root \(r\), outside \(H\) the square says \(w^2=wP(r)\); the two actual unmasked values must be \(0\) and \(P(r)\ne0\), since a single amplitude would give zero \(qw\) pool there. At \(K\), \(v=w+\gamma\) for a scalar \(\gamma\) and \(u_2\) is constant. Its square gives a monic quadratic for \(w\); nonzero \(qw\) and zero \(q\)-pool force exactly two observed values. They are nonzero and of opposite signs since \(w\perp K\) (their multiplicities need not agree).

Thus there are precisely fourteen unmasked classes at the seven \(G\)-roots, two actual amplitude classes on \(K\), one class \(H\), and the separate literal terminal. Orthogonality has not merged any rows. The generators of \(B_\infty\) are constant on each such class. Since \(B_\infty\) has dimension eighteen, it is exactly their class-constant algebra. There is one excess physical copy in these eighteen classes. In particular, \(U_r\) consists of rows with zero sum on each actual class. The two \(q\)-class sums on \(K\) are nonzero and opposite, and so are those on the clean/head classes at each \(G\)-root (including the **clean origin**).

For any localized core \(u\in U_f\), \(b\odot u\in U_r\): the product belongs to the true \(M_6\) and localization kills its degree-\(\le3\) head polynomial on the other at least seven raw \(q\) labels. In particular \(bH,bK\in U_r\). Moreover \(bv\in M_4\) by the true grade-four vector \(v\), so \(bw=bv-bu_v\in U_r+q\mathcal P_1\). Write its affine coefficient \(B\). On a class with head value \(w_i\) and actual signed sum \(W_i\) of \(q\), summing the equation gives \(\bar b_i w_i=W_i B(c_i)\). A \(K\)-class has \(\bar b_i=0\), \(W_i\ne0\), giving \(B(\tau)=0\). The clean origin has \(w_i=0\), \(W_i\ne0\), giving \(B(0)=0\). Since \(\tau\ne0\), \(B=0\). Hence the ordinary **class** weights are zero on \(H,K\) and all fixed head classes, and are the eight positive Lobatto weights on the clean classes. This says nothing about the sign of any individual physical weight on a duplicate.

Also \(Kv\) is true \(F_{10}\), of grades \(6+4\), and belongs to the class algebra. Its \(q\)-read is \((qw)_{\rm pool}(\tau)\ne0\). The true \(d=u+\delta q\in M_3\) kills \(E_{10}\), with \(u\in U_r\) killing \(Kv\). Thus \(\delta=0\). In particular \(E_{10}=\operatorname{Ann}d=B_\infty\) in this fork. Neither this equality nor a putative \(F_9\) pole is needed for the exclusion below.

## 3. True transfer of the fifth-debut obstruction

Cancel only the line \(\mathbb Rh\) at its earliest nonzero pivot, retaining all other physical coordinates in order. Write \(\pi,E,Q_0=I-E\pi,N=\pi AE,\beta=\pi\mathbf1\) for this new quotient. Here \(Q_0 f\) is the pivot entry of \(f\) times \(H\). Thus \(\beta=0\) precisely on the retained \(H\) rows, and \(1\) elsewhere; also \(\pi v=0\) on \(H\) since \(v\) is constant on that class. The true projected pure spaces are
\[
            \pi F_4=\mathbb Rr,\qquad \pi F_5=r\mathcal P_1,\qquad
            \pi F_6=r\mathcal P_2+\mathbb R\pi K ,
\]
where \(r\) is a nonzero scalar multiple of \(\pi v\). For actual polynomial inputs of degrees three to five the compensation to the primitive is \(-\pi A Q_0 p(c)\in\mathbb Rr\). The commutator \(K_N=XN-NX-N^2\) on the projected scalar input differs from the projected original one by
\[
   \pi(-CAQ_0+AQ_0C+AQ_0A+A^2Q_0-AQ_0AQ_0)p(c),
\]
which has pure grade at most five because \(Q_0\) lands in the true grade-three line. Thus the projected commutator on degrees three and four lies in \(\pi F_5\) and \(\pi F_6\), respectively; the exact polynomial identity is \(xJ-Jx=J^2\). Also \(Nr\in\pi F_5\) by actual \(Av\) and its line-projection correction.

These are the precise low identities used by the [third-debut calculation](../dirk14-m4-rank-three-fifth-ingress/README.md), independently of the \(M_4\) assumptions in that source. In its clock units \(x=c/\sigma\), the genuine \(F_2=0,\ F_3=\mathbb Rh\) discrepancies on \(x,x^2\) give \(N(\beta x)=\beta x^2/2-r\) and \(N(\beta x^2)=\beta x^3/3-r\), for \(N\) divided by \(\sigma\) and \(r=\pi Ah/(\sigma h_{\rm pivot})\). The first different proper clock then gives \(r_a=a^3/[6(a-1)]\) and an \(x^3\) primitive correction \(a(a-3)r/2\). At the second different proper clock \(b\), the correction for \(p_3=x(x-a)(x-b)\) is \((a-1)(a/2-b)r\), nonzero by the second row's genuine primitive. Both first head values are nonzero: if \(b=2a\) the second head would vanish, then \(Nr\) at \(b\) kills all earlier proper taps, and the two scalar primitives would demand diagonals \(b/2\) and \(b/3\). The anchored powers force every earlier active repeat to have the same normalized head and every would-be earlier active zero to be silent (first use \(x^2-a x\), then \(p_3\)). This accounts for the physical prefix, including \(H\), without a row-deletion assertion for the full tableau. The affine commutator on \(p_3\) vanishes at those first two heads, so is identically zero. At the third distinct proper debut the input \(p_3\) first becomes nonzero, and the commutator is minus the squared diagonal times that input. The diagonal is genuinely zero in the quotient. Evaluating \(Jp_3,xJp_3,J[xp_3]\) at the first three then gives the fixed determinant of the cited calculation, and after restoring actual clock units their distinct nonzero clocks \(a,b,c_*\) satisfy
\[
                    c_*(a^2+b^2-4ab)+ab(a+b)=0.
\]
Only this homogeneous relation is restored; no ordering of the real clock values by magnitude is used.

The other nonzero retained scalar-base labels are among \(\tau,1\) and the six fixed proper \(D\)-roots. A distinct non-\(G\) label other than \(\tau\) is represented only by \(H\), excluded from the scalar base, or by the literal terminal 1. In the case \(\tau=1\) all retained nonzero labels would lie on the fixed grid. The 105 fixed triples (allowing 1) all fail the third law, so \(\tau\ne1\) and exactly one of the first three labels is \(\xi=\tau\). The other two, \(p,q_*\), are interior \(D\)-roots: there are six interior clean labels in the true scalar base before the literal terminal. Since \(K\) is exactly all the retained scalar-base copies at \(\xi\), the exact low bank is
\[
             \pi F_5=r\mathcal P_1,\qquad
             \pi F_6=r\mathcal P_2+\mathbb R(\beta\mathbf1_\xi).
\]
This deduction does not assume that \(K\in F_5\).

For real chronology, consider the first actual proper interior clean row. Its true scalar primitives through degree six equal \(J\) since \(F_7\) vanishes there. The total tap to each true mask vanishes, by \(A U_f\subset F_7\). No non-\(G\) rows contribute to these sums; the literal terminal is strictly later (and \(Ae_s=0\)). Hence its taps pooled on the seven \(G\)-labels are the actual integrals to that row's clock of the degree-six \(G\)-cardinals. The [fixed clean replay](../dirk14-m4-zero-pool-clean-chronology/README.md), §4, checks all of these nonzero for distinct proper donor/receiver \(D\)-roots. Each of the other five interior roots must therefore have an earlier **unmasked** row, which is necessarily dirty by first-clean chronology. Thus the first three distinct proper debuts are all before any proper clean row, and the fourth and fifth distinct proper debuts \(d_*,e\) exist, are dirty interior \(D\)-roots and differ from each other and \(p,q_*\). All copies before the next debut are retained in the following linear identities.

For explicit comparison with the [fixed fifth-debut exclusion](../dirk14-m4-rank-three-zero-pool-fifth-exclusion/README.md), set \(p_4=p_3(x-c_*)\), \(p_5=p_4(x-d_*)\), \(U=Jp_3,V=Jp_4,T=Jp_5\) in the actual units. Rescale \(r\) so \(N(\beta p_3)=\beta U-r\). The exact \(p_4\)-primitive is \(\beta V+rL_4\), \(L_4\) affine; on the three earlier debuts \(r=U\) and \(L_4=-V/U\). The fixed clean replay checks \(U,V\) on these three and \(L_4(0)\) nonzero, so \(p_4\) excludes an active-zero interruption and unequal earlier repeats before \(d_*\). Put \(y=r_{d_*}\ne0\) and \(\alpha=(V(d_*)+yL_4(d_*))/p_4(d_*)\), its literal quotient diagonal. The actual \(p_3\) commutator through this row requires
\[
 (d_*-c_*-\alpha)(U(d_*)-y)-\alpha p_4(d_*)=0.
\]
The \(p_4\) commutator in the true \(\pi F_6\) band has head factor \(\kappa(x-p)(x-q_*)\), fixed by its zeros at \(p,q_*\) and the actual fourth value \(-\alpha^2p_4(d_*)\); the other term is localized only at \(\xi\). The \(p_5\) primitive is \(\beta T+rL_5+\eta\beta\mathbf1_\xi\) with \(L_5\) quadratic, fixed by its vanishing on the actual three points \(p,q_*,d_*\). At all allowed real fourth values \(y\), the exact norms show \(L_5(0)L_5(\xi)\ne0\). Thus there is no active zero and no unequal \(\xi\)-repeat before \(e\); at every other repeated interior label there is just one dirty unmasked state (the first clean is later). An \(H\)-row or other silent row has zero values on these anchored inputs and their first advances.

At \(e\) the \(p_5\)-primitive computes the literal quotient diagonal from \(z=r_e\); the \(p_4\)-primitive computes the total earlier tap to the actual dirty \(d_*\)-class. Its same-class copies may be grouped for these reads only: both inputs and first advances agree. Consequently the two genuine \(p_3,p_4\) commutators at \(e\) give exactly the two quadratics displayed in §3 of the fixed fifth-debut exclusion, with \(c=c_*,d=d_*,W=T\) there. They have no common root by its 1800-case norm of the Sylvester determinant, including the zero-diagonal case. This contradiction uses only actual primitives through degree five, commutators through degree four, the exact \(\pi F_5,\pi F_6\), and the scalar causal availability through grade seven. It does not import an \(M_4\) rank or identify \(E_9\) with an \(M_4\) band.

## Exact replay and scope

    python3 -B replay.py
    lean -j1 UnsaturatedZeroPool.lean
    sha256sum -c SHA256SUMS

The new standard-library replay independently checks the 105 fixed third-law triples at both split rational prime places, and reruns three byte-pinned sibling scalar leaves. The products are symmetric in the six \(D\)-roots and nonzero modulo both primes; \(429\) is a unit and the split roots are distinct. The fourth/fifth script uses the exact coefficient-field norms described in its source (150 third, 600 fourth and 1800 fifth placements), not a modular substitution for an unknown real tableau. The new module checks the mask/mixed product, the two-amplitude and affine-detection algebra, cubic visibility, class count, and homogeneous third-law conversion. The actual RK rank arguments and the transfer of the checked scalar gate are mathematical proofs, not a claimed kernel proof of the full branch. Nonzero pooled \(q\) at \(f_5=3\), other rank shapes, and the unrestricted width-19 bound are not decided here.
