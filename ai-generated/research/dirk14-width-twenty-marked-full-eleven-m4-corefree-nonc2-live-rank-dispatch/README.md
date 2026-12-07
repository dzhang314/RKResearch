# M4-double live non-C(2): rank and clean dispatch through forward rank two

**Scoped theorem.** In an original real ordinary lower-triangular width-twenty order-fourteen tableau in the rank tuple
\[
                  (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
with zero reverse invariant core, live numerical \(q\)-pools and failure of \(C(2)\), every surviving tableau must have forward invariant rank three and two or three actual nonterminal weighted cleans. The visible scalar profile of the fourth space (defined below) has rank at most one. If there are three cleans the degree-seven moving pencil and its fixed latest-clean residual are necessary. In addition, with exactly two literal masks and \(f_4=3\), an original physical zero row exists, so there cannot be three weighted cleans in that subcase.

This proves the complete non-\(C(2)\) live exclusion for every other forward invariant rank and every clean count at most one. It does not yet exclude the remaining rank-three live charts or any nonzero reverse core. No unrestricted lower bound is asserted.

## 1. Common actual spaces and the genuine clean pencil

Use the [M4-double common flag](../dirk14-width-twenty-marked-full-eleven-m4-corefree-low-products-nine-zero-regular-singleton/README.md), §§1–2,5. The terminal data \(b_s\ne0,c_s=1,Ae_s=0\) and original \(e_s\in E_7\setminus E_6\) are paid. Grades are tree order minus one. The true signed bands are
\[
 M_3=\mathbb R d,\quad d=qL(C),\quad0\ne L\in\mathcal P_1,\qquad
 M_j=q\mathcal P_{j-2}(C)\ (4\le j\le6),\quad M_7^0=q\mathcal P_5(C).
\tag{1}
\]
In particular \(q\perp E_9+CE_9+C^2E_9\), giving all scalar moments through degree eleven and at least thirteen distinct nonzero numerical \(q\)-pools by Vandermonde. We do not use \(q\perp E_{10}\) or \(E_{11}\). The true low products are
\[
\begin{array}{ll}
 q\odot f=qR_3(C),\quad b\odot f\in\mathbb R d &(f\in F_3),\\
 d\odot f=qP_5(C),\quad b\odot f=qT_2(C)&(f\in F_4),
\end{array}
\tag{2}
\]
with the indicated polynomial degree caps. In particular \(L(c_i) f_i=P_5(c_i)\) on every physical dirty coordinate \(q_i\ne0\), without division at any possible pole.

Write \(K\) for the literal joint-zero coordinate span (\(b_i=q_i=0\)), \(k=\dim K\), \(m\) for the nonterminal weighted clean count (\(b_i\ne0,q_i=0\)). The actual \(U=U_f\subset F_6\) is the direct sum of \(K\) and all clock-local \(q\)-kernels on ordinary-zero dirty coordinates, by the common flag §1. In particular \(K\subset U\), every \(U\)-vector is pointwise ordinary-zero, and all of its localized \(q\)-pairings vanish. This actual characterization needs neither \(C(2)\) nor a literal origin. Let \(z=\dim U\).

The actual \(G_7=F_6+CF_6\) is terminal-zero of rank seven, \(f_6=6\), \(E_7=\mathcal P_7(\mathbf c)+G_7=E_6+CE_6\). In the two possible true grade-seven allocations, \(F_7=G_7\) or \(F_7=G_7+\mathbb R L_7(\mathbf c)\), write \(\delta=0,1\), respectively. Here \(L_j\) are shifted Legendre polynomials normalized at one. Symmetric one-exit compression of \(C\) on \(F_6\), using the one-dimensional actual exit into \(G_7\), gives
\[
      F_6=U+h\mathcal P_{5-z},\quad G_7=U+h\mathcal P_{6-z},\quad
               F_j\subset U+h\mathcal P_{j-1-z}\quad(j=4,5).
\tag{3}
\]
The lower cap follows by clock advancement to \(F_6\): the head powers through \(5-z\) are independent modulo \(U\), and the next power exits \(F_6\). A negative degree means no moving part. In particular \(z\le5\). This is the same symmetric one-exit argument as in the common flag; it uses \(G_7\), not an extra-scalar allocation of all \(F_7\). The true ordinary product \(b F_6\subset M_6\) makes \(F_6,G_7\), and in particular \(h\), zero on all weighted cleans.

We re-earn the clean pencil in this tuple. A nonterminal weighted clean axis \(e_j\) annihilates \(M_7^0\), so
\[
                    e_j=H_j(\mathbf c)+f_j+\lambda_j e_s,
                  \quad\deg H_j\le6,\quad f_j\in F_6 .
\]
The true scalar pairing with \(b(1-c)\mathcal P_6(c)\) gives
\[
           H_j(x)=b_j(1-c_j)K_6^{[1-x]}(c_j,x),
\]
where \(K_6^{[1-x]}\) is the real degree-six reproducing kernel for the weight \(1-x\) on \([0,1]\). Thus every such clean clock differs from one (otherwise \(H_j=0\)), the clocks are pairwise distinct, and \(H_j(c_i)=\delta_{ij}\) at the cleans by \(F_6\)'s vanishing.

Also \(e_s=H_s(\mathbf c)+u_s\), \(u_s\in G_7\), with \(\deg H_s\le7\). Pairing with \(b\mathcal P_6\) and evaluating at the terminal gives
\[
                  H_s=b_s S,\qquad
           S=K_6(x,1)+(1/b_s-49)L_7(x),
\tag{4}
\]
where \(K_6(x,1)\) is the ordinary (unweighted) endpoint kernel. In fact the Gram pairings determine \(H_s\) modulo the \(L_7\) line, and \(K_6(1,1)=49,\ H_s(1)=1\). Since \(G_7\) vanishes at the cleans, \(S\) vanishes at all their clocks. It has degree six or seven, is nonzero at one, and belongs to the two-dimensional pencil of degrees at most seven orthogonal to \(\mathcal P_5\) under weight \(1-x\). Both \(K_6(x,1)\) and \(L_7\) belong to this pencil, and they have no common root, by consecutive weighted orthogonal-polynomial interlacing. Its nonzero members of degree six or seven have simple roots. For the clean \(j\), the polynomial \((x-c_j)H_j(x)\) lies in that same pencil by the reproducing identity and vanishes at \(c_j\). It is therefore proportional to \(S\), yielding the genuine cardinal
\[
                       H_j(x)=\frac{S(x)}{(x-c_j)S'(c_j)} .
\tag{5}
\]
The denominator is nonzero by this pencil's simple roots (also follows from the exact reproduction and \(H_j(c_j)=1\)).

Applying original \(A\) to the axis representation gives the actual clean-column formula
\[
                        A_{ij}=JH_j(c_i)+\delta\,a_j L_7(c_i)
                                 \quad(i,j\text{ weighted cleans}),
                     \qquad Jp(x)=\int_0^x p(t)\,dt .
\tag{6}
\]
The terminal column is zero, and the original pure part advances into \(F_7\), whose terminal-zero \(G_7\) vanishes at the cleans. These are precisely the reconstruction and actual causal-column assumptions in §3 of the [M3-double non-C(2) proof](../dirk14-width-twenty-marked-full-eleven-m3-corefree-nonc2-complete/README.md) and §2 of its [moving clean-mesh endpoint](../dirk14-width-twenty-marked-live-nonc2-final-mesh/README.md). In particular the exact fixed-kernel ratio computation forbids three clean clocks in the degree-six kernel mesh, the moving-mesh ratio at an actual latest clean with two earlier ones forces its fixed degree-120 residual \(Q(u)=0\), and four cleans would give a repeated root of its squarefree residual. These tests use only (5)–(6) with physical zero upper entries (in the unit allocation set \(a_j=0\)), and therefore transfer here without the different M3-degree products. Thus \(m\le3\), and \(m=3\) necessarily has the degree-seven moving pencil and the exact residual \(Q(u)=0\) at its latest actual clean.

Now the ordinary/signed contrast \(bR_3-qT_1\) from the first line of (2) is supported on the weighted cleans including the terminal. Multiply by their distinct-label hull of degree at most \(m+1\le4\) and pair with \(\mathcal P_6\). The ordinary degree is at most thirteen and the signed degree at most eleven. The resulting scalar polynomial has degree at most seven, is orthogonal to \(\mathcal P_6\), and vanishes at one. Hence it is zero (the only possible line is \(L_7\), nonzero at one). This makes \(R_3=0\), and \(f\) vanishes on both dirties and weighted cleans. Thus \(F_3\subset K\). Failure of \(C(2)\) supplies \(f_3\ge2\), so \(k\ge2\) and \(z\ge2\).

## 2. Forward rank four or five is impossible

We use an elementary invariant-fourth gain valid here without an original origin. If \(F_4\) is invariant, project causally along \(F_4\) (it kills ordinary weights pointwise when contained in \(U\)). At the first two distinct nonzero base-live labels \(a,b\), the scalar family \(x(x-a)(x-b)\mathcal P_1\) has numerical input and actual output zero through the second debut. Its two primitive values are independent by the three-double-root test in degree at most five. By the actual grade-four scalar primitive and \(AF_4\subset F_5\), their error rank is at most \(f_5-f_4\). Thus an invariant \(F_4\subset U\) forces \(f_5\ge f_4+2\).

Suppose \(z=4\). By (3), \(F_4\subset U\) and \(F_5\subset U+h\mathcal P_0\). Since \(3\le f_4\le4,\ 4\le f_5\le5\), the invariant-fourth gain excludes \(f_4=4\); hence \(f_4=3\). If \(f_5=4\), then \(F_4\) is noninvariant by the same gain, so \(F_5=F_4+CF_4=U\). If \(f_5=5\), equality in the degree cap gives \(F_5=U+h\). In either case \(U\subset F_5\) genuinely.

Project along \(U\) with earliest clock-local pivots, projection \(\pi\), coordinate insertion \(E\), omitted part \(Q_*=I-E\pi\), numerical matrix \(T=\pi AE\), base \(\beta=\pi\mathbf1\), and head \(g=\pi h\). All original scalar moments transfer to \(bE,\beta\). The true local \(E_7\) trace is full: a nonzero annihilator at one fibre in \(M_6=q\mathcal P_4\) would vanish at all the other at least twelve dirty labels. After projection the local trace is spanned by \(\beta,g\); each zero base has nonzero head, and two base-live peers at a shared clock have unequal heads after normalizing all nonzero bases to one. There are at least five distinct nonzero base-live labels, by scalar square-integral positivity. Because \(U\subset F_5\), the genuine laws are exactly (5) of the [non-C(2) zero-pool completion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-nonc2-zero-complete/README.md):
\[
 \begin{aligned}
 T(\beta p)-\beta Jp&\in g\mathcal P_1&&(\deg p\le5),\\
 T(\beta p)-\beta Jp&\in g\mathcal P_2+\delta\,\mathbb R\beta L_7
                                           &&(\deg p\le6),\\
 Tg,\ T(Cg)&\in g\mathcal P_2+\delta\,\mathbb R\beta L_7 .
 \end{aligned}
\tag{7}
\]
That proof's §3 uses only these true projected laws, retained quadrature and local trace. Its rank-three family \(V_3\mathcal P_2\) forces a base-live clock zero before the third distinct nonzero debut; rank-two family \(xV_3\mathcal P_1\) forces no earlier extra or repeat and zero head there. The actual row is zero by scalar Vandermonde on its at most two earlier proper rows; hence all degree-six and marked primitive coefficients on the extra \(L_7\) scalar line vanish there. Moving this actual numerical zero row to first preserves causality. This pays the full-affine obstruction in that proof, with no requirement on the numerical \(q\)-pools. Thus \(z=4\) is impossible.

Suppose \(z=5\). The cap gives \(F_5\subset U\), with codimension at most one. Project along \(U\) as just described. Choose the first three distinct nonzero base-live labels and their hull \(V_3\). If no base-live zero occurs before their third debut, take the three-dimensional degree-five family \(V_3\mathcal P_2\), and require the actual omitted scalar part \(Q_*p(\mathbf c)\) to belong to \(F_5\); this is at most one linear cut. The remaining at least two independent inputs vanish throughout the prefix, and their primitive evaluations have rank at least two by the single-origin/three-double-root test in degree at most six. Their grade-six primitive errors are in the one-dimensional head line of \(F_6/U\), by the paid cut, contradiction.

If a base-live zero is in that prefix, instead take the three-dimensional degree-six family \(x V_3\mathcal P_2\), now with full refund by \(U\subset F_6\). All inputs and outputs vanish on the prefix. The three primitive evaluations have rank three by four distinct double roots in degree at most seven. The projected \(F_7\) error space has dimension at most two if \(\delta=0\), and at most three if \(\delta=1\), namely \(g\mathcal P_1+\delta\mathbb R\beta L_7\). In the latter case every error vanishes at the actual base-live zero; this is a nonzero evaluation functional on the ambient error space because \(\beta L_7(0)\ne0\). Thus the possible error rank is at most two in either case, contradiction. This handles all rank-five subcases without assuming a literal invariant mask projection.

Consequently \(2\le z\le3\).

## 3. At most one clean is impossible, even at rank three

Define more generally an admissible scalar profile \(P_5\) to be one coming from some actual pure \(f\in F_5\) with
\[
                         d\odot f=qP_5(C),\qquad b\odot f=qT_2(C),
                                      \quad \deg P_5\le5,\ \deg T_2\le2 .
\tag{8}
\]
This includes every \(F_4\) vector by (2). Its contrast \(bP_5-qL T_2\) is supported on weighted cleans and terminal. If \(m\le1\), multiply by their distinct-label hull of degree at most two and pair with \(\mathcal P_6\). The degree budgets are exactly ordinary thirteen and signed eleven, and the resulting polynomial orthogonal to \(\mathcal P_6\), of degree at most seven and zero at one, is zero. Thus \(P_5=0\).

Moreover for **any** admissible profile (8), if \(P_5=0\), then \(f\in U\). Indeed it vanishes on dirties off the possible single pole of \(L\), and at weighted cleans by its ordinary product. On at least twelve other dirty labels \(T_2=0\) follows from that product, so \(T_2\) is identically zero. The actual \(q\cdot f=0\) by \(q\perp E_9\) gives the local \(q\)-sum zero at the only possible dirty pole. The exact local characterization of \(U\) puts \(f\) in it. This holds with or without an actual pole and without any division at the root of \(L\).

With \(m\le1\), in particular \(F_4\subset U\). Since \(f_4\ge3,z\le3\), we have \(z=3,F_4=U\) invariant. The outgoing gain from §2 makes \(f_5=5\); the cap (3) gives \(F_5=U+h\mathcal P_1\). Thus the true \(h,Ch\) belong to \(F_5\), and \(F_6=F_5+CF_5\), \(E_6=E_5+CE_5\). For \(e\in E_5\), each \(h\odot e,(Ch)\odot e\) belongs to \(E_{10}\) by the true product grades. Since \(d\in M_3=\operatorname{Ann}E_{10}\), it follows that \(d\odot h\) annihilates \(E_5+CE_5=E_6\), and is terminal-zero, hence belongs to \(M_7^0=q\mathcal P_5\). Also \(bh,b(Ch)\in M_5=q\mathcal P_3\) and \(b(Ch)=C(bh)\) force \(bh\in q\mathcal P_2\) by comparing degree at thirteen or more dirty labels. These earn (8) for \(h\) itself. Its now-zero profile would put \(h\in U\), contrary to the genuine moving strip. This excludes every \(m\le1\).

## 4. Two or three clean clocks: at most one admissible scalar profile

For \(m=2\), with clean clocks \(a,b\), let
\[
                                  P=\frac{S}{(x-a)(x-b)}.
\]
The numerator is the actual fixed pencil (4), divisible by the displayed literal two factors. For every (8), multiply the clean-supported contrast by \((1-x)(x-a)(x-b)\), compare ordinary and signed moments on \(\mathcal P_5\). The ordinary degree is at most thirteen, signed at most eleven. Thus \((x-a)(x-b)P_5\) belongs to the two-dimensional degree-seven pencil orthogonal under \((1-x)dx\) to \(\mathcal P_5\). Because it has root \(a\), and consecutive orthogonal polynomials do not share a root, that pencil subspace is one-dimensional, spanned by \(S\). Hence \(P_5\) is proportional to \(P\), with degree four or five according to the actual pencil. By linearity the space of admissible scalar profiles has rank at most one.

For \(m=3\), write the actual clean clocks \(a,b,u\) in physical order (so \(u\) is the latest). The paid moving mesh has \(\deg S=7,\ Q(u)=0\) from §1. Define \(P=S/[(x-a)(x-b)(x-u)]\) of degree four. The clean contrast with the four-factor hull including \((1-x)\), tested against \(\mathcal P_4\), uses the same degrees thirteen and eleven, so
\[
                       (x-a)(x-b)(x-u)P_5
\]
is orthogonal to \(\mathcal P_4\) under \((1-x)dx\), and has degree at most eight. Divide this polynomial by \(S\); the quotient has degree at most one, and product of such a quotient with \(S\) is orthogonal to \(\mathcal P_4\) under this weight. The remainder therefore belongs to the span of the two weighted monic orthogonal polynomials \(O_5,O_6\) of degrees five and six. It vanishes at \(a,b,u\). A nonzero such remainder has at most one common root with \(S\): write \(S\) proportional to \(O_7+\lambda O_6\), and use the three-term recurrence \(O_7=(x-\alpha)O_6-\gamma O_5,\ \gamma>0\). At a root of \(S\), \(O_6\ne0\) by consecutive coprimality, and \(O_5/O_6=(x-\alpha+\lambda)/\gamma\). A nonzero linear combination of \(O_5,O_6\) then has at most one such root. The remainder is zero, giving \(P_5=P A_1\) for some affine \(A_1\).

We rule out every nonzero such profile with \(P_5(1)=0\). Since \(P(1)\ne0\) by (4) and distinct nonterminal cleans, it has \(P_5\) a nonzero multiple of \((1-x)P\). In reverse chronological coordinates write \(Y=I-C\), \(N\) for reversed transpose, \(v\) for reversed \(b\). The actual reversed contrast \(\theta=v\widehat P_5(Y)-d\,\widehat T_2(Y)\) (hats substitute \(x=1-y\)) has true grade five: its scalar degree is five, and its signed component is \(d\) times a degree-at-most-two clock polynomial, hence genuinely in \(M_5^0\) by the actual \(M_3\to M_5\) clock advances. We have already paid \(d=qL\) and its true grade-three membership. This use of the special reflected factor is essential; no arbitrary cubic multiplier of \(q\) is asserted to be in \(M_5\).

The contrast is supported only on cleans and terminal, with zero terminal value by the choice \(P_5(1)=0\). Its first nonzero reverse input is at the actual latest clean \(u\), because \(P(u)\ne0\) by simple roots, \(1-u\ne0\), and \(b_u\ne0\). The true reverse scalar and marked advances through grade seven yield
\[
                 (YN-NY-N^2)\theta\in M_7^0,
                         \qquad N\theta-v J\widehat P_5(Y)\in M_6^0
\]
by expanding the real scalar primitives and \(xJ-Jx=J^2\), as in the [weighted primitive endpoint](../dirk14-width-twenty-marked-live-nonc2-final-mesh/README.md), §2. Both error spaces have zero value at that physical clean by (1). At its first-current pivot the first equality forces minus its actual diagonal square times the nonzero contrast input to be zero. Its diagonal is zero; then its actual primitive output is zero and the second equality gives
\[
                              \int_u^1(1-x)P(x)\,dx=0.
\tag{9}
\]
This is exactly the fixed weighted primitive obstruction proved in that endpoint given the moving mesh \(Q(u)=0\): \(P\) is proportional to its \(B_u(x)/[(x-a)(x-b)]\), with \(B_u\) its degree-six cardinal numerator. Its two exact finite-field resultant implementations, degree and p-integral lifting guards rule out (9) at every actual earlier pair of distinct clean roots. These polynomial facts are independent of the rank tuple or original product caps. Our true grade-five input has paid the same causal primitive hypothesis without multiplying an already degree-five scalar by \(Y\).

Therefore no nonzero profile can vanish at one. Since all admissible scalar profiles lie in \(P\mathcal P_1\), of rank two, the linear subspace of actual profiles has rank at most one (evaluation at one is injective). This finishes the rank-one visible-profile restriction for either two or three cleans.

## 5. Forward rank two is impossible

Suppose \(z=2\). Since \(F_3\subset K\subset U\) and \(f_3\ge2\), all three are equal to the same literal two-axis space. In particular every projection along \(U=K\) is a principal literal deletion, with scalar bases one and no zero-base residual. The zero-profile kernel of \(F_4\) is contained in \(U\) by §3, and its profile rank is at most one by §4. Since \(f_4\ge3\), this gives
\[
                           f_4=3,\quad F_4=U+\mathbb R f,
                       \qquad \pi f=gR(C),\quad0\ne R\in\mathcal P_1.
\tag{10}
\]
The true \(f,Cf\in F_5\) give two independent projected moving marks.

If \(f_5=5\), (3) gives \(F_5=U+h\mathcal P_2\), with \(h,Ch,C^2h\) all genuine grade five, and \(F_6=F_5+CF_5,\ E_6=E_5+CE_5\). For both \(h\) and \(Ch\) the grade-ten products with \(E_5\), and with its one clock shift using their next true grade-five marks, give the signed product in \(M_7^0=q\mathcal P_5\), exactly as in §3. Their ordinary products lie in \(q\mathcal P_2\) by comparing each with its next grade-five clocked product in \(M_5=q\mathcal P_3\). Thus both are admissible in (8). The scalar profile of \(h\) is nonzero by the zero-profile test, and that of \(Ch\) is \(xP_5\), by pointwise clock multiplication and uniqueness of a degree-at-most-five polynomial on at least thirteen dirty labels. These two are linearly independent, contrary to the rank-one admissible profile restriction. Hence \(f_5=4\) (and \(U\subset F_5\) still).

We next earn an original physical zero row, without assuming \(C(2)\). We record the argument slightly more generally: it holds whenever \(F_3=K\) is the literal rank-two axis space and \(f_4=3\), even if there is an additional nonliteral component of \(U\). Project only by principal deletion of \(K\), with retained \(T\), all bases one. The projected \(F_4\) is a line, write it \(\mathbb R\phi\) with nonzero vector \(\phi\). All scalar primitive errors \(Tp-Jp\) through degree three lie in that line, because \(AK\subset F_4\) and the actual degree-three primitives advance into \(F_4\).

Let \(t_1,t_2\) be the first two distinct nonzero retained labels, with hull \(V_2\). They exist by ordinary quadrature, preserved by the literal ordinary-zero masks. With no clock zero in their prefix the degree-three family \(V_2\mathcal P_1\) would have two independent primitive values at these two clocks (origin root and two nonzero double roots in degree at most four). Its actual inputs and outputs vanish on the prefix, which requires rank at most one in the line \(\mathbb R\phi\). Thus a clock zero occurs before the second distinct nonzero debut.

Use \(p=xV_2\), whose actual input and output are zero throughout the same prefix. Its two primitive values are not both zero, by the double-root count. Thus \(-Jp=\alpha\phi\) there for a fixed \(\alpha\ne0\). It forces \(\phi=0\) at every zero-clock row of the prefix, and makes \(\phi\) equal at every pair of rows at \(t_1\).

Consider the earliest retained zero row. If some retained rows precede it, all have the same nonzero clock \(t_1\). They cannot contain a repeated label. To see this without an assumption on nonliteral \(U\), all these rows have the same \(\phi\)-value; the actual degree-three primitive law on constant one gives equal row sums of \(T\) there. Also \(Ae_j\in F_4\) for every literal mask \(e_j\in K=F_3\), so the rows have equal actual coefficients into **each** mask axis. Since causality allows no contribution from later retained rows, induction on the true rooted weights makes their entries equal for every rooted tree: the leaf is constant; extension applies the same mask taps plus the same sum of retained taps to the common retained weight of the smaller tree; rooted sum is entrywise multiplication. Thus their entire \(E_7\) trace cannot separate repeated physical rows. This contradicts its full local trace from \(M_6=q\mathcal P_4\), established above. Hence at most one retained row (at \(t_1\)) precedes this earliest zero.

At that actual zero row \(\phi=0\), so its numerical scalar primitive is exact through degree three, with output zero at zero. Vandermonde on its at most one earlier nonzero label and itself (already degrees zero and one suffice) forces its entire row in \(T\) to vanish. Its actual original taps into **all** deleted literal masks also vanish because \(Ae_j\in F_4\) and \(\phi=0\) there. Thus its row in the original physical \(A\) is zero. We have proved this stronger original fact, not only a numerical zero after projection.

Any original zero row can be moved to first by simultaneous stage permutation preserving lower triangularity: its whole row is zero and its column has no earlier taps by causality. All actual rooted weights and their ranks simply permute, as do \(b,C,q,U,K\). The actual terminal remains last (clock one differs from this zero). All pure grades vanish at this actual zero row. In particular \(\delta=1\) is impossible, because then \(L_7(\mathbf c)\in F_7\) would evaluate to \(-1\) there. The first original row is now zero and the actual terminal data persist.

We re-earn the consequences of this literal origin used in the [rank-two full-refund completion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-full-refund-complete/README.md), even though the original \(C(2)\) still fails. The terminal scalar profile \(H_s\) from (4) vanishes at the literal origin and equals one at terminal. It is orthogonal to \(\mathcal P_5\) under \(1-x\), so factoring its origin root and using the positive \(x(1-x)\)-Gram gives
\[
                 H_s=xD,\quad D=L_7'/56,\qquad
                           e_s=xD(\mathbf c)+u+hS_4(C)
\]
with \(u\in U,\deg S_4\le4\). The fixed proper-clean cardinal at \(r\) is proportional to \(xD/(x-r)\), and by \(\delta=0\) its actual clean-column primitive at any earlier proper clean \(v\) is exactly its scalar primitive. The ordered proper-root guard of the [rank-two regular clean restriction](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-two-fifth-rank-three-regular-clean-five-seven/README.md) proves \(J[xD/(x-r)](v)\ne0\) at every other proper \(D\)-root. Thus there are at most two actual nonterminal cleans, at most one proper and the other necessarily the literal origin if two. This proves in particular the additional three-clean exclusion in the theorem whenever \(F_3=K\) and \(f_4=3\), regardless of \(z\).

For the present rank-two bank, the actual \(F_6=U+h\mathcal P_3,\ F_7=U+h\mathcal P_4\) hold, and (10) gives the true mark plane \(R\mathcal P_1\subset\mathcal P_2\) in \(F_5/U\). This is now a full grade-five refund. Its actual causal numerical laws are exactly those in §1 of the rank-two full-refund proof:
\[
\begin{aligned}
 T p-Jp&\in g\mathcal P_3\quad(\deg p\le5),&
 T p-Jp&\in g\mathcal P_4\quad(\deg p\le6),\\
 T(g R\mathcal P_1)&\subset g\mathcal P_3,&
 T(g\mathcal P_3)&\subset g\mathcal P_4 .
\end{aligned}
\]
All omitted corrections are paid by \(U\subset F_5\). The literal first zero and terminal are retained, with unit bases and zero heads; each live numerical dirty pool has an actual base-live retained representative because only literal masks are deleted. The local retained trace is full and spanned by the unit and \(g\). There are **no** zero-base residuals in this rank, so the special missing common-root condition for such a residual in §2 of that proof is unnecessary.

The terminal relation above gives exactly its fixed card \(gR_4=xD\) on retained nonterminal dirties, \(\deg R_4\le4\), and the proper clean card as just proved. Multiplying the terminal relation by \(C-I\) reduces scalar degree eight into \(\mathcal P_7+U+h\mathcal P_5\), because the leading coefficient of \((x-1)xD\) is nonzero. The true unit step \(E_8=E_7+CE_7\) gives that exact strip. Consequently the scalar part of a pure grade-eight vector in it is orthogonal to \(\mathcal P_5\) by the real degree-thirteen pairing and zero at the literal origin, so it is a multiple of \(S_0=L_6+L_7\). Thus the numerical pure grade-eight containment is \(g\mathcal P_5+\mathbb RS_0\), exactly as in the pinned chronological proof, with its nonzero \(S_0\) at every actual proper repeat.

All true numerical, local head, origin, terminal, grade-eight and proper-card hypotheses of the rank-two full-refund completion have therefore been earned independently of \(C(2)\). Its exact first-five/matching/extra-position chronological obstruction applies, with the chosen genuine two-dimensional mark plane from (10). It uses only those laws, the actual local trace and cardinals, and the real square-integral pure pairing (unchanged by our literal stage permutation and original pure spaces). The resulting contradiction finishes rank two.

The remaining non-\(C(2)\) live cases are precisely within rank three and two or three weighted nonterminal cleans, with the scalar profile and additional origin/clean constraints above. They are not asserted to exist.

## Replay and scope

The new deductions are exact physical and numerical grade, polynomial, pairing and causal arguments; no duplicate numerical solution or arithmetic implementation is added. We pin the actual common flag, the full-refund rank-two proof, fixed proper root arithmetic, the general non-C(2) origin repair, and clean-mesh arithmetic endpoints. No Lean-native whole-tableau or unrestricted lower-bound improvement is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
