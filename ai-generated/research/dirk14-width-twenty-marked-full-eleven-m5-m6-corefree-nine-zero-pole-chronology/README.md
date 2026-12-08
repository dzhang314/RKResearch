# M5/M6-double width twenty: exact nine-zero-pool reduction to one physical mask and the actual late pole

**Scope.** Consider an original real ordinary lower triangular twenty-stage order-fourteen tableau with rank sequence
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11})
    \in\{(13,15,16,18,19,20),(13,15,17,18,19,20)\}.
\]
Suppose its maximal reverse invariant core is zero and every numerical \(q\)-pool of the true escaping reverse head is zero. There are eight or nine actual dirty numerical labels. If there are nine, **\(C(2)\) is necessary**; there must be exactly nine physical dirty pairs plus one literal joint-zero ghost and the literal terminal. The reverse cubic has a genuine simple affine pole \(\rho\), one of exactly two ordinary-zero pairs. The actual forward rank-fourth space consists of the literal ghost and the indicator of that pole pair, and the fifth rank is four.

In the \(M_5\)-double placement, the actual third pure space is the literal ghost alone. In physical order the first nonzero exterior stage is a pole row, the first later nonzero exterior clock different from the pole is \(2\rho\), and this latter stage has to precede the second pole row. The pole must provide an actual extra grade-nine pure direction. In the \(M_6\)-double placement the corresponding extra numerical direction occurs in grade eight, with a separately paid pure case stated below. These are reductions of the nine-label cell, not its complete exclusion; the eight-label and live-pool charts remain separate.

## 1. The true common high bands and the nine-label census

Use the [actual remaining reverse ingress](../dirk14-width-twenty-marked-full-eleven-m5-m6-reverse-ingress/README.md). Return to forward indexing and write \(C=\operatorname{diag}(\mathbf c)\). The nonzero last weight, literal terminal \(c_s=1,\ Ae_s=0\), \(e_s\in E_7\setminus E_6\), and exact original two leading reflected defects are earned. Grades are rooted order minus one. With reverse core zero, the true spaces satisfy
\[
\begin{gathered}
              M_6=q\mathcal P_4,\qquad M_7^0=q\mathcal P_5,\qquad
              M_3=\mathbb R d,\quad d=qL,\quad 0\ne L\in\mathcal P_1,\\
              M_4=d\mathcal P_1,\\
 M_5=q\mathcal P_3\quad(M_5\text{ double}),\qquad
 M_5=d\mathcal P_2\quad(M_6\text{ double}).
\end{gathered}
\tag{1}
\]
Polynomial spaces multiply coordinatewise after evaluation at the original clocks. In particular \(q_s=0\). A dirty row means a raw coordinate with \(q_i\ne0\); an ordinary weighted clean means \(q_i=0,\ b_i\ne0\); \(K\) is the span of the literal joint-zero axes \(q_i=b_i=0\). A numerical dirty label has at least one dirty row; it is not defined by a nonzero signed pool.

The causal projection of §1 of the [marked zero-pool rank proof](../dirk14-width-twenty-marked-rank-six-zero-pool-projection/README.md) applies to the genuine \(M_6=q\mathcal P_4,\ M_7^0=q\mathcal P_5\) of (1). Explicitly let \(W\) be the span of the actual clock-localizations of \(q\), of dimension \(n\) for \(n\) dirty labels. Every localization sums to zero. Causal projection along these localized vectors in the reversed chronology preserves scalar summation moments and annihilates \(M_6,M_7^0\). Its scalar primitive error through degree six is solely the correction from the omitted advance \(NW\), where \(N\) is the reversed transpose. This correction has rank at most \(n-5\) because \(N M_6\subset M_7^0\). The three-debut degree-six detector makes its rank at least three, so \(n\ge8\). At most nineteen nonterminal rows are available, and each zero-pooled dirty label uses at least two different dirty rows. Hence \(n\le9\).

Throughout the rest suppose \(n=9\). There is at most one nondirty nonterminal coordinate. At least seven distinct numerical labels different from one have nonzero ordinary pooled mass, by the positive \((1-x)\)-weighted squared-hull test: otherwise a squared hull of degree at most twelve vanishes at every contributing label different from one and has positive integral against \(1-x\) with degree at most thirteen. Therefore at least six distinct dirty labels have nonzero ordinary mass contributed by their dirty rows.

For any actual \(f\in F_4\), the genuine graded products give
\[
                    d\odot f=qP_5(C),\qquad
                    b\odot f\in M_4=qL\mathcal P_1,
                         \qquad \deg P_5\le5 .
\tag{2}
\]
The first is the actual grade-four input against \(d\in\operatorname{Ann}E_{10}\), so it annihilates \(E_6\) and is terminal-zero, hence lies in the actual \(M_7^0\). For the second use the ordinary graded order pairing. On each dirty row \(L(c_i)f_i=P_5(c_i)\); no division at a possible root of \(L\) occurs. At a nondirty weighted clean, the actual \(bf\) vanishes by (2); hence \(f_i=0\). Pooling \(bf\) at a dirty clock \(x\) gives zero because the \(q\)-pool is zero. Multiplying this equality by \(L(x)\) gives
\[
                    P_5(x)\sum_{i:\,c_i=x,\ q_i\ne0} b_i=0 .
\]
At least six distinct such mass labels force \(P_5=0\) identically. Thus \(f\) vanishes on all dirty rows off a possible affine root of \(L\), and its actual \(b\)-product is zero everywhere. Its \(q\)-pairing is zero because \(q\perp E_7\), so the retained dirty part on that one clock annihilates its actual local \(q\).

If \(L\) were constant, \(F_4\subset K\) would contradict \(f_4\ge2\) and \(\dim K\le1\). Thus \(L\) is genuinely affine with root \(\rho\) and
\[
                F_4\subset K+\{u:\operatorname{supp}u
                        \subset\{i:c_i=\rho,\ q_i\ne0,\ b_i=0\},
                                      \ q^{\mathsf T}u=0\}.
\tag{3}
\]
Every dirty label has at least two rows. If the sole extra nonterminal coordinate is nondirty, every dirty label is exactly a pair, so the second summand of (3) has dimension at most one. If there is no nondirty nonterminal coordinate, there are eight pairs and one triple and the second summand has dimension at most two. Consequently \(f_4\le2\). If \(C(2)\) failed the genuine nonzero quadratic defect and strict pure growth would imply \(f_3\ge2,\ f_4\ge3\), contradiction. This proves \(C(2)\).

The first actual nonzero clock has a nonzero cubic defect \(\chi=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\) (its value is \(c_i^3/6\) by \(C(2)\)), and \(F_3=\mathbb R\chi\). Now \(f_4=2\) and equality in (3) leaves only:

* one literal ghost, nine dirties paired across the nine labels, and both dirty rows at \(\rho\) individually ordinary-zero; \(F_4=K+\mathbb R I_\rho\), where \(I_\rho\) is the indicator of that pair;
* no literal ghost and a triple at \(\rho\), all three of its ordinary weights zero; \(F_4\) is the full two-dimensional \(q\)-kernel on that triple.

The possibility of one nondirty weighted clean instead of a ghost has only one pure dimension in (3), so is excluded. The count is physical and includes any nonterminal coordinate sharing clock one with the terminal.

## 2. Exclude the triple by its actual first exterior

In the triple case \(\chi\) is supported on the triple. Its localized \(q\)-moments on \(1,\chi,\chi^2\) are all zero; the last two are genuine because \(\chi\in F_3,\ \chi^2\in F_6\) and \(q\perp E_7\). All three raw \(q\)-entries are nonzero. If the three values of \(\chi\) were distinct, the three-by-three Vandermonde would force all three \(q\)-entries zero. If exactly two values occurred, the two-value Vandermonde would give zero \(q\)-mass on each value class, impossible for the singleton class. Hence \(\chi=\mu I_\rho\) for a nonzero constant \(\mu\).

The first nonzero physical clock must be on that triple, hence \(\rho\ne0\). There is a subsequent first nonzero physical clock \(t\ne\rho\) by scalar quadrature. Before it, all nonzero clocks are \(\rho\) and its own current clock is \(t\). Let \(T\) be the aggregate tap into the earlier triple members and \(\delta\) its diagonal. Here \(\chi_i=0\), and the exact \(C(2)\) and cubic relations give
\[
             T\rho+\delta t=t^2/2,\qquad
             T\rho^2+\delta t^2=t^3/3.
\]
Thus \(T\rho(\rho-t)=-t^3/6\), in particular \(T\ne0\). The actual \((A\chi)_i=\mu T\ne0\) at that exterior, whereas \(A\chi\in F_4\) and all of \(F_4\) is supported on the triple. This contradiction excludes the triple in both double placements.

Only the first pair/ghost configuration survives.

## 3. The actual forward invariant rank is three and the fifth has a genuine pole escape

The real forward bands supplied by the common terminal and rank argument of the [adjacent M4 low-product proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-low-products-nine-zero-regular-singleton/README.md) depend at grades six and seven only on \(e_6=13,e_7=15\), \(C(2)\) and the actual terminal mark. We give the high clock closures directly, without its special lower \(M_4\) identity.

The true \(F_6\) is terminal-zero by the grade-\((6,7)\) pairing, \(f_6=6\), and the original literal zero row under \(C(2)\) makes the scalar overlap at grade seven zero, so \(f_7=7\). Three primitive detectors at grade six exclude invariant \(F_6\), and the same three-detector argument on a single omitted-component cut excludes invariant \(F_7\), as in the reverse argument of the actual remaining ingress. Thus \(F_7=F_6+CF_6\); if \(U\subset F_6\) is its maximal clock-invariant part, \(z=\dim U\), genuine one-exit compression and backward clock comparison give
\[
                     1\le z\le4,\qquad
        F_6=U+h\mathcal P_{5-z},\quad F_7=U+h\mathcal P_{6-z},
        \quad F_j\subset U+h\mathcal P_{j-1-z}\quad(j\le6).
\tag{4}
\]
Here \(h\) is orthogonal to \(U\) separately on every clock. The bound \(z\le4\) is the same three-detector bound \(7-z\ge3\) on projection along \(U\); \(z\ge1\) follows because the already-proved invariant \(F_4=K+\mathbb R I_\rho\) lies in \(F_6\).

For a clock-local terminal-zero column \(u\),
\[
                      u\in U\iff b\odot u=0,\quad q^{\mathsf T}u=0 .
\tag{5}
\]
Indeed for \(u\in U\) its ordinary product is clock-local in \(M_6=q\mathcal P_4\) and must be zero by the eight other supported numerical \(q\)-labels. Conversely such a column annihilates \(M_7^0=q\mathcal P_5\), so lies in \(E_6+\mathbb R e_s\). Write it as \(p(\mathbf c)+f+a e_s\), \(\deg p\le6,\ f\in F_6\). Pair against \(b(1-c)p(c)\) using the genuine grade thirteen budget: the actual \(bu=0\), the pure \(f\), and the terminal term give \(\int_0^1(1-x)p(x)^2\,dx=0\), hence \(p=0\). Its terminal zero then gives \(a=0\), proving membership in \(F_6\), and localization gives (5). In particular every literal joint-zero axis belongs to \(U\).

The true anchored terminal identity is
\[
                     e_s=G(\mathbf c)+u_s+hS(C),\qquad
      G=xD,\quad D=L_7'/56,\quad u_s\in U,\quad\deg S\le6-z,
\tag{6}
\]
by the genuine endpoint values zero and one and the positive \(x(1-x)\)-weighted scalar test, as in the adjacent proof. Let \(B_{7+j}=\sum_{a=0}^j C^a E_7\) denote a numerical clock closure, not an asserted higher rooted grade space. Since \(\operatorname{Ann}E_7=q\mathcal P_4\), comparing degrees of clock multiples on the nine supported labels gives
\[
                  \operatorname{Ann}B_{7+j}=q\mathcal P_{4-j}
                                    \quad(0\le j\le5).
\]
On the column side \((C-I)e_s=0\) in (6) reduces scalar degree eight, so by induction
\[
                  B_{7+j}=\mathcal P_7(\mathbf c)+U+
                                       h\mathcal P_{6-z+j}.
\]
At \(j=5\) this is all \(\mathbb R^{20}\); its displayed maximum dimension is \(8+z+(12-z)=20\), so the head coefficients through degree \(11-z\) are independent. Thus at least \(12-z\) numerical labels carry a nonzero actual head. By (5) a head-live row must be dirty: if \(q_i=0\), the true \(bh\in M_6\) gives \(b_i=0\); then its axis belongs to \(U\) and \(h_i=0\). The terminal is already head-zero. The nine dirty labels hence force \(z\ge3\).

There are seven distinct ordinary-contributing labels different from the terminal by the earlier squared-hull test. All such mass arises on dirty pairs (the literal ghost has weight zero). Each such pair has at least one nonzero raw ordinary entry and can contribute no local direction of \(U\) by (5). At most two pairs contribute; each contributes at most its one all-ordinary-zero indicator. Including the literal ghost gives \(z\le3\). Therefore \(z=3\), with exactly two individually ordinary-zero dirty pairs at distinct clocks \(\rho,\sigma\), and
\[
   U=K+\mathbb RI_\rho+\mathbb RI_\sigma,\quad
        F_6=U+h\mathcal P_2,\quad F_7=U+h\mathcal P_3,\quad
        F_5\subset U+h\mathcal P_1 .
\tag{7}
\]
The actual local signed pairing \([qh]_x=\sum_{c_i=x}q_i h_i\) is nonzero at **every** dirty label. If it were zero, the nonzero localized \(q\)-row would annihilate the local trace of \(E_7=\mathcal P_7+U+h\mathcal P_3\), since its numerical unit pool and each localized \(U\)-pairing vanish. It would belong to \(M_6=q\mathcal P_4\), which has no nonzero localized member on nine labels. In particular this guards both \(\rho,\sigma\). Pairing (6) with the localized \(q\)-row at each dirty label also gives \(S=0\). Thus the original ordinary mass is supported at exactly the eight fixed Lobatto labels (including the terminal); the pointwise statement away from these labels follows from (5) applied to \(e_s-G(c)\in U\). No positive raw weight assumption is used for a pair.

Since the actual rank-two \(F_4=K+\mathbb RI_\rho\) is invariant, its outgoing two-detector argument forces \(f_5\ge4\). If \(f_5=5\), then (7) is equality and both \(I_\sigma,h\) are true grade-five vectors. But \(d=qL\perp E_{10}\) annihilates their actual product, giving \(L(\sigma)[qh]_\sigma=0\), impossible. Thus \(f_5=4\).

If \(U\subset F_5\), the one-dimensional moving fifth component has coefficient \(R\in\mathcal P_1\setminus0\). The true \(I_\sigma f\) product for \(f=u+hR(C)\in F_5\) similarly forces \(R(\sigma)=0\), so \(R\) is proportional to \(x-\sigma\). If \(U\not\subset F_5\), its intersection with \(U\) is precisely \(F_4\), and the moving projection of \(F_5\) is the full two-dimensional \(h\mathcal P_1\). In either case some genuine \(f\in F_5\) has \(R(\rho)\ne0\). Therefore the vector
\[
                 w_\rho=I_\rho\odot f\in F_9,\qquad
                 q^{\mathsf T}w_\rho=R(\rho)[qh]_\rho\ne0
\tag{8}
\]
is a genuine pure grade-nine pole escape. This does not rely on the missing \(q\perp E_9\).

In the \(M_5\) double, \(q\perp E_8\) by (1). In fact \(E_8=B_8\) and the true \(E_9=B_9+\mathbb Rw_\rho\) because \(B_9\) has dimension seventeen, \(q\perp B_9\), and \(e_9=18\). Write \(\chi\in F_3\) as a combination of the literal ghost and \(I_\rho\). If its pole component were nonzero then the actual grade-eight product \(\chi\odot f\) would have nonzero \(q\)-pairing by (8), contrary to \(q\perp E_8\). It follows that \(F_3=K\) in this placement.

In the \(M_6\) double, \(M_5=qL\mathcal P_2\) vanishes identically on the pole pair, so the actual numerical \(E_8=\operatorname{Ann}M_5\) contains every coordinate vector supported there. Since \(q\perp B_8\), (8) yields \(E_8=B_8+\mathbb Rw_\rho\) by dimension. If the genuine \(\chi\) has nonzero \(I_\rho\)-component, the same actual product \(\chi\odot f\in F_8\), with its ghost component cleared by the genuine \(K\subset F_4\), proves \(w_\rho\in F_8\). If \(\chi\in K\) only the numerical grade-eight inclusion is asserted, not an unpaid pure grade-eight attribution.

## 4. The actual physical first and second pole in the M5 double (also whenever F3 is the literal ghost)

Assume \(F_3=K\), a true singleton ghost. Write \(a\) for its clock and \(\chi=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3=\mu e_g\), where \(g\) is that ghost row. By the first nonzero-clock defect preceding (3), \(a\ne0\) and \(\mu\ne0\). The first nonzero exterior clock \(x\) outside that one row exists by quadrature. Until it the only nonzero clock is the actual ghost. If \(x=a\), \(C(2)\) and the true zero cubic at this exterior give incompatible diagonal-plus-tap totals from \(c\) and \(c^2\). Otherwise the ghost tap \(t_g\) satisfies \(t_g a(a-x)=-x^3/6\), hence is nonzero. Since \(A\chi\in F_4=K+\mathbb RI_\rho\), the exterior has to be a pole row: \(x=\rho\ne0,\rho\ne a\).

Let \(t\) be the first nonzero exterior clock different from \(\rho\). Its ghost tap is zero since \(A\chi\) vanishes there. Its true quadratic, cubic, and quartic scalar primitive identities are exact: the lower cubic and the pure fourth deviation \(A\mathbf c^{\odot3}-\mathbf c^{\odot4}/4\) vanish at every nonmask, nonpole row. All preceding other nonzero clocks equal \(\rho\). Let \(T\) be the total tap into preceding pole rows, \(\delta\) the diagonal. The three exact equations are
\[
               T\rho+\delta t=t^2/2,\quad
               T\rho^2+\delta t^2=t^3/3,\quad
               T\rho^3+\delta t^3=t^4/4 .
\]
On these two nodes the cubic input is \((\rho+t)c^2-\rho t c\), so the last implies \(t^3(t-2\rho)=0\). Thus \(t=2\rho\) and the actual first exterior with this distinct clock has diagonal \(t/6\).

Finally suppose the second pole row also occurred before this first distinct exterior. Through that second pole row the only nonzero labels are \(a,\rho\), and the ghost is the sole row at label \(a\) up to this point. The actual first and second pole rows have the same aggregate taps to the ghost and to pole rows (including their own diagonals): the two linear equations from \(C(2)\) and the zero cubic there determine those sums uniquely because \(a,\rho\) are distinct and nonzero. Their row sums are likewise identical, so their total taps to zero-clock predecessors agree. Every vector of actual \(E_4\) has equal values on zero-clock rows and equal values on both pole rows, because \(E_4=\mathcal P_4+F_4\) and \(F_4=K+\mathbb RI_\rho\); any zero-clock vector contribution from \(F_4\) is zero since \(a,\rho\ne0\). Consequently the two actual row evaluations of \(Av\) agree for every \(v\in E_4\). Every Butcher weight of grade at most five is a product of such child contributions \(A\boldsymbol\Phi_u(A)\) with inputs in \(E_4\). Hence all \(E_5\) values would agree on the two pole rows. Their opposite nonzero \(q\)-weights would then force \(q^{\mathsf T}(I_\rho f)=0\) for every \(f\in F_5\), contrary to (8).

The second pole must therefore occur strictly after the actual first distinct nonzero exterior at \(2\rho\). This conclusion allows interposed zero-clock rows and does not replace a physical tap by a numerical pooled weight.

## Replay and remaining scope

The direct pins provide the actual reverse bands, three-detector projection, and adjacent high-grade forward compression. No higher ordinary unit gain is borrowed from the adjacent M4 placement. All new conclusions are mathematical rank, signed-product, and physical chronology deductions; no new arithmetic search or whole-tableau Lean verification is claimed. The remaining literal-ghost nine-pair pole case has not yet been excluded.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
