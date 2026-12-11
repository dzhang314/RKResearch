# The deficient seventh-to-eighth plateau has no one-axis-per-side case

**Theorem.** Under the [deficient \(M_6\) plateau hypotheses and normalized flags](../dirk14-width-twenty-deficient-twelfth-plateau-m6-saturated-live-reduction/README.md), there is no real ordinary twenty-stage order-fourteen lower triangular tableau with compact reverse-core rank \(k=1\) and original forward-core rank \(z=1\). No case with \(z=2\) is claimed. The argument uses the actual twenty-row products, not a compact full-order assumption or the old nineteen-row chronological tally.

## 1. The forced common clock in the original flags

Let \(\eta\) generate the missing relation of \(E_{11}=E_{12}\), \(I\) be its support and \(a\) its common clock. The actual maximal clock-invariant reverse subspace \(U\) of \(M_6=\operatorname{Ann}E_7\) has rank two and is wholly supported on \(I\). The actual forward strip \(D_\infty=\operatorname{Ann}U\) has rank eighteen, is clock invariant and is generated locally by \(1,h,w\). Here \(h=Ac^{\odot2}-c^{\odot3}/3\) is the actual local cubic, a nonzero multiple of a zero/one mask \(H\) at clock \(\sigma\), and \(w\) is the forward head orthogonal to the mask. The true \(F_4\) is spanned by \(h\) and
\[
 u=wL(c),\qquad L(x)=x-a
\]
after scaling, and \(w\) is nonconstant on \(I\). The first two reflected primitive errors vanish, and the actual third \(d=D_3\) has nonzero head coefficient. Thus
\[
 M_3=\mathbb R\eta+\mathbb R d,\qquad
 M_4=\mathbb R\eta+d\mathcal P_1,\qquad
 M_5=\mathbb R\eta+d\mathcal P_2,\qquad
 M_7^0=U\oplus d\mathcal P_4.
\]
With \(b\odot h\in\mathbb R\eta\) and \(b\odot w=\lambda d+\gamma\eta\) as in the same source, \(\lambda=0\) is exactly the zero numerical ordinary-head pool case. Indeed \(d\) has the nonzero numerical pools of \(q\) up to a common nonzero scale, since both added invariant directions kill the clock-local unit. Its pooled moments are zero through degree ten, so at least twelve different numerical clocks have a nonzero \(d\) pool.

Because \(h\odot u\in F_7\) is clock-local, the \(w\mathcal P_4\) coefficient vanishes: there are at least nine numerical head labels and all but one lie away from the mask. Thus \(H\odot u\) is a multiple of \(H\). The orthogonality of \(w\) to the mask at \(\sigma\) makes that multiple zero. This does not discard any row of a mask at the common clock \(a\).

The actual grade \(4+6=10\) cap, and \(d_s=0\), give
\[
 d\odot u=d Q(c)+u_a,\qquad Q\in\mathcal P_4,\quad u_a\in U.
\]
The letter \(u_a\) here denotes a covector correction supported on \(I\), not the forward stage vector \(u\). At the at least ten different \(d\)-pooled clocks other than \(a,\sigma\), a true \(d\)-live row is nonterminal and has value \(u=Q(c)\). Multiply the original terminal equation
\[
 e_s=G(c)+u_s^{\rm core}+wT(c),\quad
 G=xD,\quad D=L_7'/56,\quad u_s^{\rm core}\in\mathbb Rh,\quad \deg T\le4
\]
by \(L(c)\) at those rows. It gives the degree-at-most-eight polynomial identity
\[
                       GL+QT=0.                                      \tag{1}
\]
No value of \(L\) was divided by. Since \(GL\) has degree eight, \(Q,T\) both have degree exactly four. At the whole clock \(a\) the vector \(u\) is literally zero. If \(Q(a)\ne0\), its local equation consequently says that the full localized \(d|_a\) lies in \(U\), including outside \(I\).

## 2. Live ordinary-head pools: the radical forces \(Q(a)=0\)

Assume \(\lambda\ne0\). On the actual eighteen-dimensional space \(D_\infty\), use the symmetric form \(B(f,g)=\sum_i b_i f_i g_i\). The line \(\mathbb Rh\) lies in its radical since \(b\odot h\in\mathbb R\eta\). The whole radical is exactly that line, for the following paid reason. For a pure band vector \(\alpha h+wP(c)\) in the radical, test against the true numerical block indicators in \(D_\infty\). The evaluations are \(P(t)\mu_{bw}(t)\). There are at least twelve nonzero numerical \(bw\) pools, so both the degree-three \(F_6\) and degree-four \(F_7\) polynomials must vanish. The images of \(F_6,F_7\) in the nondegenerate quotient thus have dimensions four and five. They are orthogonal by the original \(6+7=13\) product. They are also both orthogonal to the positive eight-space \(\mathcal P_6(c)+\mathbb R e_s\) by that grade and terminal-zero purity. For this eight-space the exact endpoint weight is \(b_s=\int_0^1G=1/56\), and the ordinary Schur complement is \(1/56-49/56^2=1/448>0\) by the shifted Legendre evaluation kernel on \(\mathcal P_6\). The dimension of the complement of the four-dimensional image of \(F_6\) is therefore at least five, inside a nondegenerate space of dimension at most \(18-1-8=9\). This forces equality, proving the radical claim. This is the low-grade part of the [tight Gram proof](../dirk14-m6-one-one-node-local-constant-gram-clean-exits/README.md), §2; there is no class assumption on the carrier.

If \(Q(a)\ne0\), §1 makes \(d|_a\in U\). The full ordinary weighted head \(b\odot w|_a=\lambda d|_a+\gamma\eta\) is in \(U\); hence the actual localized head \(w|_a\in D_\infty\) lies in the radical of \(B\). It is in \(\mathbb Rh\), and is orthogonal to \(h\) by the Euclidean head gauge (also when \(\sigma=a\)), so it is zero. This contradicts variation of \(w\) on \(I\). Thus \(Q(a)=0\).

Write \(Q=L W_3\). The monic affine \(L\) divides \(Q\) exactly. Equation (1) shows that \(W_3\), up to a nonzero scale, is a cubic divisor of the fixed \(G\). Off the clock \(a\), every physical head row with \(w_i\ne0\) is off the mask: if the mask is there, \(L(\sigma)\ne0\) and \(H\odot u=0\) forces \(w_i=0\) on it. Its literal coordinate indicator belongs to \(D_\infty\), because \(U\) is supported at \(a\). If its ordinary weight were zero that indicator would lie in the radical \(\mathbb Rh\), impossible off the mask. Thus \(b_i w_i\ne0\) and, off \(a\), equals \(\lambda d_i\). The true \(d u\) equation then makes \(u_i=Q(c_i)\) there. At clock \(a\), \(u=Q(a)=0\) on every physical row.

The actual grade-four vector \(Q(c)-u-Q(\sigma)H\) is therefore supported only on true clean rows, meaning rows with \(w=H=0\), and equals \(Q(c)\) there. Indeed the mask is erased by its literal correction and \(H\odot u=0\); all heads off it either have the just-paid equality or are at \(a\). Its scalar model is \(Q\ne0\). Apply the [actual grade-four clean gate](../dirk14-m6-original-low-core-exits/README.md), §3, to \(Q=L W_3\). Its proof uses the literal first proper supported clean row (excluding numeric zero by multiplication by \(C\)), the pure grade-seven commutator, and the two paid scalar primitive tests \(J[xQ](t)=J[x^2Q](t)=0\). The fixed bracket of the three integrals of the cubic divisor \(W_3\) is nonzero (including when \(L\) is a fixed-root factor); the only guard is \(W_3(t)\ne0\), paid by \(Q(t)\ne0\). This excludes the live branch without importing any old stage counts or assuming \(a\) lies in the fixed grid.

## 3. Zero ordinary-head pools: match the actual two-axis prefix

Now \(\lambda=0\), so \(b\odot w,b\odot h\in\mathbb R\eta\). Multiply the true terminal identity by \(b\). The result is \(G(c)b=b_s e_s+\delta\eta\) for some scalar \(\delta\). Hence all nongrid ordinary weights are zero, except possibly at \(a\); if \(a\) is nongrid, its entire localized ordinary source is in \(\mathbb R\eta\). At numeric 1 outside \(a\), only the literal terminal carries ordinary weight. At \(a=1\) the preterminal part has zero numerical pool; it is at inverse clock zero and does not affect the anchored detector below. The ordinary numerical pools on the eight-node grid \(\Lambda=\{0,1\}\cup D^{-1}(0)\) are exactly the fixed positive Lobatto masses, by the original degree-seven scalar cardinals. The other numerical pools are zero, since \(U\) kills the unit nodewise.

At an off-\(a\) row with \(b_i\ne0\), \(H_i=w_i=0\), so \(u_i=0\). The true \(d\odot u\) equation implies \(Q(c_i)d_i=0\). Thus the only possible off-\(a\) nuisance clocks for an ordinary-weighted inverse \(d\) input are among the four roots of \(Q\); restrict the list to actual grid clocks and omit inverse zero. At every other off-\(a\) nonzero inverse ordinary source, coordinate extraction kills the localized \(U\) and \(d\) and reads ordinary weight nonzero.

Work in actual reflected chronology. A clock at \(y_*=1-t_*\ne0\) is a target if a linear functional supported on its actual seen physical prefix kills the restrictions of \(U,d\), but has nonzero read of \(b\). On the forward clock \(a\) match the previously seen ordinary source by a vector of \(U\) when indicated below; no quotient of \(d\) and no raw folding is done. The choices are exhaustive:

* If \(a\notin\Lambda\), its whole ordinary source is a multiple of \(\eta\); if \(a=1\), the anchored input simply kills that whole inverse-zero clock. Either way take the earliest nonzero incoming ordinary source outside the at most four nuisance labels whose inverse clock is nonzero. At an off-\(a\) such row this is a target, and the other case has been matched or erased.
* If \(a\) is fixed, \(a\ne1\), and \(Q(a)=0\), put it among the nuisance labels. It already occupies one of the at most four \(Q\) roots; use the earliest eligible simple off-\(a\) target.
* If \(a\) is fixed, \(a\ne1\), and \(Q(a)\ne0\), §1 says \(d|_a\in U\). The whole \(b|_a\) does not belong to \(U\), because its pooled weight \(\beta_a\) is positive. Its first seen prefix at which \(b|_a\) fails to match \(U\) therefore provides a true target. Pick the earlier of this event and an eligible simple off-\(a\) target. At every preceding observed prefix at \(a\) before its possible failure, a genuine matching vector in \(U\) exists.

There are seven fixed nonzero inverse labels with positive pools, so removing at most four nuisances and even a separately treated \(a\) never prevents finding an eligible label. Inverse numeric 1 is allowed. To run the detector, let \(\mathcal T\) be the at most four fixed nonzero inverse nuisance labels, not including the target \(y_*\), and take
\[
   p(y)=y(y-y_*)\prod_{t\in\mathcal T}(y-t).
\]
The genuine input \(v p(Y)\) is zero through the target prefix everywhere, except possibly a previously matched \(a\)-block. Indeed other eligible sources have not yet appeared, both zero and the target are erased, and the nuisance roots are literal. Subtract \(p(1-a)\) times the earned matching vector of \(U\) at that block if necessary. The entire input is now zero through the true target, so is its actual triangular advance. The scalar primitive error is in \(M_7^0\) by the real degree-six input paired against \(E_6\) and its actual advance in \(E_7\), and the extra compensated advance is also in \(M_7^0\) because \(N U\subset M_7^0\) by \(U\subset M_6\) and \(Ae_s=0\). The local target kills that full error space \(U+d\mathcal P_4\), and reads \(b Jp(Y)\) as a nonzero scalar times \(Jp(y_*)\). Hence \(Jp(y_*)=0\).

The [fixed inverse prefix gate](../dirk14-m6-one-one-nonlocal-zero-bw-reduction/README.md), §§2,5, proves exactly this impossible for all 399 target/nuisance choices among the seven fixed nonzero inverse labels, including numeric 1. Here the old one-axis matching is **not** imported: the matching used the whole actual two-dimensional \(U\), the original \(N U\) allowance and no additional degree. Only the polynomial nonvanishing is reused. It completes the zero-pool branch and hence the stated cell.

## Replay

The two modes pin the immediate saturated/live reduction and the three published mathematical inputs. The fixed primitive arithmetic can also be run independently in its input packet. The small direct replay checks the finite target and nuisance coverage, the Gram rank and degree budgets; the stage arguments above are mathematical, not new Lean declarations.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
