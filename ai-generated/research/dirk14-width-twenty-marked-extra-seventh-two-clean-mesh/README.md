# Marked extra-seventh DIRK14: the dirty head and the two clean columns share one scalar stencil

**Scope.** Take the [remaining real width-20 marked non-\(C(2)\) case](../dirk14-width-twenty-marked-live-nonc2-final-mesh/README.md): \(b_s\ne0,\ c_s=1,\ e_6=13,\ e_7=15,\ e_{11}=19,\delta=1\). There are thirteen singleton \(q\)-dirty rows, four literal joint ghost axes \(K\), and two weighted nonterminal \(q\)-clean rows. The actual pure bands are \(F_5=K+\mathbb Rw,\ F_6=K+w\mathcal P_1(c)\), \(F_7^0=K+w\mathcal P_2(c)\), \(F_7=F_7^0+\mathbb R L_7(c)\). This note determines a common dirty scalar head, its signed and ordinary moment formulas, a true two-clean linear relation, and chronology constraints. It is not a feasibility decision.

Use the actual stage weight alphabet and grade one below tree order. The order-preserving representative from the preceding papers has \(A\mathbf e_s=0\) and genuine terminal-zero \(q\)-bands through \(M_7^0\), with original values through grade twelve unchanged. Write \(a,b\) for the two clean abscissae, \(L=L_7\), \(K_6(x)=K_6^{(1)}(x,1)\) for the ordinary degree-six endpoint kernel, and bars for restriction to the first nineteen coordinates (not a smaller order tableau). The two clean abscissae are distinct and different from one. Choose the true grade-five head \(w\) zero on the four actual masks, possible since all four axes lie in \(F_5\).

## 1. The terminal and clean reconstructions determine the same polynomial

The scalar terminal representation in \(E_7=\mathcal P_6(c)\oplus F_7\) gives
\[
           \mathbf e_s=b_sK_6(c)+f_0+(1-49b_s)L(c),\qquad f_0\in F_7^0 .
\]
Here the scalar \(b_sK_6\) follows by reproducing evaluation at one in the true grade-\((7,6)\) tests, and the other coefficient by the literal terminal value. Both clean rows vanish on \(F_7^0=F_6+CF_6\), so their abscissae are roots of
\[
                              S=K_6+(1/b_s-49)L .
\]
This is their same reference weighted kernel pencil; a root fixes a unique pencil line because the consecutive orthogonal polynomials of weight \((1-x)dx\) have no common root. The simple roots of \(S\) form their reference weighted quadrature. Its degree \(d\) is seven unless \(b_s=1/49\), in which case \(d=6\). Its weighted exactness is through degree \(d+5\), not always twelve (the degree-six case gives eleven). The clean coordinate reconstruction is the scalar cardinal \(H_a=S/[(x-a)S'(a)]\) or \(H_b=S/[(x-b)S'(b)]\) with a true grade-six pure remainder and a possible terminal-coordinate term. When \(d=6\), this still holds because the degree-six kernel at a root of the highest orthogonal polynomial restricts to the degree-five kernel, so the degree-eleven quadrature suffices.

The visible contrast polynomial for \(w\) is unique and, after scaling \(w\), is
\[
                       P=\frac{S}{(x-a)(x-b)} .
\]
Indeed \(q\odot w=qP(c)\) with degree at most five by the genuine \(M_7^0\) band, and the two-clean scalar contrast's hull argument puts \((x-a)(x-b)P\) in the same reference pencil; its two clean roots specify the line. Thus \(w=P(c)\) on every dirty raw row and \(w=0\) on the two clean rows and at the terminal. The ordinary product is \(b w=qT(c)\), \(\deg T\le3\), by the actual \(M_5\) pairing.

## 2. Exact barycentric and weighted moments on thirteen dirty nodes

Let \(V\) be the monic polynomial of the thirteen actual distinct dirty clocks \(\xi\). Their true \(q\)-moments through degree eleven force \(q_\xi=\sigma/V'(\xi)\) for some nonzero real scalar \(\sigma\), by Lagrange interpolation and the one-dimensional Vandermonde kernel. Hence \(b_\xi P(\xi)=\sigma T(\xi)/V'(\xi)\).

Let \(A_P(x)=\sum_{\zeta}\nu_\zeta P(x)/(x-\zeta)\) over the roots \(\zeta\) of \(P\), with their exact reference weights \(\nu_\zeta>0\) for \((1-x)dx\). Define \(B(x)=\sum_\xi b_\xi(1-\xi)V(x)/(x-\xi)\) over dirty rows. The two omitted clean weights are exactly their reference weights (in the weighted rule), by their actual kernel reconstruction; the real terminal weight contributes zero to \((1-c)\)-weighted moments, and the masks have zero ordinary weights. Thus \(B/V\) and \(A_P/P\) have common moments through degree \(d+5\). Their numerator difference \(BP-A_P V\) has degree at most four: the denominator degree is \(13+(d-2)=d+11\), and the decay after the known moments is \(O(x^{-d-7})\). Its values at the thirteen dirty clocks give the exact identity
\[
                            BP-A_P V=\sigma(1-x)T.
\]
In particular if \(d=6\) the leading term of degree four does not vanish: the first missing weighted moment differs by the positive weighted squared norm of the monic degree-six reference polynomial, since its square has degree twelve and is zero on the reference nodes. Thus \(T\) actually has degree three in the degree-six reference case. We do not pretend that the grade-four signed contrast used in the three-clean obstruction automatically follows in this endpoint case.

Every root \(\zeta\) of \(P\) is simple, different from one, and \(A_P(\zeta)=\nu_\zeta P'(\zeta)\ne0\). The last identity shows that among these reference roots, those that occur on the dirty nodes are precisely the zeros of \(T\) there. If \(T\ne0\) there are at most three zero ordinary weights on all thirteen dirty rows, since \(b_\xi=0\) implies \(T(\xi)=0\). If \(T=0\), all the remaining nonterminal ordinary weights are on the reference roots of \(P\).

## 3. The clean axes are proportional modulo the true grade-five space

Write the genuine clean reconstructions as \(\mathbf e_a=H_a(c)+f_a+\lambda_a\mathbf e_s\), and likewise for \(b\), where \(f_a,f_b\in F_6\). On dirty rows, \(f_a=-w(c-b)/S'(a)\) and \(f_b=-w(c-a)/S'(b)\). These are their actual affine head coefficients, because \(w\ne0\) at sufficiently many distinct dirty clocks and \(F_6=K+w\mathcal P_1(c)\). Thus
\[
        S'(a)\mathbf e_a-S'(b)\mathbf e_b
                =(a-b)\big(P(c)-w\big)+k+\lambda\mathbf e_s,\qquad k\in K .
\]
In particular this left side lies in \(E_5+\mathbb R\mathbf e_s\) (where \(w,k\in F_5\)). Every actual \(M_8^0\) covector therefore satisfies
\[
                           S'(a)\eta_a=S'(b)\eta_b .
\]
This is a true one-dimensional relation on the two clean coordinates; it is not an assertion that either coordinate separately kills \(M_8^0\). It also shows the \(L_7(c)\)-coefficients of \(A\mathbf e_a,A\mathbf e_b\) after subtracting their scalar primitives are proportional to \(1/S'(a),1/S'(b)\). For the latter fact, the leading degree-six coefficient of \(H_a\) or \(H_b\) computes the only scalar-primitive contribution to the \(L_7\) line (it is zero if \(d=6\)), and \(A f_a,A f_b\) can contribute there only through the shared leading \(Cw\) term: \(AK,Aw\subset F_6\).

## 4. A physical chronology debt independent of the clean mesh

Every literal ghost axis must occur before the second distinct proper nonzero dirty clock whose \(w\)-value is nonzero. There are such clocks because \(P\) has degree at most five on thirteen singleton dirty labels. If the latest ghost axis occurred later, its actual \(A\)-column would vanish at the two earlier unmasked rows by causality. Since each ghost lies in \(F_5\), its outside column trace is \(w\) times an affine polynomial (true \(AF_5\subset F_6\)), forcing that whole outside trace to vanish. Since this is the latest ghost, lower triangularity leaves only its own diagonal in that column and its ordinary weight is zero. Literal deletion would preserve all other original rooted values and the order, contrary to the [nineteen-stage real exclusion](../dirk14-width-nineteen-original-complete-audit/README.md).

At every clean row \(AK\) vanishes, since \(F_6\) vanishes there. Moreover that row integrates true scalar powers through degree five because every associated primitive discrepancy lies in \(F_6\). Thus before the first actual proper clean clock \(a\) there must be at least two distinct other proper dirty clocks (and at least three if there is no prior unmasked origin). Otherwise take \(p=(x-a)\) times the square of the hull of the earlier distinct eligible proper clocks other than \(a\), and include a factor \(x\) if an earlier unmasked origin is present. It has degree at most five in either forbidden count, kills the earlier non-ghost inputs and the diagonal at \(a\), and ghost inputs cannot contribute to that row. Its integral from 0 to \(a\) is nonzero by constant strict sign away from its finitely many roots, contradiction. These are actual physical requirements, not a numerical ordering claim on arbitrary clocks.

## Replay

Both exact modes verify the polynomial clean-column identity, the distinct-clock barycentric moment dimensions, and the two degree budgets. No stronger stage floor or native Lean theorem is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
