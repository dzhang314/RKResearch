# Marked non-full width-20 DIRK14: only thirteen to fifteen actual quadratic labels remain

**Scoped theorem.** For an original real ordinary lower triangular order-14 tableau with width 20, \(b_s\ne0,\ c_s=1,\ e_6=13,\ e_7=15,\ e_{11}=19\), let \(q\ne0\) generate the genuine \(\operatorname{Ann}E_{11}\). The number \(n\) of distinct actual clocks with some physical \(q_i\ne0\) is at least thirteen and at most fifteen. If \(C(2)\) fails then \(n\le14\). At \(n=15\) in \(C(2)\) there must be exactly fifteen retained \(q\)-dirty raw rows, singleton at all their clocks, exactly four joint-zero ghost axes, and no retained \(b\)-live, \(q\)-clean row. This is a necessary-condition result, not a proof that any width-20 tableau exists or fails globally.

Use the [true terminal flag](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md#3-a-genuine-quadratic-adjoint-generator-when-e_715-but-e_11-is-nonfull), with exact \(M_j^0=q\mathcal P_{j-2}(Y)\), \(2\le j\le7\), where \(Y=1-C\) is the diagonal reflected clock and \(M_j=\operatorname{Ann}E_{13-j}\); for \(j\le6\) here these annihilators are terminal-zero. The original stage data through grade twelve agree with the order-preserving representative whose last column is zero. The [zero-pool projection](../dirk14-width-twenty-marked-rank-six-zero-pool-projection/README.md) excludes \(q\) pooling to zero on every clock. Since \(q\) kills degree-eleven scalar powers by the true \(M_7^0\) band, there are at least thirteen nonzero numerical pools by Vandermonde, hence \(n\ge13\). No sign condition on individual weights is used.

## 1. Terminal zero turns a borderline moment bound into silence

Call a row clean when \(b_i\ne0,\ q_i=0\) and a joint ghost when both vanish. In this section the clean count includes the actual forward terminal, with reflected clock zero. For \(2\le k\le5\) and \(f\in F_k\), the genuine pairings give
\[
                       q\odot f=qR(Y),\qquad
                       \mathbf b\odot f=qT(Y),
                            \quad \deg R\le k,\quad\deg T\le k-2 .
\]
Indeed \(q\) kills the true \(F_kE_{11-k}\subset E_{11}\), and \(q f\) vanishes at the terminal, so the first product is in \(M_{k+2}^0\). The genuine ordinary \(F_kE_{13-k}\) pairing gives the second. Consequently \(\mathbf b\odot R(Y)-qT(Y)\) is supported only on actual clean coordinates. If \(G\) is the monic hull of all their numerical reflected clocks and \(m=\deg G\), then
\(\mathbf b\odot (GR)(Y)=q(GT)(Y)\) pointwise. When \(m+k\le7\), pair this equality with any \(Q(Y)\), \(\deg Q\le6\). The scalar ordinary allowance is \(m+k+6\le13\), and the signed \(q\)-allowance \(m+k-2+6\le11\). Thus \(GR\) is orthogonal to \(\mathcal P_6\), a multiple of \(L_7\); because \(G(0)=0\) and \(L_7(0)\ne0\), it is zero. The two true product identities now give \(q f=b f=0\) pointwise. Such \(F_k\) vectors live on the literal joint-zero coordinate axes, not merely on pooled zero labels.

For a non-\(C(2)\) candidate with \(n\ge15\), at most four nonterminal rows are not dirty, so initially \(m\le5\). The successive applications \(k=2,3,4,5\), using \(f_k\ge k-1\), force one, two, three, then four joint ghosts. Each newly counted ghost lowers the number of available nonterminal clean raw rows, paying the next \(m+k\le7\) test. If \(n>15\), four ghost axes do not fit. If \(n=15\), \(F_5\) is exactly the literal four-axis space and \(f_4=3\). The [original two-debut mask proof](../dirk14-width-twenty-marked-rank-six-zero-pool-projection/README.md#2-the-actual-ghost-count-excludes-eight-and-nine-labels-without-c2) applies unchanged to dimensions four and three: the two true unmasked degree-five primitive reads have rank two, while the actual advance \(AF_4\subset F_5\) makes their rank at most one. Hence \(n\le14\) when \(C(2)\) fails.

## 2. With C(2), fixed proper clean pairs and the same terminal guard

Now \(C(2)\) holds. Its literal first row at zero is an actual anchor for all pure data. The real unit \(F_7=F_6+CF_6\) is terminal-zero (here \(\delta=0\)). For a nonterminal clean row \(i\), its coordinate vector belongs after restriction to \(\bar E_6=\operatorname{Ann}(q\mathcal P_5)\), with original decomposition \(\mathbf e_i=H_i(c)+f_i+\lambda_i\mathbf e_s\), \(f_i\in F_6\). Testing with \(b(1-c)\mathcal P_6(c)\) gives
\(H_i(x)=b_i(1-c_i)K_6^{(1-x)}(c_i,x)\). In particular \(c_i\ne1\): otherwise \(H_i=0\), while the physical \(F_6\) vanishes at that clean row, impossible. Also \(H_i(c_i)=1\) and \(H_i(c_j)=0\) for any other nonterminal clean row, so their clocks are distinct.

If \(i\) is not the first actual row, the original pure zero there forces \(H_i(0)=0\). The degree-six weighted kernel \(K_6^{(1-x)}(x,0)\) is proportional to \(D=L_7'/56\), since it is orthogonal to \(\mathcal P_5\) under \(x(1-x)\). This follows from its ordinary reproducing property at zero for the weight \(1-x\), and it is nonzero since its value at zero is positive. Thus clean clocks belong to the fixed nonterminal Lobatto grid \(\{0\}\cup\{D=0\}\), even though other actual clocks are not assumed on that grid.

The reference quadrature on that seven-node grid for measure \((1-x)dx\) is exact through degree twelve: divide by \(xD\), annihilate the quotient of degree at most five by its orthogonality, and interpolate the remainder. The weights are positive by cardinal squares. It follows \(H_i\) is exactly the degree-six cardinal on that reference mesh, by its stated kernel and \(H_i(c_i)=1\). Therefore \(A_{ji}=JH_i(c_j)\) at every nonterminal clean row \(j\), by the genuine terminal-zero \(F_7=F_6+CF_6\) also vanishing at clean rows and \(A\mathbf e_s=0\). The [fixed proper Lobatto-pair certificate](../dirk14-width-twenty-marked-c2-zero-pool-triple/README.md#1-the-actual-clean-count-is-at-most-two-with-at-most-one-proper-clean-row) checks all thirty ordered distinct proper pairs are nonzero. Physical lower triangularity then permits at most one proper nonterminal clean row, together with the possible single clean origin.

Thus \(m\le3\) including the terminal. The \(k=4\) terminal guard in §1 pays \(F_4\) jointly silent, with \(f_4\ge2\). If \(n\ge16\), at most three nonterminal raw rows are nondirty; the two ghost axes leave at most one weighted clean row besides the terminal. Then \(m\le2\) and the \(k=5\) guard makes \(F_5\) jointly silent. Its dimension at least three contradicts any \(n>16\); at equality the literal three-axis \(F_5\), \(f_4=2\), is impossible by the two-debut rank test. This proves \(n\le15\).

At \(n=15\), if there is one nonterminal clean row, the same \(k=5\) guard gives a literal three-axis \(F_5\), or too few ghost axes, so the case is impossible. If there are two clean rows, their clocks are the origin and one proper grid root, so in reflected coordinates \(G(y)=y(y-1)(y-r)\) includes the terminal zero, reflected origin one and \(r\in(0,1)\). In this case \(F_4\) is exactly the two literal ghost axes and is invariant: there are at most four nondirty retained slots and two are clean. The outgoing grade-four test forces \(f_5\ge4\). For \(k=5\), use the same identity but test only with \(\mathcal P_5\): true degrees are ordinary \(3+5+5=13\) and signed \(3+3+5=11\). Hence \((y-r)R(y)\) is orthogonal to \(\mathcal P_5\) under \(y(1-y)\,dy\). Its degree is at most six, so it is a scalar multiple of \(D\). Thus the linear map \(F_5\to\mathcal P_5,\ f\mapsto R\) has image dimension at most one (the polynomial \(R\) is unique from fifteen dirty labels). Its kernel is jointly silent, and has dimension at least three, impossible in two ghost axes.

There are therefore no nonterminal clean rows at \(n=15\). The \(k=5\) guard forces at least three ghosts. If exactly three, \(F_5\) is again a literal three-axis mask, impossible. This leaves exactly four literal ghosts and fifteen singleton \(q\)-dirty raw rows. Moreover \(f_4=2,\ f_5\in\{3,4\}\): if \(f_4=3\), then \(F_5\) is the full four-axis coordinate mask and the same two-debut contradiction applies. The maximal clock-invariant \(U\subset F_6\) equals these four ghost axes, since the outgoing three-detector cut at grade six gives \(\dim(F_7/U)\ge3\). Those are necessary conditions only; no \(n=15\) or smaller live-label branch is claimed solved.

## Replay

Both standard-library modes check the fixed proper Lobatto primitive products and the terminal contrast/slot budgets independently. This is the stated mathematical reduction with exact arithmetic, not a new native Lean proof.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
