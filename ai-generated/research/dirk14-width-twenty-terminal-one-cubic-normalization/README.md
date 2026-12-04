# Real width-20 DIRK14: terminal-one normalization excludes the rank-sixteen incoming edge

**Scope.** For any real 20-stage ordinary lower triangular method of order 14 with \(b_s\ne0\), the genuine ordinary rank \(e_7\) is at most fifteen. If \(e_6=14\), the original last abscissa is different from one, so the [nonterminal five-ghost mesh reduction](../dirk14-width-twenty-tight-quadratic-five-ghost-mesh/README.md) covers the entire tight \(e_6=14\) case. The genuinely terminal-one cases can be normalized to have both leading reflected defects zero, preserving all ranks through \(E_{12}\) and the actual order. No exclusion at width 20 is claimed.

Use grade \(j\) equal to tree order minus one, the genuine pure/numerical spaces \(F_j,E_j\), the diagonal clock \(C=\operatorname{diag}(\mathbf c)\), and the reflected clock \(Y=I-C\). Write \(D_j=A^{\mathsf T}(Y^{j-1}\mathbf b)-Y^j\mathbf b/j\), with these formulas displayed in forward indices. The [original rank ingress](../dirk14-width-twenty-original-terminal-rank-ingress/README.md) paid \(e_6\le14,\ 14\le e_7\le16\), and the real \(e_7=f_7+8-\delta\), where \(\delta\in\{0,1\}\), with \(\delta=1\) forcing \(L_7(c)\in F_7\). That initial rank cap at \(e_7=16\) is sharpened below.

## 1. The terminal-one tableau admits two corrections preserving original low data

Assume \(c_s=1\). Apply the last-row \(D_1\) correction from the rank ingress. It preserves every original rooted stage input through grade thirteen, gives \(D_1=0\), and makes the entire last column zero. The actual abscissae and all output weights stay unchanged. Work in this first representative. Let \(r\) be the largest actual index with \(b_r y_r\ne0\), \(y_i=1-c_i\); it exists from the first scalar moment and \(r<s\). Triangularity and the definition of \(D_2\) imply \(D_2\) is supported only on column indices at most \(r\).

Adapt the [two-row adjoint correction](../dirk13-real-seventeen-terminal-must-miss-one/README.md) to the true order-14 grades. Set
\[
           w\coloneqq-\frac{\mathbf e_r}{b_r y_r}
                         +\frac{\mathbf e_s}{b_s y_r},
                       \qquad A''\coloneqq A+wD_2^{\mathsf T}.
\]
It is lower triangular by the actual support of \(D_2\). The clock stays unchanged because \(D_2\) kills \(E_{11}\), in particular \(\mathbf1\). The two exact scalar products \(\mathbf b^{\mathsf T}w=0\), \((Y\mathbf b)^{\mathsf T}w=-1\) give \(D_1''=D_2''=0\). Its last column remains zero.

Every genuine rooted stage input through grade twelve is unchanged, inductively: each new use of \(A''\) receives a true input of grade at most eleven, killed by \(D_2\). At grade thirteen, a changed application to a grade-twelve input contributes only a multiple of \(w\); all lower applications and products of strictly lower-grade inputs have not changed. A rooted product with a grade-zero factor just multiplies by \(\mathbf1\). Consequently every grade-thirteen elementary weight is unchanged by \(\mathbf b^{\mathsf T}w=0\), and the new tableau has the same full order-14 conditions. This does **not** require that the original \(D_2\) vanished, or claim pointwise rooted agreement at grade thirteen for the second correction.

In particular the two corrections preserve all genuine \(E_j,F_j\) through grade twelve, all coordinate marks in them, and all actual \(M_j=\operatorname{Ann}E_{13-j}\) for \(j\ge1\). All needed statements about low ranks/marks therefore apply to the original.

## 2. The minimal cubic obstruction pays one more terminal rank

With the two leading defects zero and the literal first reversed row/clock zero, let \(M_j^0\) denote the true \(M_j\) restricted to covectors zero at the forward terminal. All scalar reflected defects and the genuine \(N,Y\) advances preserve that endpoint zero. The [width-independent saturated terminal-zero cubic obstruction](../dirk14-width-nineteen-full-eleven-forces-marked-c2/README.md#1-a-genuinely-saturated-terminal-zero-cubic-flag-is-impossible-at-any-size) applies to this representative. In detail its inputs are \(D_1=D_2=0\), the actual first reverse zero row and clock with nonzero \(b_s\), genuine \(N,Y\) advances through the four true ranks \(M_3^0,\ldots,M_6^0\), and exact scalar moments through degree twelve. Its nonstalling cubic gives the four minimal ranks \(1,2,3,4\) if \(\dim M_6^0\le4\); the published proper-support and clock-local cubic tests contradict that possibility. It uses the old physical width only to derive its premises, all of which hold here independently. Hence
\[
                               \dim M_6^0\ge5.
\]

For \(c_s=1\), \(e_7=16\) would give \(\dim M_6=20-16=4\), impossible. At \(e_7=15\), \(M_6\) has dimension five and is therefore entirely terminal-zero, paying the actual mark \(\mathbf e_s\in E_7\). For \(c_s\ne1\), the earlier nonterminal rank step already gave \(e_7\le15\). Thus the universal cap is **\(e_7\le15\)**.

If \(e_6=14\) and \(c_s=1\), strict growth gives \(e_7=15\), while \(f_6=7\). The grade-seven rank relation and strict pure growth force \(f_7=8,\delta=1\). The terminal mark makes \(F_6\) terminal-zero by the true \(6+7=13\) orthogonality. The pure unit step is \(F_7=F_6+CF_6\): invariance of \(F_6\) would give at least three new dimensions by outgoing Hermite. It follows \(F_7\) is terminal-zero, contrary to its genuine \(L_7(c)\) since \(L_7(1)=1\). Therefore the entire actual \(e_6=14\) class is nonterminal. This disposes of the tentative marked-tight rank-sixteen case of the earlier ingress, without changing that earlier packet in place.

## 3. A genuine quadratic adjoint generator when \(e_7=15\) but \(E_{11}\) is nonfull

Take the terminal-one case with \(e_7=15,\ e_{11}<20\). The four strict later gains are each one and \(e_{11}=19\). The actual \(M_j\) for \(2\le j\le6\) are terminal-zero of ranks \(1,2,3,4,5\); take any nonzero \(q\) generating \(M_2\). Do not call this \(D_2\), which is zero in the chosen representative.

The low-support analysis in [the published terminal-one flag](../dirk14-width-nineteen-nonfull-terminal-one-exclusion/README.md#2-the-genuine-six-rank-terminal-zero-band-even-when-d_20) applies to these same actual rank-one increments. On two, three or four \(q\)-labels the first invariant spaces \(M_3^0,M_4^0,M_5^0\) would violate the weighted projected four-knot or two-detector tests. With a one-clock \(q\), its local chronological projection preserves the first zero reverse row, first scalar weight and the true scalar moments; the displayed repair there uses only \(D_2\in\mathbb Rq\) (here zero), the genuine \(N,Y\) advances, and ranks through \(M_6^0\). It supplies the impossible minimal cubic chronology. These are the full inputs of those four support exclusions: no forward \(C(2)\), lower physical width, or terminal-zero \(F_7\) is used. Hence \(q\) has at least five support labels and \(M_j=q\mathcal P_{j-2}(Y)\) through \(j=6\).

Also \(E_{12}\) is full. Otherwise \(M_1\) is a nonzero subspace of \(M_2\), hence equal to the \(q\)-line; the actual \(Y M_1\subset M_2\) would force \(q\) to have just one support clock. Thus the very first \(D_1\) correction was already trivial on the original, whose true \(D_1\) kills full \(E_{12}\). This says nothing automatic about its original \(D_2\).

In this terminal case \(f_6\in\{5,6\}\). When \(f_6=6\), \(e_6=13\) and the true \(M_7^0\) has rank six: the separation \(\mathbf e_s\notin E_6\) was proved from the genuine \((1-x)\) scalar Gram, and \(\dim M_7=7\). If \(q\) had five labels then \(M_6^0\) would be invariant, and its unit advance to \(M_7^0\) contradicts the genuine weighted two-detector test at grade six. Consequently \(q\) has at least six support clocks, giving
\[
                  M_7^0=q\mathcal P_5(Y),\qquad
                  M_7=M_7^0+\mathbb R\eta,\quad \eta_s\ne0 .
\]
The last formula asserts only a direct one-dimensional extra choice, not an extended \(q\)-polynomial band. For \(f_6=5\), \(M_7^0\) has rank seven and the unit-sixth argument is not used.

At \(f_6=6\), the two actual grade-seven alternatives are also sharper than a rank pair:

* If \(\delta=0\), \(f_7=7\). The same unit pure advance gives \(F_7=F_6+CF_6\), literally terminal-zero.
* If \(\delta=1\), \(f_7=8\). The actual \(F_6\) is not invariant: an invariant \(F_6\) would force at least three new outgoing dimensions, not two. Since \(F_6+CF_6\) is terminal-zero and \(L_7(c)\in F_7\) is terminal-nonzero, its dimension is exactly seven, so
\[
           F_7\cap\{v:v_s=0\}=F_6+CF_6,\qquad
           F_7=(F_6+CF_6)\oplus\mathbb R L_7(c).
\]
This is a true low-grade alternative for the original array. It is not a claim that the marked conditional results for width nineteen automatically transfer.

## Replay

The two exact modes verify the simple rank/terminal census and the rank-one correction coefficients over rational controls. The width-independent low-grade lemmas are pinpointed above and the physical order-preserving argument is written out; no new Lean-native whole-tableau theorem is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
