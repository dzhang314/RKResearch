# Full-eleven M4 nonzero reverse cores: exact zero-pool mesh and forward rank-four exclusion

**Scoped theorem.** In the original real ordinary lower-triangular width-twenty order-fourteen rank tuple
\[
                    (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20),
\]
let \(U_r\) and \(U_f\) denote the maximal clock-invariant parts of the actual reverse \(M_6=\operatorname{Ann}E_7\) and forward \(F_6\), with ranks \(k,z\). Retain \(k=1\) or \(2\), and assume every numerical pool of the true escaping reverse head \(q\) is zero. Write \(n\) for its number of distinct raw supported numerical labels. Then all possible survivors are confined to
\[
                     (k,z,n)=(1,3,8),\quad(2,2,8),\quad(2,3,7).
\]
In particular \(z=4\) and \(n=9\) are impossible, both with \(C(2)\) and without it. The numerical ordinary mesh consists of the exact seven roots of the true degree-seven terminal scalar profile and the literal terminal; under \(C(2)\) it is the fixed Lobatto mesh. The relation
\[
                                   z=12-k-n
\]
is exact, not just a raw support inequality. This is a scoped zero-pool reduction and exclusion, not an exclusion of the three remaining rank counts or of live numerical \(q\)-pools.

The new step is to compress local *numerical scalar/head traces* causally after projection along \(U_f\). This earns the exact lower-triangular numerical laws of the earlier rank-four proofs even if the original local trace has extra dependent physical rows caused by the nonzero reverse core. It is not a claim that the original RK tableau can be folded preserving order.

## 1. Genuine zero-pool reverse detector and fixed ordinary mesh

Use the [nonzero-reverse-core ingress](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-ingress/README.md). In particular the original last weight is nonzero, \(c_s=1,Ae_s=0,e_s\in E_7\setminus E_6\), \(F_6\) is terminal-zero, and the signed bands are
\[
 M_j=U_r+q\mathcal P_{j-2-k}\quad(4\le j\le6),\qquad
                  M_7^0=U_r+q\mathcal P_{5-k},
\tag{1}
\]
with the actual signed raw head supported at at least \(7-k\) distinct labels, orthogonal to \(U_r\) clock by clock. All localized \(U_r\)-vectors have zero sum; the true scalar quadrature holds through thirteen. We have \(1\le f_3\le z\), and \(q\odot f=0,\ F_3\subset U_f\) for every genuine \(f\in F_3\) by the ingress. These include non-\(C(2)\) and do not assume an anchored forward tableau.

Let \(n\) be the number of distinct actual numerical labels carrying at least one nonzero raw \(q\)-entry. Under the zero-pool premise, each such clock has at least two **physical** nonzero \(q\)-entries, and none is the terminal, so \(n\le9\). We also have
\[
                                      n\ge8-k .
\tag{2}
\]
To prove (2), use reverse physical chronology \(N,Y,v\) with zero first row and clock, as in the ingress. Enlarge the local invariant subspace to \(W_r=U_r+\operatorname{span}\{q|_\xi:\xi\text{ a raw supported label}\}\), each \(q|_\xi\) extended by zero outside its actual fibre. Its rank is \(k+n\) by local orthogonality, and every element has zero local sum since all numerical \(q\)-pools vanish. It contains both actual \(M_6\) and \(M_7^0\). The causal clock-local projection along \(W_r\) therefore preserves scalar quadrature. Let \(a,b,d\) be its first three distinct nonzero base-live labels, which exist by scalar square positivity. The three-dimensional anchored family \(x(x-a)(x-b)(x-d)\mathcal P_2\) of degree at most six has zero numerical input through that actual third debut. Requiring its omitted component to belong to \(M_6\) imposes at most \(k+n-5\) linear conditions. On this cut its projected primitive error is zero, since the actual degree-six error lies in \(M_7^0\subset W_r\) and the omitted correction advances from \(M_6\) to \(M_7^0\). If \(k+n-5\le2\), a nonzero family member would have its three actual primitive evaluations zero, impossible by the four-double-root test in degree at most seven. Hence \(k+n\ge8\), proving (2).

The genuine forward \(G_7=F_6+CF_6\) has rank seven, \(f_6=6,\ E_7=\mathcal P_7(\mathbf c)+G_7\), and \(E_8=E_7+CE_7,\ E_9=E_8+CE_8\). These true ordinary unit gains follow from the common M4 flag, also with nonzero reverse core: the actual annihilators \(M_6,M_5=q\)-strips plus \(U_r\) in (1) are noninvariant because the head has at least \(7-k\) distinct raw support labels. With the alternative extra pure \(L_7\) direction if present, \(G_7\) itself is still terminal-zero. Real symmetric one-exit compression on the forward clock gives
\[
                  F_6=U_f+h\mathcal P_{5-z},\qquad
                         G_7=U_f+h\mathcal P_{6-z}.
\tag{3}
\]
Choose \(h\) orthogonal to \(U_f\), which is possible by that compression. In particular its localization at any clock is orthogonal to the localized \(U_f\).

The physical terminal axis has the actual scalar representation
\[
                    e_s=H_s(\mathbf c)+u_s+hR(C),
                           \quad u_s\in U_f,\quad\deg H_s\le7,\quad
                              \deg R\le6-z .
\tag{4}
\]
As in the terminal Gram proof, \(H_s(1)=1\), and \(H_s\) is orthogonal to \(\mathcal P_5\) under \(1-x\) on \([0,1]\), by the exact degree-seven pure/scalar pairing of \(G_7\) and the terminal clock one.

At every raw supported dirty numerical label \(\xi\), the actual local pool \([q h]_\xi\) is nonzero. Otherwise its localized nonzero \(q\)-row kills the scalar unit by the zero-pool premise, all of \(U_f\) because \(U_f\) is clock-invariant and annihilated by \(q\), and the entire forward head by the supposed zero local product. Thus it annihilates \(E_7\) by (3), belonging to \(M_6\). But its head polynomial coefficient in (1) would have degree at most \(4-k\) and be zero at at least \(6-k\) other raw supported labels (the local \(q\)-head cannot be cancelled by \(U_r\)). Thus it belongs to \(U_r\), and orthogonality of the actual localized \(q\)-row to \(U_r\) forces it to be zero, contradiction.

Apply these local \(q\)-rows to (4). Since \(q_s=0\), local \(q\)-pools zero, and \(q U_f\) localized pairings vanish, we get \(R(\xi)[qh]_\xi=0\) at every dirty label. By (2) and \(z\ge1,k\le2\), \(n\ge6>6-z\). Hence \(R=0\) identically and
\[
                                 e_s=H_s(\mathbf c)+u_s,\quad u_s\in U_f.
\tag{5}
\]
At any nonterminal numerical fibre not a root of \(H_s\), its literal indicator (omitting the terminal index if the clock is one) now belongs to \(U_f\). At clock one this follows directly from \(H_s(1)=1\) and the true terminal axis. Its ordinary pool is therefore zero. Thus every contributing ordinary label away from one must be a root of \(H_s\). There are at least seven such labels by the positive scalar integral of \((1-x)\) times the squared hull of at most six purported labels, degree at most thirteen. Consequently \(H_s\) genuinely has degree seven, exactly seven distinct real roots, all with nonzero ordinary pools, plus the actual terminal at one. All other nonterminal numerical pools are zero. No sign of an individual ordinary weight is inferred. If \(C(2)\) holds, the literal original first row is zero at zero, so its actual pure \(u_s\) value is zero and (5) yields \(H_s(0)=0\). Factoring the origin and using the positive \(x(1-x)\)-Gram gives \(H_s=xD,\ D=L_7'/56\). Thus the usual fixed Lobatto mesh is obtained in the \(C(2)\) branch.

## 2. Exact local stage count

Separate the literal terminal as its own coordinate, and for each numerical clock \(\xi\) write \(d_\xi\) for its number of nonterminal physical rows, \(u_\xi\) for the rank of its localized \(U_r\), and \(z_\xi\) for the rank of its localized \(U_f\). This includes nonterminal copies at clock one if present. All the invariant vectors are terminal-zero.

The rank of the actual \(E_7\) trace on those \(d_\xi\) physical coordinates is exactly \(d_\xi-u_\xi\). Indeed a covector supported only there and annihilating \(E_7\) lies in \(M_6\), and (1) with the other raw head labels makes its local head part zero, leaving precisely the localized \(U_r\). On the other hand this actual numerical trace is the span of the scalar unit on that fibre, its \(U_f\) restriction, and its single head \(h\), by (3).

If the fibre has no nonzero raw \(q\), then the local component of \(h\) belongs to \(U_f\). To verify this use the exact local-forward characterization of §3 of the ingress: the localized component is terminal-zero, orthogonal to \(U_r\) since \(h\in F_6\) and \(U_r\) is localized, and pairs zero with \(q\). Its local \(b\odot h\) belongs to \(U_r\), since the original \(b\odot h\in M_6\) and the head term of (1) is zero on this fibre. This earns all three local conditions, so the component is in \(U_f\). As \(h\) was chosen orthogonal to \(U_f\), it is zero on this fibre. In a fibre carrying nonzero raw \(q\), that local \(q\)-row kills the unit (zero pool) and \(U_f\), but not \(h\), by §1. Hence \(h\) supplies exactly one independent extra trace dimension there.

The local indicator unit is itself already in \(U_f\) at every noncontributing ordinary nonterminal label, by (5). At a contributing grid label it cannot be in \(U_f\), since its ordinary pool is nonzero. Thus the exact local trace count is
\[
        d_\xi-u_\xi=z_\xi
              +\mathbf 1_{\xi\text{ carries nonzero raw }q}
              +\mathbf 1_{\xi\text{ is a contributing ordinary nonterminal label}}.
\]
Summing over all genuine nonterminal numerical fibres gives
\[
                       19-k=z+n+7,\qquad z=12-k-n .
\tag{6}
\]
This counts physical coordinates, not just the set of numerical clocks. In particular \(z\le4\) by (2), even in the non-\(C(2)\) extra-seventh allocation. Independently, degree comparison also gives the exact \(n\)-node barycentric weights for \([qh]_\xi\): the scalar terminal relation reduces the numerical scalar degrees above seven in \(E_9\) and its clock shifts, so \(q\) kills \(h\mathcal P_{10-k-z}\) using \(q\mathcal P_{2-k}\subset M_4\). By (6), \(10-k-z=n-2\); the local nonzero pools thus span the one-dimensional barycentric nullspace on the actual \(n\) labels. No ordinary-weight identity is inferred for these signed head pools.

Nine raw supported labels are impossible for nonzero \(U_r\). Indeed with \(n=9\) the distinct raw dirty labels require at least eighteen nonterminal dirty physical rows in pairs. There is at least one nonterminal raw \(q\)-zero row because \(F_3\ne0,\ q\odot F_3=0\), and the terminal is pure-zero. Thus there are exactly eighteen nonzero raw \(q\)-entries and just one nonterminal raw \(q\)-zero coordinate. The nonzero \(F_3\) must be supported on that one coordinate, so its literal indicator is in \(F_3\). It is annihilated by \(U_r\subset M_4\), forcing every \(U_r\)-entry there zero. At every dirty fibre the remaining raw \(q\)-support has exactly two rows with opposite nonzero \(q\)-entries. Any actual localized \(U_r\)-vector there is supported on these two entries (also zero at terminal), with zero sum, hence proportional to that localized \(q\). Orthogonality to \(q\) forces that vector zero. The only other raw \(q\)-zero nonterminal coordinate was already killed. Thus \(U_r=0\), contrary to the premise. Therefore \(n\le8\).

## 3. A causal numerical trace compression, independent of actual RK reducibility

Project along the actual forward \(U_f\) by earliest local pivots, obtaining \(\pi_f\), zero insertion \(E_f\), omitted projection \(Q_f=I-E_f\pi_f\), numerical \(T=\pi_f A E_f\), \(\beta=\pi_f\mathbf1,\ g=\pi_f h\). This is an actual clock-commuting lower-triangular numerical projection. Scalar ordinary quadrature transfers with \(b^{\mathsf T}E_f,\beta\) because all pure localized \(U_f\)-vectors annihilate ordinary weights. If an off-grid nonterminal label occurs, its indicator is in \(U_f\) by (5), so every retained scalar base at that label is zero. At each of the seven nonterminal grid roots at least one genuine retained scalar base is nonzero by its contributing ordinary pool. The literal terminal retains scalar base one and zero head, and any nonterminal copies at one have zero scalar base. If \(C(2)\) holds the literal first origin retains scalar base one, zero head and zero row, because all actual pure vectors are zero there.

With nonzero reverse core, the local numerical rows \((\beta_i,g_i)\) need not be independent at a clock. We compress just these traces, not the actual nonlinear tableau. At each numerical clock choose the earliest independent row pairs \((\beta_i,g_i)\) in actual retained chronology. Omit a zero pair; every later dependent pair is a linear combination of the previously selected pair(s) at that same clock. Let \(P_*\) select these actual representatives and \(E_*\) reconstruct all earlier retained coordinates by those linear combinations (zero where the pair is zero). This reconstruction uses only selected rows at or before the row being reconstructed, and at its own numerical clock. Thus it is clock-commuting and causal and \(P_*E_*=I\). Furthermore \(E_*P_*\) is the identity on every vector \(\beta p(C)+gR(C)\) for arbitrary polynomials \(p,R\), because the local values are precisely evaluations of those row pairs at fixed scalar coefficients.

The numerical matrix \(T_*=P_* T E_*\) is lower triangular in the selected order: each earlier old row can only use selected sources at or before it. Every true numerical scalar and marked primitive law of \(T\) on such inputs, including any degree-five cut on \(p\), is preserved exactly by applying \(P_*\), since the input is reconstructed unchanged. Likewise the scalar moments are preserved with the composed linear functional \(b^{\mathsf T}E_f E_*\) and the selected scalar base. The selected local trace is now full, with at most two independent row pairs per clock; every zero base has nonzero head and every two base-live normalized rows at a common clock have different heads. Normalize the nonzero bases to one by diagonal similarity. This construction does not modify any true original grade-space assertion, and does not assert RK order for \(T_*\). It gives exactly the scalar/marked linear-array laws used in the pinned primitive contradictions.

At the terminal label the actual terminal row is selected, not merged into a preceding row: any nonterminal row there has zero scalar base, whereas the terminal has base one. At a literal first zero the original pair \((1,0)\) is the first such independent row, and its zero row persists. In the \(C(2)\) branch the only possible nonterminal base-live distinct proper labels are the six fixed proper Lobatto roots, all of which occur.

## 4. Forward invariant rank four is impossible

Suppose \(z=4\). The actual lower clock cap from (3) gives \(F_4\subset U_f\) and \(F_5\subset U_f+h\). The true strict pure growth gives \(f_4\ge2,\ f_5\ge3\) and \(f_5\le5\). Whenever \(F_4\) is clock-invariant its genuine outgoing two-detector primitive test gives \(f_5\ge f_4+2\): project along \(F_4\) and use \(x(x-a)(x-b)\mathcal P_1\) through the first two proper debuts; their two primitive values are independent by three double roots in degree at most five. Thus \(f_4=4\) is impossible. If \(f_5=5\) the entire \(U_f\) belongs to \(F_5\); if \(f_5=4\), then at least three dimensions of \(F_5\) lie in \(U_f\) by its moving cap. If \(f_5=3\), then \(f_4=2\) and \(F_4\) is noninvariant by the same gain, so \(F_5=F_4+CF_4\subset U_f\) of rank three. In all cases \(\dim(F_5\cap U_f)\ge3\).

Use the numerical trace compression of §3 with \(z=4\), and write its selected heads and bases again as \(g,\beta\). The original exact forward bands give the full laws
\[
 \begin{gathered}
 T_*(\beta p)-\beta Jp\in g\mathcal P_2+\delta\,\mathbb R\beta L_7
                                    \quad(\deg p\le6),\\
 T_*g,\ T_*(Cg)\in g\mathcal P_2+\delta\,\mathbb R\beta L_7,
 \end{gathered}
\tag{7}
\]
where \(\delta=0\) for \(F_7=G_7\), or \(1\) for its possible extra \(L_7(\mathbf c)\) line. All omitted \(U_f\)-corrections advance in actual \(F_7\), and the subsequent numerical reconstruction changes none of these inputs or laws. For \(\deg p\le5\) requiring its true original projection's omitted component \(Q_f p(\mathbf c)\in F_5\cap U_f\) is at most one genuine linear cut. On that cut the primitive error is in \(g\mathcal P_1\) by the actual advance from \(F_5\) to \(F_6\). This condition is unchanged under the numerical trace compression.

If \(C(2)\) holds, the literal actual first zero excludes the extra \(L_7\) line, so \(\delta=0\), and the selected array has exactly the hypotheses used in §§1–3 of the [complete fixed-grid one-cut proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-eight-zero-c2-complete/README.md): a literal zero row of base one and head zero, at most two independent retained rows per clock, proper weighted labels among the six fixed distinct Lobatto derivative roots, full degree-six and marked quadratic laws, and a single homogeneous degree-five cut with affine primitive improvement. If the cut is identically zero this is simply the full-refund case (the full-affine contradiction applies), or one may use any homogeneous cut since the improvement holds everywhere. Every other case has exactly the arbitrary single cut required there. The first-five primitive argument of that proof uses these actual numerical data and fixed grid only, not the original number of physical q labels or reverse-coreness. The final finite determinant on ordered proper roles is the same. Its contradiction excludes \(z=4\) in the \(C(2)\) branch.

If \(C(2)\) fails, \(f_3\ge2,\ f_4\ge3\). The above rank-four analysis forces \(f_4=3\). If \(f_5=4\) its noninvariant fourth has \(F_5=F_4+CF_4=U_f\), and if \(f_5=5\) its complete moving cap contains \(U_f\). Thus full \(U_f\subset F_5\) is earned, and in (7) the affine grade-five improvement holds without any cut. The selected numeric trace has no zero pair, full local trace, normalized nonzero bases and at least five distinct nonzero base-live labels (the projected scalar quadrature remains exact). These are precisely the assumptions of §3 of the [non-C(2) zero-pool full-affine origin repair](../dirk14-width-twenty-marked-full-eleven-m4-corefree-nonc2-zero-complete/README.md). Its rank-three and rank-two scalar prefix families force a literal numerical zero row of zero head, eliminate the extra scalar \(L_7\) line by evaluation there, and permit its causal permutation to first. The resulting true full-affine numerical bank is impossible by the same cited proof. This transfer does not require a literal original zero row or the fixed Lobatto scalar mesh. Thus \(z=4\) is impossible also without \(C(2)\).

We have \(z\le3,\ n\le8,\ z=12-k-n\) with \(k=1,2\) and \(z\ge1\). Together with (2) these give exactly the three displayed surviving rank counts. No claim of emptiness for those remaining zero-pool charts has been made.

## Replay and scope

All new steps are exact real rank and causal local-trace arguments with genuine scalar and marked polynomial budgets. The nonzero-reverse-core ingress and the two actual numerical contradictions are directly pinned. This transfers their arithmetic only after earning their exact numerical hypotheses, rather than treating a dependence among original physical rows as preserving RK order on a smaller tableau. No new arithmetic script, Lean-native whole-tableau certificate or unrestricted lower bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
