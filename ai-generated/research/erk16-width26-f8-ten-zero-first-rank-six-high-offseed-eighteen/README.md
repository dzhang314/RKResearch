# Eighteen seed sites also fail the high-label offseed-extra chart

Let an original real strictly explicit 26-stage tableau satisfy ordinary rooted order sixteen, \(f_8=10\), zero first reverse seed, and actual \(\dim L_6=6\). Suppose its actual quadratic seed \(\mathbf d\) has at least fifteen numerical labels and \(P=E_8^\perp\) has an offseed component. Then at most **seventeen physical seed sites** are possible. This does not claim the same bound for a seed-supported \(P\), or imply an unconditional width exclusion.

By the [high offseed physical cap](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed/README.md), only eighteen sites need be excluded. Use its three actual fit cases, marking \(\lambda=1\) when the ordinary extra is visible and can be made purely offseed (so it has zero total at its one clock); otherwise \(\lambda=0\). Let \(P=D_6+\mathbb R\mathbf h\), \(D_j=\mathbf d\mathbb R[X]_{\le j-1}(\mathbf c)\), \(C=\operatorname{diag}(\mathbf c)\), and let \(k=26-m=z+h=8\), with \(z,h\) the individually silent and live offseed physical counts. The [eighteen-site rank proof](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-ranks/README.md) gives \(f_5=5,f_6\le7\), and a nonempty uniform \(F_5\) seed trace \(\mathcal Q\) of degree at most five. In fact all \(F_5\) seed traces are uniform, as the original \(\mathbf d\odot F_5\) row is seed-supported in \(P\) and hence in \(D_6\). Put \(q=\dim\mathcal Q>0\).

Every actual degree-at-most-seven pure column has ordinary weighted row in \(P\). In the visible case (when such coefficients already occur in \(F_6\)), its true offseed row \(\mathbf h\) is supported only on a single numerical clock \(\xi\), all its nonzero offseed sites individually live, and
\[
                           (C-\xi I)\mathbf h=\mathbf d B(\mathbf c),
                                  \qquad \deg B\le6 .
\]
Use the [original localization](../erk16-width26-f8-ten-zero-first-rank-six-offseed-census/README.md#1-visible-ordinary-fits-localize-the-offseed-row-at-a-true-clock). It also shows the extra coefficient is multiplied by \(\xi\) under each actual clock mark where both ordinary fits are paid. In the visible seed-independent case (\(\lambda=0\)) the extra coefficient is uniquely determined by the seed trace. In the purely offseed case (\(\lambda=1\)) its active live profile has zero ordinary block sum and has at least two nonzero physical entries. The actual signed \(\mathbf d\)-moments through thirteen and the full \(\mathbf h\)-moments through eight are paid; no separate numerical-pool vanishing is presumed.

## 1. Exact rank and cyclic trace at eighteen sites

Let \(\mathcal U=\mathcal Q+X\mathcal Q+X^2\mathcal Q\). Its elements are true pure seed traces through grade seven, of degree at most seven. The original unweighted Gram calculation in the preceding high offseed proof gives \(\dim\mathcal U\le h-\lambda\), and the true \(F_5\) seed-zero kernel is at most \(z+\lambda\). Hence
\[
                      h-3-\lambda\ \le q\ \le h-2-\lambda .
\]

We first exclude \(\dim\mathcal U=h-\lambda\). There are just two rank possibilities:
* At \(q=h-2-\lambda\), the first and second marks each add one dimension. Thus \(\mathcal Q=J\mathbb R[X]_{\le q-1}\) and \(\mathcal U=J\mathbb R[X]_{\le q+1}\) for a monic \(J\) of degree at most \(6-q\).
* At \(q=h-3-\lambda\), the marks add two then one. Indeed if the first added one the original polynomial space would already be cyclic and the second would also add one. Thus the true first-mark space is \(J\mathbb R[X]_{\le q+1}\) and \(\mathcal U=J\mathbb R[X]_{\le q+2}\), with \(\deg J\le5-q\).

The polynomial increment fact follows by taking the codimension-one subspace of vectors whose next mark stays inside, inducting on its dimension, as in the original cap. In both alternatives let \(s=h-\lambda\), so \(\mathcal U=J\mathbb R[X]_{\le s-1}\) and \(\deg J+s\le8\). The actual realizations of \(JX^j\) through \(j=s-2\) are in \(F_5\) or \(F_6\), respectively; take the top mark into \(F_7\).

The equality in the unweighted Gram bound gives exactly \(s\) distinct live offseed clocks, including \(1\), by the original cap argument. For clarity, in the invisible and purely offseed cases evaluation at positive pooled offseed clocks is injective, and there are at most \(h-\lambda\) distinct clocks physically. In the visible seed-independent case, restricting the Gram identity
\[
                     \int_0^1 U^2
                        =\sum_{\rm offseed} b_i U(c_i)^2
                                  -\alpha_U H_{\rm off}U(\xi)
\]
to \(U(\xi)=0\), where \(H_{\rm off}=\sum_{\rm offseed}h_i\), forces \(h-1\) distinct positive offseed clocks outside \(\xi\), plus \(\xi\) itself. Thus the literal terminal at one is on the grid in either case. Let \(H\) be its monic hull of degree \(s\).

Put \(S=J H/(X-1)\), of degree at most seven. The actual scalar quadrature of \(JHS=(X-1)S^2\) is zero, for the following exact reasons. In the invisible or purely offseed case, on seed \(b_i J(c_i)=d_i P_0(c_i)\), where the true fits of \(JX^j\) through \(j=s-1\) give \(P_j=X^j P_0\) of degree at most five; hence \(\deg P_0\le6-s\). In the invisible case these marked rows **stay** in \(D_6\): the original unmarked row is seed-supported, so each actual marked row in \(P\) is seed-supported and cannot use the extra. In the purely offseed case the extra has no seed read. Thus the signed degree of \(P_0 H S\) is at most \((6-s)+s+7=13\).

In the visible seed-independent case, write \(P_0,\alpha_0\) for the ordinary fit components for \(J\). Its marked fit coefficients are \(\alpha_0\xi^j\) by uniqueness on the seed and the true clock mark. Therefore the genuine relation
\[
              X^j R(X)=(X-\xi)P_j(X)+\alpha_0\xi^j B(X),
                    \qquad R=(X-\xi)P_0+\alpha_0 B,
\]
holds on all seed labels, and as a polynomial identity since the compared degrees are below \(n\ge15\). The top \(j=s-1\) gives \(\deg R\le7-s\). Since \(H\) includes the actual offseed clock \(\xi\), the signed degree of \(R[H/(X-\xi)]S\) is at most \( (7-s)+(s-1)+7=13\). This proves the seed contribution zero in this case also. All offseed contributions vanish by \(H\), and the ordinary scalar degree is at most fifteen. The integral \(\int_0^1(X-1)S^2\) is strictly negative, a contradiction.

We have therefore proved
\[
            q=h-3-\lambda,\qquad
            \dim\mathcal U=q+2=h-1-\lambda,\qquad
            \mathcal Q=J\mathbb R[X]_{\le q-1},\quad \deg J\le6-q .
\]
The seed-zero \(F_5\) kernel attains its bound \(z+\lambda\), so contains all silent offseed axes and, when \(\lambda=1\), the actual live contrast at \(\xi\). In particular the literal origin is not silent offseed.

## 2. The actual living offseed grid is a Lobatto subgrid

For \(U\in\mathcal U=J\mathbb R[X]_{\le q+1}\), use the endpoint-weighted Gram identity with weight \(1-X\). The ordinary degree of \((1-X)U^2\) is at most fifteen. The omitted \(\mathbf d\)-term has degree at most \(5+1+7=13\), and the omitted \(\mathbf h\)-term is its true full scalar moment of degree at most eight, minus its actual offseed correction. In the visible seed-independent case that gives
\[
         \int_0^1(1-X)U^2
             =\sum_{\rm offseed} b_i(1-c_i)U(c_i)^2
                  -\alpha_U H_{\rm off}(1-\xi)U(\xi).
\]
If \(\xi\ne1\) and \(J(\xi)=0\), this is uncorrected on \(\mathcal U\) but both the terminal clock and the actual live offseed clock \(\xi\) contribute no evaluation. It would give rank at most \(h-2\), impossible. Thus if the correction is not automatically zero, \(J(\xi)\ne0\) and \(\alpha_U=\alpha_0 U(\xi)/J(\xi)\) by the true marked ordinary fits on the basis \(JX^j\). The correction therefore only changes the weight at the actual clock \(\xi\). In the invisible and purely offseed cases there is no seed contribution from \(\mathbf h\), so the endpoint Gram is uncorrected.

This positive Gram form of dimension \(h-1-\lambda\) needs that many distinct positive effective live offseed clocks other than \(1\). Thus the actual distinct living offseed clocks are exactly \(h-\lambda=q+3\), including \(1\). For \(\lambda=1\) the required duplicated clock \(\xi\) accounts for the entire one-site debit, so the only possible duplicate live clock is \(\xi\). Denote the monic hull of these actual clocks by \(H\).

If the origin is onseed then \(J(0)=0\), by the true pure anchor; otherwise it is a live offseed node of clock \(0\) and \(H(0)=0\). In either case \(JH\) is divisible by \(X(X-1)\). For every polynomial \(R'\) of degree at most six the true scalar quadrature of \(J H R'\) vanishes: as in Section 1, the top \(JX^{q+1}\) actual fit gives \(\deg P_0\le4-q\) in the invisible/purely offseed cases, or \(\deg R\le5-q\) in the visible seed-independent case. Thus the corresponding signed degrees are at most \(4-q+(q+3)+6=13\), or \(5-q+(q+2)+6=13\) after using the true factor \(X-\xi\) of \(H\). The ordinary degree is at most fifteen. Consequently \(JH/[X(X-1)]\) is orthogonal to every degree-at-most-six polynomial for the positive weight \(X(1-X)\). Its degree is at most seven and cannot be lower (test against itself). Thus \(JH\) is exactly the monic nine-point Lobatto hull. In particular \(\deg J=6-q\), and \(J,H\) have disjoint simple roots; every actual offseed clock is among the Lobatto nodes where \(J\) is nonzero.

## 3. The actual first quiet offseed primitive

If \(q=1\), then \(J\) has degree five. Every \(F_4\) seed trace has degree at most four, by the true \(\mathbf d\)-weighted fits in \(D_6\) of \(F_4\) and of its \(C\)-mark into \(F_5\). Since it lies in the original \(F_5\) line \(\mathbb R J\), it is zero. Thus \(F_4\) fills the rank-four invariant seed-zero carrier already earned, whose blockwise ordinary mass is zero. Its genuine gain two into \(F_5\) contradicts \(f_5=5\). Hence \(q\ge2\) and \(1\le\deg J\le4\).

In the invisible case choose the first actual positive live offseed node \(a\), proper and before the terminal. For \(Q=XJ\), an actual \(F_5\) trace since \(q\ge2\), the true \(A\)-advance of a realizing column and the degree-at-most-five primitive discrepancy both belong to \(F_6\), whose original live offseed values vanish. All silent axes are in \(F_5\), so their actual \(A\)-columns also have zero read at \(a\). Thus the seed input for \(Q\) has zero contribution there; earlier live offseed clock values can only be zero, where \(Q\) vanishes. The exact forward equation is therefore \(\int_0^a XJ(X)\,dX=0\). This is impossible by the [fixed-grid primitive replay](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-ranks/README.md), which covers all these degree-one through degree-four complements.

In the visible case take the first actual proper live offseed node \(a\ne\xi\). Such a quiet node exists: there are \(q+3\ge5\) distinct live offseed clocks, at most two endpoints, and only one distinguished clock. At a quiet live offseed row all true \(F_7\) values vanish by their ordinary fit in \(P\), with offseed extra only at \(\xi\). Set
\[
                                   Q=X(X-\xi)J .
\]
Since \(q\ge2\), this is a true uniform \(F_6\) trace in \(J\mathbb R[X]_{\le q}\), of degree at most six. Its realizing \(F_6\) vector can be taken to have zero at all live offseed coordinates. In the seed-independent case its extra coefficient is zero by the marked fit rule \(\alpha_{Jp}=\alpha_0p(\xi)\) (using actual \(F_5\) realizing columns and their first marks). In the purely offseed case subtract the true contrast in the full seed-zero \(F_5\) kernel; this removes the only possible live offseed profile without changing the seed trace.

The \(A\)-advance of that realizing \(F_6\) vector is in \(F_7\), zero at \(a\). The silent offseed inputs can be subtracted there using the actual silent axes in \(F_5\), whose \(A\)-advances are in \(F_6\), also zero at \(a\). Hence the seed contribution of the scalar \(Q(\mathbf c)\) is zero. The only possible earlier live offseed clocks are \(0\) and \(\xi\): this is the first proper quiet row, the terminal at one is last, and a duplicated earlier unit clock is possible only when that unit is itself \(\xi\). Both are zeros of \(Q\). The true degree-six primitive discrepancy lies in \(F_7\), zero at that quiet row, so it requires
\[
                              \int_0^a X(X-\xi)J(X)\,dX=0 .
\]
The attached exact dyadic replay checks every degree-one through degree-four Lobatto subset \(J\) avoiding \(1\) and every distinct pair \((a,\xi)\) outside it, with \(a\) proper and \(\xi\) possibly an endpoint. The respective counts are \(343,882,1225,980\), all nonzero. This is the contradiction.

No rank-seven, seed-only, or unrestricted stage-count conclusion is made.
