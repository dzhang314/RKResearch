# In the nonliteral rank-six chart the terminal visibility does not enlarge the zero-pool census

Consider an original real strictly explicit 26-stage tableau of ordinary rooted order sixteen with \(f_8=10\), zero first reverse seed, \(\dim L_6=6\), and literal terminal axis \(\mathbf e_t\notin E_8\). As in the [rank-six calculation](../erk16-width26-f8-ten-zero-first-rank-six-clean/README.md), let \(n,m\) count the actual numerical labels and physical sites of the quadratic reverse seed \(\mathbf d\). Then \(n\ge8\); if \(n\le14\), only \((n,m)=(8,16)\) or \((9,18)\) can remain. At \((8,16)\) every original \(F_6\) vector in fact vanishes at the terminal. Thus the census does not need a terminal-zero hypothesis on \(F_6\). The assumption \(\mathbf e_t\notin E_8\), and the original reverse rank six, are essential to the stated scope.

Use \(\mathbf c=A\mathbf1\), \(Y=I-C\), \(C=\operatorname{diag}(\mathbf c)\), and \(D_j=\mathbf d\mathbb R[X]_{\le j-1}(\mathbf y)\) with \(\mathbf y=\mathbf1-\mathbf c\). The rank-six calculation earns the actual live literal terminal with \(c_t=1,d_t=0\), and identifies the terminal-zero part of \(E_8^\perp\) as \(D_6=L_6\) under the nonliteral-axis assumption. It also gives \(f_6\le7,f_7\le8\) at \(n=8\), without a terminal-zero assumption on \(F_6\). Work henceforth with \(8\le n\le14\), so the signed \(\mathbf d\)-pools vanish separately on every numerical label. If \(F_6\) vanishes at \(t\), the cited census already applies. Assume instead it has a vector nonzero there.

## 1. The actual terminal row has separately zero signed pools

Choose a row \(\mathbf h\in E_8^\perp\) with \(h_t\ne0\), so
\[
                       E_8^\perp=D_6+\mathbb R\mathbf h .
\]
For any \(\mathbf v\in F_6\) its true ordinary weighted row has the form
\[
                       \mathbf b\odot\mathbf v
                         =\mathbf d P(\mathbf y)+\alpha\mathbf h,
                       \qquad \deg P\le5 .
\]
The coefficient \(\alpha\) is a nonzero scalar times \(v_t\), since \(b_t\ne0\), \(d_t=0\), and \(h_t\ne0\). The row \(Y(\mathbf b\odot\mathbf v)\) annihilates \(E_8\) by \(1+1+6+8=16\), and is terminal-zero, so lies in \(D_6\). Taking one \(F_6\) vector with \(\alpha\ne0\) proves
\[
                               Y\mathbf h\in D_7 .
\]
This follows by subtracting \(Y(\mathbf d P)\), of degree at most six in the quadratic band. Hence \(\mathbf h\) vanishes at all offseed sites of \(c\ne1\); it also vanishes at every individually silent offseed site, by the ordinary weighted fit of that one vector. On each numerical clock \(y\ne0\) its signed pool is zero, because \(Y\mathbf h\) has zero pool there and \(y\ne0\). Its pool at \(y=0\) is then zero as well, because \(\mathbf h\) annihilates the constant. This conclusion includes any collisions at the terminal clock and needs no sign assumptions.

Let \(k=26-m\), and let \(z\) be the number of individually silent offseed sites. Put \(a\) for the number of individually living offseed sites of \(c=1\), and \(\ell\) for the number of individually living offseed sites of \(c\ne1\), so \(z+a+\ell=k\) and \(a\ge1\). Let \(r_0\) be the number of seed fibres of \(c\ne1\) whose ordinary pooled weight is nonzero. Put \(H_{\rm off}=\sum_{i\ {\rm offseed},\,c_i=1}h_i\). If \(H_{\rm off}=0\), then \(a\ge2\) by \(h_t\ne0\) and the vanishing of \(\mathbf h\) at silent offseed sites. Scalar quadrature gives
\[
                                  \ell+r_0\ge8 .
\]
Indeed the ordinary scalar measure is supplied by at most \(\ell+r_0\) nonunit sources plus one possible block at \(c=1\). If there were at most eight sources in total, either fewer than eight distinct nonzero pools would remain, failing the square-of-the-hull test, or all eight would survive separately including \(1\), failing the \((1-X)\)-times-squared-hull test. The formula is valid even if the total ordinary mass at \(1\) cancels.

Every actual \(F_6\) vector vanishes on each individually living offseed site of \(c\ne1\). On living offseed sites of \(c=1\) its values equal \(\alpha h_i/b_i\), hence have at most one extra dimension. And on each living nonunit seed fibre its original ordinary weighted trace has pooled value zero: the \(\mathbf d\)-fit has separate zero pools, and so does \(\mathbf h\) on the full nonunit block, with no offseed \(\mathbf h\) entries there. Every original \(F_5\) vector has uniform seed restriction of degree at most five, because \(\mathbf d\odot F_5\) lies in the original terminal-zero cover \(D_6\). Consequently its uniform value is zero on all the \(r_0\) ordinary living nonunit seed fibres.

## 2. Eight labels: the visible terminal cannot occur

We recall the [rank-six mark obstruction](../erk16-width26-f8-ten-zero-first-rank-six-clean/README.md#3-an-invariant-carrier-of-rank-at-most-eight-is-impossible-at-n8). At \(n=8\), a \(C\)-invariant carrier \(G\supset F_5\) of rank at most eight cannot exist if its vectors kill the ordinary weight separately on every numerical block. At rank nine the actual mark sequence \(W_6,W_7,W_8,W_9\), starting from \(F_5\), has ranks \(6,7,8,9\), and \(W_8=G\cap F_8\) is noninvariant. The proof of those assertions uses only \(f_6\le7,f_7\le8,f_8=10\), the paid forward discrepancies, and the blockwise ordinary vanishing, not a terminal-zero assumption on \(F_6\). In particular \(G\) need not be assumed to lie in \(F_8\) before the actual marks.

If \(F_5\) vanishes at \(t\), its ordinary weighted fit is in \(D_6\). The rank-six carrier from silent offseed axes and uniform ordinary pooled-dead seed indicators therefore works unchanged for \(F_5\), including the rank cap \(k+8-9\). Thus \(m\ge17\) is impossible in this case. To handle \(F_5\) visible at \(t\), or the remaining \(m=16\) case with \(F_6\) visible, use the following actual invariant carrier. In the \(m=16\) case all eight fibres are opposite signed pairs and \(F_6\) is uniform on each, even without the terminal assumptions in the older argument: the genuine \(\mathbf d\odot F_6\) rows annihilate \(E_7\), and scalar interpolation on the eight labels gives zero pair contrasts. Thus we can apply the construction to the visible \(F_5\) or to this uniform visible \(F_6\), as appropriate.

Include the original silent offseed axes other than the literal origin and the uniform indicators of all ordinary pooled-dead nonunit seed fibres not containing the origin. At \(c=1\), additionally allow the actual live offseed profile \((\alpha h_i/b_i)_i\), together with a uniform value \(Q\) on the seed fibre there if it exists. Require their ordinary block mass to be zero:
\[
                               B Q+\alpha H_{\rm off}=0,
\]
where \(B\) is the ordinary pooled seed weight at \(c=1\) (the \(Q\) variable is absent if there is no such seed fibre). All vectors being carried satisfy this equation, from the separate zero numerical pools of both \(\mathbf h\) and \(\mathbf dP\). This entire space is \(C\)-invariant, anchored at the physical origin, uniform on all seed fibres, and kills the ordinary weight separately on every block. If there is no unit seed fibre, its extra unit contribution has rank at most one, and visibility forces \(H_{\rm off}=0\). If there is a unit seed fibre with \(B=0\), the contribution has rank at most two and visibility again forces \(H_{\rm off}=0\). If the unit seed fibre has \(B\ne0\), the contribution has rank at most one. Thus in all cases
\[
                               \dim G\le k+n-9 .
\]
In fact in the first two cases the bound is \(z+n-r_0+1\le k+n-a-7\le k+n-9\) because \(a\ge2\); in the third it is \(z+n-r_0\le k+n-a-8\le k+n-9\) because \(a\ge1\).

Now \(n=8,m\ge17\) would give \(\dim G\le8\), impossible by the mark obstruction. At \(n=8,m=16\), the above construction carries all \(F_6\), and \(\dim G\le9\). The obstruction gives rank nine with \(W_8=G\cap F_8\) noninvariant. But \(G\) annihilates every \(D_j\), since its seed traces are uniform and the signed pools vanish. Thus it annihilates \(Y\mathbf h\in D_7\). Also \(G\cap F_8=G\cap\ker(\mathbf h^\mathsf T)\): membership in \(E_8\) cuts out that kernel on \(G\), and the original pure scalar tests already vanish on \(G\) by its anchor and zero ordinary block masses. That kernel inside \(G\) is \(C\)-invariant, since for \(v\) in it we have \(\mathbf h^\mathsf T C v=\mathbf h^\mathsf T v-(Y\mathbf h)^\mathsf T v=0\). This contradicts the actual noninvariance of \(W_8\). Therefore \(F_6\) cannot be terminal-visible at any \(n=8\) survivor.

## 3. Nine or more labels: the nineteen-site obstruction

Assume \(9\le n\le14\) and \(m\ge19\), so \(k\le7\). We use a grade-six trace bound whenever \(r_0\ge7\). The terminal-zero part of \(E_7^\perp\), after restriction to actual seed sites and division by nonzero \(d_i\), has rank at most \(17-f_7\) by the [paid endpoint theorem](../../lean/RKCert/ReviewedNative/EndpointCauchy.lean). It contains the actual \(F_6\) seed trace by the quadratic product of grades \(3+6+7=16\), and the full degree-six uniform space from \(D_7\). The \(r_0\) living nonunit ordinary fibre tests vanish on the actual trace by Section 1 and have rank seven on the uniform space. Thus the actual seed trace rank is at most \(10-f_7\). Offseed, a vector in the kernel of this trace can only have its silent coordinates and the one original live unit profile. If \(H_{\rm off}\ne0\), the unit block mass equation forces the latter zero when the seed trace vanishes. Therefore
\[
           f_6\le z+1+(10-f_7),
       \qquad
           f_6\le z+(10-f_7)\quad\text{if }H_{\rm off}\ne0.        \tag{1}
\]

First suppose \(F_5\) is visible at \(t\). If \(r_0\le5\), its uniform seed trace has rank at most \(6-r_0\). When \(H_{\rm off}\ne0\) the offseed kernel has rank at most \(z\), so \(f_5\le z+6-r_0\le k-a-2\le4\). When \(H_{\rm off}=0\) the kernel has rank at most \(z+1\), but \(a\ge2\), so \(f_5\le z+1+6-r_0\le k-a-1\le4\) again. Both use \(\ell+r_0\ge8\) and contradict the paid \(f_5\ge5\).

Thus \(r_0\ge6\) and the degree-five uniform \(F_5\) seed trace is zero. Visibility then forces \(H_{\rm off}=0\), hence \(a\ge2\). The actual \(F_5\) lies in the invariant room \(G_0\) of silent offseed axes other than the anchor plus the one live unit contrast, of rank at most \(z+1\), all with zero ordinary block masses. Thus \(4\le z\le5\); \(\ell\le1\) then gives \(r_0\ge7\) and (1) is available. If \(z=4\), \(F_5\) fills the rank-five invariant room \(G_0\) and its actual outgoing gain gives \(f_6\ge8,\ f_7\ge9\). Formula (1) instead gives \(f_6\le6\). If \(z=5\), \(F_5\) itself cannot be invariant: its gain would give \(f_6\ge8,\ f_7\ge9\), against \(f_6\le7\) from (1). Hence \(f_5=5\) and its genuine clock mark fills \(G_0\) of rank six inside \(F_6\). Then \(f_7\ge9\) by the gain into \(F_7\), so \(f_6\le7\) by (1). The actual target \(G_0+AG_0+\delta_{\le5}\) has rank at most \(f_6+1\le8\), because \(AF_5,\delta_{\le5}\subset F_6\); gain three requires nine. This excludes the visible \(F_5\) case.

Finally suppose \(F_5\) vanishes at \(t\), but \(F_6\) does not, as still assumed in this note. The true \(F_5\) weighted fit is then in \(D_6\), so \(F_5\) uniform traces vanish at every living seed fibre (now including any such fibre at \(c=1\)), and its support has no live offseed entries. Counting any separately pooled-living seed fibre as one source and any individually live offseed site as one source gives \(h+r\ge9\) as in the [clean census](../erk16-width26-f8-ten-zero-first-rank-six-clean/README.md#2-the-clean-terminal-zero-fits); here \(h=a+\ell\) and \(r\) includes the unit seed fibre if living. If \(r\le6\), \(f_5\le z+6-r\le k-3\le4\), impossible. Otherwise \(F_5\) is supported on silent offseed axes, with \(5\le z\le6\). Now \(\ell\le1\), so \(r_0\ge7\). At \(z=5\), \(F_5\) itself is the invariant rank-five axis space. Its outgoing gain \(f_6\ge8,f_7\ge9\) contradicts the first bound of (1), \(f_6\le7\). At \(z=6\) there is just the terminal live offseed (\(k=7,a=1,\ell=0\)), so \(H_{\rm off}=h_t\ne0\). The second bound of (1) again gives \(f_6\le7\) whenever \(f_7\ge9\). Therefore \(F_5\) cannot be invariant, its mark fills the six-axis space \(G_0\subset F_6\), and its invariant gain gives \(f_7\ge9\). The same \(f_6+1\le8\) cap on \(G_0+AG_0+\delta_{\le5}\) contradicts gain three. This completes the exclusion of \(m\ge19\).

The two allowed zero-pool numerical and physical counts follow: at \(n=8\) only sixteen sites remain, and at \(n\ge9\) the inequalities \(2n\le m\le18\) force nine labels and eighteen sites. No statement is made here about \(n\ge15\), a literal terminal axis in \(E_8\), or reverse rank seven. These are scoped written results, not an end-to-end Lean theorem.
