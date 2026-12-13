# Seven silent offseed rows precede the third nonzero seed opening

This is a written exclusion of a physical placement in two maximal-midpoint width-26 charts. It does not exclude all width-26 tableaux, change the real 26–34 interval, or give a new Lean theorem.

## 1. Original-chart ingress and ranks

Take a real, strictly explicit 26-stage Runge–Kutta tableau of ordinary rooted order sixteen. Write \(C=\operatorname{diag}(c)\), \(c=A\mathbf 1\), and use rooted grade \(|\tau|-1\) for the actual pure spaces \(F_j\) and full spaces \(E_j\). The literal first stage is the origin. Suppose the midpoint is maximal, \(f_8=11\), and the actual quadratic reverse seed \(d=2A^{\mathsf T}((1-c)\odot b)-(1-c)^2\odot b\) has nine numerical labels on eighteen physical nonzero sites. Let \(r\) count its fibres with nonzero pooled ordinary \(b\)-weight. We use either of the following remaining high-pooled-rank charts:

* \(r=8\), with the single pooled-dead seed pair containing the literal origin;
* \(r=9\), with no seed overlap at the literal terminal clock \(1\).

The [saturated midpoint](../erk16-width26-saturated-midpoint-eight-labels/README.md), [high pooled-rank disposition](../erk16-width26-maximal-m19-excluded-m18-pruned/README.md), and [terminal-overlap disposition](../erk16-width26-terminal-overlap-closed/README.md) are applied to the original tableau. Here the first reverse seed is zero; \(E_8^\perp=D_6=d\,\mathbb R[X]_{\le5}(c)\), and the literal terminal \(t\) has \(c_t=1\), \(b_t\ne0\), and \(d_t=0\). Each of the nine seed fibres is an opposite-signed pair. The literal origin is seed-supported. There are exactly seven silent (\(b_j=0\)) original offseed axes, whose coordinate span is \(G\); the sole live offseed stage is \(t\). The inherited pure ranks are
\[
  (f_5,f_6,f_7,f_8)=(5,7,9,11).
\]
The [actual midpoint separation](../../lean/RKCert/ReviewedNative/GradedSeparation.lean) gives \((e_5,e_6,e_7,e_8)=(11,14,17,20)\). In the high pooled-rank disposition,
\[
   W_6=F_5+CF_5,\quad \dim W_6=6,\qquad
   W_6+CW_6=G\subset F_7 .
\]
In particular \(W_6\subset F_6\cap G\) has codimension one in \(G\), and \(A W_6\subset F_7\), \(AG\subset F_8\). No hypothetical smaller tableau is used here.

Choose the actual additional \(F_6\) direction \(w\) outside \(G\) supplied by that disposition. For every seed label \(x\), its signed pool
\[
   M_x=\sum_{i\ {\rm in\ the\ seed\ pair\ at}\ x}d_i w_i
\]
is nonzero. Taking these pair reads proves that \(w,Cw\) are independent modulo \(G\), and that \(w,Cw,C^2w\) are independent modulo \(G\). In particular \(F_7=G+\operatorname{span}(w,Cw)\). The ordinary fit \(b\odot w\in D_6\) is paid by \(1+6+8\le16\); thus \(w,cw,c^2w\) have zero ordinary weighted pool on each seed pair, because \(d\) has zero pool on each pair. This does not say that \(b\odot C^2w\) itself is in \(D_6\).

The literal terminal axis belongs to \(E_8\) since \(D_6\) is seed-supported. If \(L_8\) is shifted Legendre normalized at one, its actual scalar/pure decomposition gives
\[
     u=e_t-b_t c\odot L_8'(c)\in F_8 .
\]
Indeed the scalar model \(p\in\mathbb R[X]_{\le8}\) of \(e_t\) has \(p(0)=0\) and \(\int_0^1p(X)X^k\,dX=b_t\) for \(0\le k\le7\), by the paid original pairing at total degree at most fifteen. Integration by parts and the orthogonality of \(L_8\) verify \(p=b_t X L_8'\); testing the difference \(Xq\) against \(q\) proves uniqueness. At a nonzero living seed label \(x\), the actual ordinary weighted pool of \(u\) is \(-b_t x L_8'(x)B_x\), where \(B_x=\sum_{i\ {\rm in\ that\ seed\ pair}}b_i\ne0\). For \(r=8\) in this theorem the excluded pool is precisely at \(0\), so there are eight such nonzero living labels. For \(r=9\) the origin pool is living and there are again eight nonzero living labels. In either case the degree-seven polynomial \(L_8'\) cannot vanish at all eight. Thus \(u\) is independent of the previous ten dimensions by its ordinary pair pool, without invoking signs of the weights or \(u_t\ne0\). We have proved
\[
        F_8=G+\operatorname{span}(w,Cw,C^2w,u).
\]

## 2. Three paid primitive reads have full rank

Let \(i_1<i_2<i_3\) be the first physical openings of three distinct nonzero seed labels \(a_1,a_2,a_3\). The labels are in opening order, not numerical order; none is zero. A seed peer counts as an occurrence of its existing label, not a new opening. All seed predecessors of each of these three receivers have clocks in \(\{0,a_1,a_2\}\), including either physical origin mate if present. For every \(q\in\mathbb R[X]_{\le2}\) set
\[
       p(X)=X(X-a_1)(X-a_2)q(X),\qquad
       Jp(X)=\int_0^X p(s)\,ds .
\]
Use the fixed full original vector \(g(p)\in G\) which equals \(p(c_j)\) at all seven silent offseed coordinates and is zero elsewhere. All other scalar inputs vanish on the strict prefix of each receiver: the seed predecessors are zeros of \(p\), and the terminal is future. Thus
\[
    \left.Ap(c)\right|_{i_1,i_2,i_3}
       =\left.Ag(p)\right|_{i_1,i_2,i_3}.
\]
The [paid forward primitive law](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean) gives \(Ap(c)-Jp(c)\in F_6\) because \(\deg p\le5\). Consequently all three primitive reads are restrictions of actual \(F_8\) vectors by \(AG\subset F_8\).

The linear map \(q\mapsto(Jp(a_1),Jp(a_2),Jp(a_3))\) is an isomorphism. In its kernel the degree-at-most-six polynomial \(Jp\) has double roots at \(0,a_1,a_2\), by \(Jp(0)=0\) and \((Jp)'=p\), and also has the distinct root \(a_3\). The seven roots counted with multiplicity force \(Jp=0\), hence \(q=0\). Since \(G\) vanishes at all seed rows, the displayed four-dimensional quotient of \(F_8\) implies at least two of \(w_{i_1},w_{i_2},w_{i_3}\) are nonzero. Otherwise the three marked \(w\)-columns restrict to a space of dimension at most one and \(u\) adds at most one, contrary to rank three. As the two live \(w\)-reads have distinct clocks, the restriction of \(\operatorname{span}(w,Cw)\) to these three receivers is injective.

## 3. No silent offseed row lies after the third opening

Let \(T\subseteq G\) be the coordinate span of its silent original axes strictly after \(i_3\). Suppose an axis \(e_j\in T\) were outside \(W_6\). Choose a linear functional \(\ell\) on \(G\) with kernel \(W_6\); \(\ell(e_j)\ne0\). For every \(q\), simultaneously fit the whole offseed input vector to \(W_6\) using the same actual axis:
\[
        \widetilde g(p)=g(p)-\frac{\ell(g(p))}{\ell(e_j)}e_j\in W_6 .
\]
This is one linear correction on the input family; there is no row-dependent choice. Strictness gives \((Ae_j)_{i_\nu}=0\) for each receiver. Hence the three \(Jp\) reads now come from \(A\widetilde g(p)-(Ap(c)-Jp(c))\in F_7\), whose restriction to these rows has rank at most two. This contradicts the rank-three bank. Therefore \(T\subset W_6\).

For every \(v\in T\), \(Av\in F_7\) and all three reads vanish by strictness. Their injectivity on the two marked directions forces \(Av\in G\), and causality at every physical row at or before \(i_3\) gives \(Av\in T\). Thus \(AT\subseteq T\). If \(T\ne0\), delete exactly its physical rows and columns. There is no tap from a deleted source into any retained row since \(AT\subseteq T\). Starting with the all-ones leaf, induction over rooted trees therefore leaves every elementary stage weight on retained rows unchanged: \(A\) reads only retained inputs there, and root products are componentwise. All deleted ordinary output weights are zero. Hence every elementary output weight is unchanged at every grade and the smaller strictly explicit tableau still has ordinary order sixteen. The [real floor of 26](../erk16-real-stage-floor26/README.md) gives a contradiction. So all seven silent offseed rows are strictly before the third distinct nonzero seed opening.

## 4. Separate first-row prefix consequence (not used above)

Let \(a=a_1\ne0\), and let \(k\) of the seven silent offseed rows precede the actual receiver \(i_1\). The only other strict predecessors are the literal origin and, possibly, its one clock-zero seed mate. Since \(F_5\subset G\), every seed stage has its nominal scalar elementary profile through rooted size six (grade five). In particular the two zero seed raws agree with each other through size six. In this strict predecessor bank one can delete the mate for a through-size-six output, redirecting every tap from it into a retained row, and its receiver tap, to the earlier literal origin. Induction on child size preserves the relevant original profiles on retained rows, and the possible direct contribution of the deleted row agrees with the literal origin on all these tests. The transformed bank is still strict. No such pooling is applied to the original width-26 tableau.

For any tree \(\tau\) of size \(n\le5\), the grade-\(n\) unary-root stage quantity at \(i_1\) is nominal, hence the receiver's literal row applied to the strict predecessor profile \(\Phi_\tau\) is \(a^n/\tau!\). Divide the bank matrix and the receiver's original (or pooled) tap vector by \(a\). The homogeneous scaling of \(\Phi_\tau\) by \(a^{-(n-1)}\) makes these the full ordinary rooted order-five conditions, not just the bush moments. This bank has \(1+k\) stages. The native [uniform ERK floor](../../lean/RKCert/ReviewedNative/ERKUniform.lean), orders five and seven, gives \(k\ge5\).

If \(w_{i_1}=0\), then every \(F_7\) value at \(i_1\) is zero, so the **unpooled** normalized bank has actual rooted order seven, with at most \(2+k\) stages. The same lower bound forces exactly seven preceding silent rows and the actual zero mate before \(i_1\); these are nine strict predecessors. We do not merge the mate at size seven: its nonzero \(w\) value (the literal origin is zero and the signed \(w\)-pool there is nonzero) shows its genuine grade-six contrast. If the receiver's actual tap to this mate were zero, the same causal pooling of taps inside the strict bank would preserve the retained size-seven profiles (only children of size at most six are used), and the zero direct tap would drop out of the size-seven output read. This would make an order-seven bank of only eight stages. Accordingly that tap must be nonzero in the head-dead survivor. The proof of Sections 1–3 uses none of this additional cutoff or any head-liveness premise at the first row.
