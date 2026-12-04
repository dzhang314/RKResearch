# The maximal width-26 zero-pool chart has at most eighteen physical seed sites

Let a real strictly explicit 26-stage tableau have ordinary rooted order sixteen and \(f_8=11\). Use the [saturated midpoint](../erk16-width26-saturated-midpoint-eight-labels/README.md) and [zero-pool census](../erk16-width26-maximal-zero-pool-eight-nine/README.md). Write \(n\) for numerical labels on the actual nonzero quadratic reverse seed \(\mathbf d\), \(m\) for its physical sites, \(r\) for seed fibres with nonzero pooled ordinary output weight, and \(z,h\) for the silent and live offseed physical counts. Assume \(n\le14\), so every seed \(\mathbf d\)-pool is zero and \(n\in\{8,9\}\). Then \(m\le18\). At \(m=18\) the remaining exact possibilities satisfy:

* \(n=8\): \(2\le r\le5\), and every enlarged seed fibre is living.
* \(n=9\): either \(3\le r\le5\), or \(r=8,9,\ z=7,\ h=1,\ (f_5,f_6,f_7)=(5,7,9)\). In the latter case the genuine additional grade-six seed trace has nonzero signed \(\mathbf d\)-pool at all nine labels.

No statement is made here about \(n\ge15\), or about the smaller physical counts \(m=16,17\) when \(n=8\). This is not an exclusion of 26 stages.

## 1. A forward target lemma and exclusion of nineteen physical sites

If a clock-invariant coordinate space \(G\) carried by silent original sites satisfies
\[
                  F_5\subseteq G\subseteq F_6 ,
\]
then \(f_6\ge f_5+3\). In fact apply the [paid arbitrary-target forward Hermite gain](../erk-native-paid-reverse-clock-gain/RKPaidOrderedNodalGain.lean) to \(U=G\) and
\[
 Z=G+AG+\operatorname{span}\left\{
          A P(\mathbf c)-\left(\int_0^X P\right)(\mathbf c):
                                  \deg P\le5\right\}.
\]
Every actual primitive discrepancy here belongs to \(F_6\) by the [paid primitive law](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean). Also \(A F_5\subset F_6\), so \(\dim Z\le f_6+\dim G-f_5\), paying only for the images of extra domain vectors of \(G/F_5\). For \(r_{\rm Hermite}=3\) the primitive input degree bound is precisely five. At least three failed nonzero clock blocks are present: the actual order-sixteen scalar quadrature ensures at least eight distinct numerical live clocks, and a site on such a clock with nonzero individual weight is outside \(G\)'s support, so \(G\) cannot match the constant there. At most one such numerical clock is zero. Thus the genuine gain gives \(\dim Z\ge\dim G+3\), proving the claim. It needs no weighted model on these newly tested rows.

At \(n=9,m=19\) the previous census earns \(f_5=5,\ f_6\le7\), and \(F_5+C F_5\) equals the actual invariant space \(G\) of the six original nonorigin silent offseed axes. This \(G\) belongs to \(F_6\). The target lemma contradicts \(f_6\le7\). This excludes both earlier \(f_6=6,7\) survivors without using their additional signed-pool conditions.

## 2. At eighteen physical sites, exclude \(r=6\) and reduce \(r\ge7\)

We use \(\dim E_8=20,\ L_6=E_8^\perp=D_6\), where \(D_j=\mathbf d\mathbb R[Y]_{\le j-1}(\mathbf y)\). The previous census proved
\[
        h+r\ge9,\qquad 5\le f_5\le z+\max(0,6-r).
\]
At \(m=18\) there are eight offseed sites. If \(r=6\) then \(z=5,\ h=3\); for \(r\ge7\) we still have \(z\ge5,\ h\ge1\). In all these cases \(F_5\) is supported on the silent offseed axes.

The following grade-six trace bound will be used. The row \(\mathbf d\odot\mathbf f\) of any original \(\mathbf f\in F_6\) is in the terminal-zero part of \(E_7^\perp\), of dimension \(17-f_7\). The fit on actual seed sites, after division by the nonzero \(\mathbf d\)-entries, thus lies in a space of dimension at most \(17-f_7\) containing the uniform polynomial evaluations through degree six from \(D_7\). The \(r\) weighted fibre tests vanish on the actual \(F_6\) trace because \(\mathbf b\odot F_6\subseteq D_6\), whose signed pools on the seed are zero. Their rank on the uniform degree-six evaluations is \(\min(7,r)\), since they are ordinary polynomial evaluation times a nonzero \(\mathbf b\)-pool at each living label. Consequently
\[
     f_6\le z+(17-f_7)-\min(7,r).
\]
Here the kernel of the actual seed restriction is supported on the \(z\) silent offseed coordinates, since live offseed sites kill \(F_7\). If any counted silent coordinate is the literal origin, one may subtract that one axis from the kernel bound.

If \(z=5\), \(F_5\) is the invariant five-axis space. The outgoing gain at grade five forces \(f_6\ge8,\ f_7\ge9\); the trace bound, with \(r\ge6\), instead gives \(f_6\le7\). This excludes \(r=6\) and all \(z=5\) cases at \(r\ge7\). If the active offseed silent axis space has rank six (either \(z=6\), or \(z=7\) with a silent offseed origin), \(F_5\) cannot be invariant: otherwise \(f_6\ge8,\ f_7\ge9\), but the trace bound with kernel at most six and \(r\ge7\) gives \(f_6\le7\). Thus \(f_5=5\), its clock advance fills that invariant six-axis space, and \(f_7\ge9\) by the grade-six outgoing gain from that space. Again \(f_6\le7\) by the trace bound. Section 1 excludes this case.

Therefore the only \(r\ge7\) candidate has \(z=7,\ h=1,\ r\ge8\), with all seven silent offseed axes away from the origin. Write \(G\) for their invariant coordinate space. For \(n=8\) the previous theorem gives \(f_7\le8\). For \(n=9\), the bound is \(f_7\le9\): if \(f_7=10\), \(L_7\) must be the terminal-zero annihilator of rank seven \(D_7\). Thus \(ND_6\) and \(\mathbf r_7\) belong to \(D_7\subset D_9\). The reverse four-dimensional gain with \(U=D_9\) and \(Z=D_9+ND_9+\mathbb R\mathbf r_7\) then contradicts the upper gain of three, because only the three domain dimensions of \(D_9/D_6\) can contribute. All its primitive through-degree-seven credits are paid in that target.

In either label count, if \(f_6\ge8\) then \(f_7=9,\ f_6=8\). The trace bound before adding the offseed kernel gives rank at most one on the seed, so \(G\subset F_6\). Its outgoing gain of three implies \(f_7\ge10\), contradiction. Hence \(f_6\le7\). Invariance of \(F_5\) would imply \(f_6\ge8\), and \(f_5\ge6\) with a strict clock advance would give \(G\subset F_6\) (any rank-eight advance does not fit in \(G\)). Therefore \(f_5=5\) and \(W_6=F_5+CF_5\) has rank six, since rank seven likewise gives \(G\subset F_6\). If \(W_6\) were invariant, Section 1 applied to it would give \(f_6\ge8\). Thus the next mark fills \(G=W_6+C W_6\subseteq F_7\).

Repeat Section 1's arbitrary-target gain at three failed nonzero blocks with \(U=G\), now in grade seven. Its target \(G+AG+\delta_{\le5}\) has dimension at least ten and at most \(\dim(G+F_6)+(7-5)\), because \(A F_5\) and the degree-at-most-five discrepancies are in \(F_6\). If \(f_6=6\), then \(F_6=W_6\subset G\) and the upper bound is nine, impossible. Hence \(f_6=7\) and its seed restriction is a line (it cannot be wholly inside \(G\)). If \(f_7=8\), \(F_7=G+\mathbb R\mathbf w\) with \(\mathbf w\) a representative of the new seed line in \(F_6\). Since \(C\mathbf w\in F_7\), subtracting the silent offseed part shows that its nonzero seed part is supported at one numerical clock. Then \(F_7\) is clock-invariant, so outgoing four-dimensional gain gives \(f_8\ge12\), contradiction.

This excludes the entire \(n=8,r\ge7\) case. At \(n=9,r\ge7\), it gives \((f_5,f_6,f_7)=(5,7,9)\) and \(r=8,9\). The actual row \(\mathbf d\odot\mathbf w\) of the line from \(F_6\) is outside \(D_7\): a uniform degree-six seed trace would vanish at the \(r\ge8\) live labels, hence be zero. It lies in the terminal-zero \(E_7^\perp=L_7\) of rank eight. This \(L_7\) has its unique direction modulo \(D_7\) genuinely outside \(D_9\); otherwise the same \(D_9\) gain argument would apply even at rank eight, since \(ND_6\subset L_7\subset D_9\) and \(\mathbf r_7\in D_9\). There are exactly nine opposite signed seed pairs. Any seed-supported row with zero pools would be in \(D_9\). Thus the actual row \(\mathbf d\odot\mathbf w\) has nonzero signed pools, which annihilate scalar moments through degree seven on nine distinct labels. They are a nonzero barycentric vector and every one of the nine entries is nonzero.

## 3. The small pooled-rank case at eighteen sites

It remains in this section to treat \(r\le5\). The two rank inequalities with \(k=8\) force \(f_5=5,\ z=r-1,\ h+r=9\), so \(r\ge1\). They also force both the kernel on the silent offseed axes and the full uniform seed trace of degree at most five vanishing at the \(r\) living fibre labels. More precisely the restriction kernel has dimension at most \(z\), the trace bound is \(6-r\), and their sum is five, exactly the actual rank. Consequently \(F_5\) contains the individual silent offseed axes, and subtracting these axes from a lift gives the pure seed-supported representatives of the entire indicated polynomial space. The original origin cannot be offseed silent (pure anchoring would lose a kernel dimension), nor in a dead seed class (the monic hull of the living seed labels is an allowed polynomial and is nonzero at that dead clock).

Every pooled-dead seed site is actually individually silent in this case. Write \(J(X)\) for the hull of the \(r\) living seed labels in reflected clocks. For each of the actual \(F_5\) fits \(Q_j=J(X)X^j,\ 0\le j\le5-r\), its \(\mathbf b\)-weighted row is \(\mathbf d P_j(\mathbf y)\) with \(\deg P_j\le3\). This bound uses two true \(C\)-marks into \(F_7\), comparing at at least eight actual seed labels. On each living seed label \(Q_j=0\), hence \(P_j=0\) there as well. Thus \(P_j=0\) immediately if \(r>3\). Otherwise write \(P_j=J S_j\), \(\deg S_j\le3-r\). At every dead label \(Q_0=J\ne0\), so on every physical site there \(\mathbf b/\mathbf d=S_0\). Hence \(S_{j+1}=X S_j\) at all \(n-r\) distinct dead labels; the difference of degree at most \(4-r<n-r\) is zero identically. The final \(j=5-r\) and degree cap \(3-r\) force \(S_0=0\). The same conclusion holds when \(r>3\) by \(P_0=0\). This proves the individual silence, not just zero pooled weight.

Let \(G\) be the coordinate algebra spanned by all these dead seed-fibre indicators and the silent offseed axes. It is actually generated by the uniform marks of \(F_5\) through grade \(n-1\): the polynomial multiples of \(J\) through degree \(n-1\) give arbitrary values on the \(n-r\) dead labels. It has rank \(n-1\), belongs to \(F_8\), and contains a rank-seven actually marked subspace in \(F_7\) (all of \(G\) when \(n=8\)). All its physical sites are silent and disjoint from the literal origin.

There cannot be a nonuniform \(\mathbf v\in F_8\) supported on \(G\)'s discarded physical sites. Indeed project to the other physical rows with \(\Pi\), so \(G,\mathbf v\) disappear. Then
\[
       \dim\Pi(F_8+A G)\ \le\
          11-(\dim G+1)+(\dim G-7)=3 ,
\]
because \(G+\mathbb R\mathbf v\) is killed and the seven true \(F_7\) directions in \(G\) already advance into \(F_8\). On the other hand choose the first occurrences of four distinct nonzero clocks among the retained rows; they exist by ordinary quadrature. For any polynomial equal to the hull of zero and the first three of those clocks times an arbitrary cubic, the scalar inputs on earlier retained rows at all four receivers vanish. Its discarded inputs are actual vectors of \(G\). The primitive identity, with scalar input degree at most seven, puts the four scalar primitive values in the projected target. These values have rank four: a polynomial primitive of degree at most eight with zero values at the four nonzero clocks has double roots at the first three and at zero, and at least a simple root at the fourth, which is nine roots with multiplicity. This contradicts the rank-three target. No collapsing of physical rows within a live fibre is used in choosing the chronological first occurrences.

Such a contrast would exist if any dead seed fibre were enlarged: on that entirely silent block, its nonzero signed \(d\)-linear functional has a kernel of dimension at least two including the constant. A nonconstant kernel vector, extended by zero, lies in \(E_8\) since \(E_8^\perp=D_6\), and in \(F_8\) by its zero original anchor and zero weighted scalar tests. A contrast would also exist at seven or more dead labels: take any seven of them, choose the nonzero barycentric masses with moments zero through degree five, and realize each mass on one original nonzero \(d\)-site of its fibre. The extended vector is again in \(E_8\) and pure by the same argument, and is not uniform on its fibres. Thus \(n-r\le6\), and all enlarged seed fibres are living. This leaves \(r=2,\ldots,5\) for \(n=8\), and \(r=3,\ldots,5\) for \(n=9\), concluding the stated pruning.

The case dispositions use only original written and pinned paid identities. They are not an end-to-end Lean exclusion of a new stage count.
