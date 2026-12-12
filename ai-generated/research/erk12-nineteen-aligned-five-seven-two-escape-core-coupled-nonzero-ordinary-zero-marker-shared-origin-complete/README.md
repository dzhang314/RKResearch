# The shared-origin zero marker is impossible: a grade-eight product obstruction

**Theorem.** In the real nineteen-stage aligned full-spread two-escape multiclock core, suppose \(Bv=hP_1(c)\ne0,\ \lambda\mu\ne0,\ N_1=0\) and \(P_1(a)\ne0\) at \(a=c_4=c_5\). Then \(M_3\) cannot share exactly the two distinct roots \(0,a\) with \(F=XD_5\). The new proof concerns the final case \(h_1=0,\ M_3\propto X(X-a)(X-\xi)\), \(F(\xi)\ne0\); it bypasses the previous tenth-stage projection. The [active-origin theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-shared-origin-active-exit/README.md) and [silent fixed-profile theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-shared-origin-silent-fixed-exit/README.md) give the other cases. This is a written characteristic-zero proof; the only new numerical check is a fixed-polynomial nonvanishing, not a native Lean certificate. Unrestricted real ERK12 remains **19–20**.

Write \(p=P_1,\ R=R_3,\ \eta=\lambda/\mu\). Factor \(M_3=X(X-a)D\), where \(D\) is a nonzero degree-one polynomial with sole root \(\xi\), and let \(N=D_5/(X-a)\). Then \(N\) has degree four and \(N(\xi)\ne0\). The [core theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md) gives \(d=d_2e_2\), \(v=Ad\), the exact \(F_6\) basis \(d,vP_3^{\rm space},wP_1^{\rm space}\), and
\[
              v^2=vR(c)+\eta p(c)w,\qquad Bv=hp(c).
\]
At the silent literal origin we have the pure lower marker of the silent fixed-profile proof:
\[
             D_5(c)+e_1-e_{19}=a_d d+v(c-a)D(c).
\]
In particular **at every original position except \(1,2,19\) and the positions at \(a\)** this gives \(D(c_i)v_i=N(c_i)\). This includes a possible nonliteral numerical origin: there the term \(e_1\) is zero. It also gives \(D(c_i)\ne0\) at all these positions, since otherwise \(c_i=\xi\) and \(N(\xi)=0\).

## 1. Count the physical peers at \(a\) and the other active clocks

Let \(H_j(X)=\sum_i h_i v_i^j/(X-c_i)\), \(H=H_0\). The actual marker on the active entries (literal2 and terminal19 are silent) and the true scalar moments give \(H_1=(N/D)H,\ H_2=(N/D)^2H\). In particular \(H\ne0\): if its pools all vanished, every active label would lie among the at most four roots of \(M_3,p\), since away from those roots the original marker and square fix \(v,w\), allowing only a singleton active local row. The true zero scalar moments of \(h,hv,hw\) would force all three pools to be zero at each of those at most four labels. A nonzero localized \(h\)-row would then annihilate all its local features \(1,d,v,w\), impossible by the full local \(E_6\) rank. The decay \(H_2=O(X^{-5})\) and \(N/D\) of growth order three show that \(H=O(X^{-11})\). No active entry is at \(\xi\); thus \(H_2\) is analytic there and \(H\) has a zero of order at least two. It follows that \(H\) has at least thirteen distinct poles.

At \(a\), stages 4 and 5 already have distinct active nonzero cubic values. In fact \(v_4\ne0,w_4=0\) and \(v_5\ne v_4,w_5\ne0\); the square and \(p(a)\ne0\) give \(v_5\ne0\), and \(Bv=hp(c)\) prevents one of their two weights from vanishing unless both vanish. The only nonorigin site with both weights zero is literal2. Since \(p(a)\ne0\), the local non-dirty features there are \(1,v,w\) with \(w=v(v-R(a))/(\eta p(a))\), so at most three such positions are present. By the Cauchy identities their first three \(v\)-moments match a mass at the regular point \(N(a)/D(a)\). A zero mass would force all active weights zero by Vandermonde. Exactly two distinct active values cannot realize those moments: apply their monic quadratic to the moments to force the point onto one of the two roots, and then the other weight must vanish. Thus there are exactly three active non-dirty positions at \(a\), and no other non-dirty positions there.

Of the at least thirteen poles of \(H\), remove the one at \(a\) and, if present, the label of the sole root of \(p\). There remain at least eleven distinct labels, each with an actual active entry away from \(1,2,19,a\) at which \(v\ne0\) (by \(Bv=hp(c)\)). A nonliteral numerical origin, if among these, is a valid entry for the displayed lower marker.

## 2. Determine enough of the true eighth-grade pure space

Let \(P_m^{\rm space}\) denote the scalar polynomials of degree at most \(m\), and use \(J_0\) for integration from zero. The [actual two-escape ranks](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md#1-the-entire-clock-filtration-of-the-backward-flag) give \(\dim F_8=12\) and the independent nine-dimensional lower band
\[
        F_6+CF_6=\mathbb R d\oplus vP_4^{\rm space}\oplus wP_2^{\rm space}.
\]
All of \(\mathbb R d+vP_5^{\rm space}+wP_3^{\rm space}\) lies in \(F_8\) by true clock marking. We show its dimension is at least ten.

Consider a relation \(\alpha d+vP(c)+wQ(c)=0\), \(\deg P\le5,\deg Q\le3\). The second coordinate gives \(\alpha=0\). At \(a\) the relation holds on the three distinct values of \(v\), with \(w=v(v-R(a))/(\eta p(a))\); the resulting quadratic has three distinct roots, so \(P(a)=Q(a)=0\). At the eleven labels identified above divide by the original nonzero \(v\) and use the marker and square. The polynomial
\[
              \eta p D P+(N-DR)Q
\]
vanishes there. Its degree is at most seven, so it vanishes identically. Since \(E=N-DR\) satisfies \(E(\xi)=N(\xi)\ne0\), \(D\) divides \(Q\). Thus all actual relations are parametrized injectively by a polynomial \(L_0\) of degree at most one:
\[
              Q=(X-a)D L_0,\qquad P=-(X-a)E L_0/(\eta p).
\]
If \(p\) is nonconstant and does not divide \(E\), then \(p(a)\ne0\) forces \(p\mid L_0\), leaving at most one dimension. If \(p\) is nonconstant and divides \(E\), a two-dimensional actual kernel would contain \(L_0=1\), giving \(\deg P\le4,\deg Q\le2\), contrary to the **independent lower band** above. If \(p\) is constant and \(\deg E=4\), the degree cap on \(P\) forces \(L_0\) constant; when \(\deg E\le3\), a two-dimensional kernel again gives the prohibited \(L_0=1\) lower-band relation. Thus the actual kernel has dimension at most one, as claimed.

The two genuine pure polynomials \((J_0F)(c)\) and \(C(J_0F)(c)\) belong to \(F_8\) by the terminal alias and clock marking. They are independent modulo the band just counted. Indeed, suppose \((J_0F)(c)L(c)\) is in that band, with \(L\) affine. At terminal19, \(d,v,w\) vanish and \(J_0F(1)=1/42\), so \(L(1)=0\). At \(a\) the band must equal the same scalar \((J_0F)(a)L(a)\) at three distinct cubic values. Its expression in those values is a polynomial of degree at most two with zero constant term, by \(p(a)\ne0\) and the original square. Hence that scalar is zero. The replay checks \((J_0F)(a)\ne0\) at all five simple fixed labels, so \(L(a)=0\). Since \(a\ne1\), \(L=0\). This supplies at least twelve pure eighth-grade directions; equality with the actual dimension proves
\[
 F_8=\mathbb R d+vP_5^{\rm space}+wP_3^{\rm space}
                       +(J_0F)(c)P_1^{\rm space}.
\]

## 3. The true product supplies too many zeros

The genuine rooted-product vector \(v\odot w\) belongs to \(F_8\) (its grade is \(3+5\)). By the preceding description it has the form \(\alpha d+vP(c)+wQ(c)+(J_0F)(c)L(c)\) with \(\deg P\le5,\deg Q\le3,\deg L\le1\). Away from \(1,2,19,a\), multiply this original identity by \(\eta p(c_i)D(c_i)^3\) and use the lower marker and the square. The result says the following polynomial vanishes at every one of those thirteen physical labels:
\[
 N^2 E-\eta p N D^2P-N E D Q-\eta p D^3 (J_0F)L .
\]
In particular this multiplication **does not divide by \(p(c_i)\)**. Its degree is at most twelve, and its value at \(\xi\) is \(N(\xi)^3\ne0\).

If \(p(c_i)\ne0\), the lower marker and square fix \(v_i,w_i\), so no two of the thirteen positions have that same label (full local rank). If \(p(c_i)=0\) and \(v_i\ne0\), then \(b_i=0\); there is at most one such nonorigin site besides the already removed literal2, by the [actual ordinary-zero plane bound](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-shared-origin-silent-fixed-exit/README.md#1-the-shared-numerical-origin-needs-its-own-chronology). This also applies to a nonliteral numerical origin. The only remaining collision is therefore two sites at the sole root \(u\) of \(p\), with \(v_i=0\) and different \(w_i\); local rank excludes a third. Then the product representation evaluated there gives \(Q(u)=0\) and \((J_0F)(u)L(u)=0\). As \(N(u)=0\) as well, every term of the displayed polynomial has a double zero at \(u\). Thus in all cases it has at least thirteen real zeros counted with multiplicity. This contradicts its nonzero degree-at-most-twelve calculation.

The fixed-polynomial replay uses simple split 1697 to check that \((J_0F)(a)\) is nonzero for each possible \(a\); its evaluation at 1 is computed rationally. No root-isolation approximation, stage-candidate specialization, or polynomial projection in a free scale is used.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
