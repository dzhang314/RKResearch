# M6-double, two reverse cores: non-C(2) zero-pool reduction to one low forward rank

**Theorem (scoped reduction).** For the real ordinary twenty-stage order-fourteen M6-double tuple
\[
                 (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,17,18,19,20),
                         \qquad \dim U_r=2,
\]
assume all numerical pools of the escaping reverse head are zero. The C(2) case is already [completely excluded](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-zero-c2-complete/README.md). Every remaining non-C(2) tableau must have exactly seven actual raw supported head labels, forward invariant-core dimension three, and actual third pure rank two. At most one dirty label can be outside the seven contributing nonterminal ordinary labels. If the genuine grade-seven extra scalar \(L_7\) line is absent, the lower forward flags are necessarily
\[
 F_3\subsetneq U_f,\quad \dim F_3=2,\quad CF_3\subset F_3,
            \qquad F_4=F_3+\mathbb Rh,\quad F_5=F_3+h\mathcal P_1
\]
for a genuine grade-four head lift. If that extra line is present we make no full-refund exclusion here. This is a reduction of the surviving non-C(2) zero-pool cell, not a complete exclusion of it or a stronger unrestricted stage bound.

The new point is that **zero numerical pools give all localized third-grade pure components in the forward invariant core** even though the reverse core is not contained in grade four. This requires no joint-amplitude hiding assumption from the adjacent M4 gain.

## 1. The actual high bands and pointwise terminal mesh

Use the [actual M5/M6 reverse ingress](../dirk14-width-twenty-marked-full-eleven-m5-m6-reverse-ingress/README.md) and [raw-prefix theorem](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-raw-prefix/README.md). Grades are rooted order minus one. In original forward coordinates write \(C=\operatorname{diag}(\mathbf c)\), with \(M_j=\operatorname{Ann}E_{13-j}\) and the terminal-zero cut \(M_7^0\). The original terminal has \(c_s=1,b_s\ne0,Ae_s=0\), \(e_s\in E_7\setminus E_6\), and \(F_6\) is terminal-zero. The genuine signed flags in the present two-core M6 gain are
\[
 \begin{gathered}
 d=D_3\ne0\text{ is clock-local},\quad M_3=\mathbb Rd\subset U_r,\quad
 M_4=\mathbb Rd+\mathbb Rq,\quad M_5=\mathbb Rd+q\mathcal P_1,\\
 M_6=U_r+q\mathcal P_2,\qquad
 M_7^0=U_r+q\mathcal P_3 .
 \end{gathered}
\tag{1}
\]
Here \(q\) is a genuine grade-four escaping head lift; its orthogonal lift \(q_\perp\perp U_r\) may be used in the last two bands. These differ by a member of the local sum-zero \(U_r\), hence have identical numerical pools, all zero by premise. Keep the actual grade-four lift when using low products. The orthogonal head has at least five distinct raw supported numerical labels (the genuine one-exit support guard in the ingress). Denote the number of those labels by \(n\).

The common high forward argument of §1 of the [eight-label zero-pool proof](../dirk14-width-twenty-marked-full-eleven-m5-m6-corefree-eight-zero-complete/README.md), independent of its lower reverse ranks and corefreeness, gives
\[
 \begin{gathered}
 f_6=6,\quad F_7=G_7+\delta\mathbb R L_7(\mathbf c),\quad
 \dim G_7=7,\quad G_7=F_6+CF_6,\quad\delta\in\{0,1\},\\
 E_7=\mathcal P_7(\mathbf c)\oplus G_7,qquad
 F_6=U_f+h\mathcal P_{5-z},\quad G_7=U_f+h\mathcal P_{6-z},
                       \quad z=\dim U_f .
 \end{gathered}
\tag{2}
\]
For clarity, the scalar/pure grade-seven rank relation gives the possible extra \(L_7\) line, nonzero at the literal terminal when present. If \(F_6\) were invariant, project out its localized pure rows and use the actual degree-six scalar family \(x(x-a)(x-b)(x-t)\mathcal P_2\) at its first three distinct nonzero base-live debuts: its three independent scalar primitive evaluations cannot fit the at most two exterior dimensions. Thus its genuine clock gain is one into the rank-seven terminal-zero \(G_7\), independent of the extra scalar line. If \(G_7\) were invariant, the same projection with the one cut that the omitted component belongs to \(F_6\) would leave a two-dimensional scalar family with independent primitive evaluations and at most one exterior scalar line. This is impossible. These pay real symmetric one-exit compression including the lower clock caps \(F_j\subset U_f+h\mathcal P_{j-1-z}\) for \(j\le6\). No higher ordinary unit gain is claimed.

For a local terminal-zero vector \(w\), the exact high-band criterion is
\[
 w\in U_f\quad\Longleftrightarrow\quad
             w\perp U_r,\quad q_\perp^{\mathsf T}w=0,\quad
                                      b\odot w\in U_r .
\tag{3}
\]
This was proved in §4 of the raw-prefix theorem using only the common high bands, not C(2): the actual localized \(b w\) of a pure grade-six local vector is in \(M_6\), so its head component is zero by the support comparison over the other at least four head labels. Conversely the first two conditions put \(w\in E_6+\mathbb R e_s\), and pairing with \(b(1-c)p(c)\), \(\deg p\le6\), uses the last condition and positive scalar Gram to clear its scalar degree-six part. Terminal zero clears the terminal part. Hence it is truly pure grade six and localized. This remains valid with \(\delta=1\).

The same local support comparison says the annihilator of the local \(E_7\) trace is exactly the localized \(U_r\). Choose \(h\perp U_f\) in (2). On a \(q_\perp\)-free fibre its localized component satisfies (3) (use the actual \(b\odot h\in M_6\)), hence vanishes by orthogonality. At a raw supported fibre its local product \([q_\perp h]_\xi\ne0\); otherwise the localized nonzero \(q_\perp\)-row would annihilate the whole local trace (scalar unit, local \(U_f\), head) and belong to \(U_r\), contrary to its orthogonality.

By (2) the true terminal axis has expression
\[
          e_s=H_s(\mathbf c)+u_s+hR(C),\qquad\deg H_s\le7,
                  \quad H_s(1)=1,\quad u_s\in U_f .
\]
Pair with each localized supported \(q_\perp\)-row; its numerical pool is zero and it kills the localized \(U_f\) and terminal, so \(R\) vanishes at all those labels. At the other fibres \(h=0\). Thus **pointwise** \(hR=0\), even if the polynomial \(R\) itself is not known identically zero. We obtain
\[
                           e_s=H_s(\mathbf c)+u_s .
\tag{4}
\]
The nonterminal indicator at any numerical fibre not a root of \(H_s\) is therefore in \(U_f\), including nonterminal copies of clock one (the literal terminal removed). Its ordinary pool is zero. There must be at least seven contributing labels away from one by the positive integral of \((1-x)\) times the squared hull of any purported at most six such labels, of degree at most thirteen. Thus \(H_s\) has exactly seven distinct roots, all contributing nonterminal ordinary labels. The rest of the ordinary pooled quadrature is at the literal terminal. The actual scalar degree-seven pure pairing gives orthogonality of \(H_s\) to \(\mathcal P_5\) under \((1-x)dx\). Unlike in the C(2) case, we do not assume \(H_s(0)=0\) or fixed Lobatto roots.

## 2. Exact label count and localized low pure directions

Let \(d_\xi\) be the number of nonterminal physical rows at clock \(\xi\), and \(k_\xi,z_\xi\) the ranks of the localized reverse and forward invariant cores. All these cores and the head vanish at the literal terminal. The rank of the local \(E_7\) trace is exactly \(d_\xi-k_\xi\) by the local annihilator above. The trace is spanned by the local \(U_f\), unit and head. The unit is in \(U_f\) precisely at a noncontributing numerical fibre, by (4) and its pure ordinary-zero pairing (use the nonterminal fibre at clock one). The head vanishes at a raw head-free fibre and adds one independent dimension at a supported fibre because the local \(q_\perp\) kills the unit and \(U_f\) but not the head. Hence the exact physical count is
\[
 d_\xi-k_\xi=z_\xi+
       \mathbf1_{\xi\text{ dirty}}+
       \mathbf1_{\xi\text{ contributing ordinary nonterminal label}}.
\]
Summing gives
\[
                         19-2=z+n+7,\qquad z=10-n .
\tag{5}
\]

Here \(6\le n\le8\). For the lower bound enlarge to the invariant local sum-zero space of dimension \(2+n\) consisting of \(U_r\) and all localized \(q_\perp\)-rows. It contains both genuine \(M_6,M_7^0\). Project along it; the degree-six anchored three-detector family on the first three nonzero base-live labels has dimension three, and the condition that the omitted component belongs to \(M_6\) imposes at most \((2+n)-5\) linear cuts. If \(2+n\le7\) a nonzero scalar family member survives, with zero projected error because the omitted advance then belongs to \(M_7^0\); its three primitive evaluations cannot vanish by the four-double-root count. Thus \(n\ge6\). For the upper bound, every dirty fibre has at least \(k_\xi+2\) nonterminal physical rows, because its local sum-zero space contains the independent \(k_\xi\) core and its nonzero sum-zero orthogonal head. Every other nonempty fibre has at least \(k_\xi+1\). Therefore \(19\ge 2+2n\), so \(n\le8\). This uses no lower-grade hiding.

Now take any actual \(f\in F_3\). We have \(b\odot f\in M_3=\mathbb Rd\) by the genuine grade-thirteen pairing. Also **the actual grade-four lift** \(q\odot f\in M_7^0\) since the tested grade-six stage tree product costs at most nine before pairing with \(q\), and its terminal is zero. Every vector in \(M_7^0=U_r+q\mathcal P_3\) has zero numerical pools under the premise. Thus at every physical clock the local product \([qf]_\xi=0\). Since \(f\) is orthogonal to the localized \(U_r\), the local pairing with \(q_\perp\) also vanishes. Together with the local \(b f\in U_r\) and local orthogonality to \(U_r\), criterion (3) now puts **each localized component** of \(f\) in \(U_f\). In particular
\[
                             F_3\subset U_f .
\tag{6}
\]
The crucial local zero pairing follows from the true M7 product and zero numerical pools, not from an unearned invariance of \(U_r\) under multiplication by \(f\).

Since failure of C(2) gives \(f_3\ge2\), the possibilities in (5) are \(n=6,z=4\), \(n=7,z=3\), or \(n=8,z=2\).

## 3. Exclude the six- and eight-label allocations

When \(n=6,z=4\), the forward caps from (2) give \(F_4\subset U_f\), \(F_5\subset U_f+\mathbb Rh\), and \(f_4\ge3,f_5\ge4\). An invariant \(F_4\) has actual outgoing pure gain at least two, by projection along it and the degree-four two-detector family \(x(x-a)(x-b)\mathcal P_1\). Thus \(f_4=4\) is impossible (it would require \(f_5\ge6\)), so \(f_4=3\). If \(f_5=4\), noninvariance of \(F_4\) gives \(F_4+CF_4=U_f\subset F_5\); if \(f_5=5\), the full cap gives the same inclusion. Therefore the full grade-five refund \(U_f\subset F_5\) is earned.

In the actual forward numerical projection along \(U_f\), write \(T,\beta,g\) for matrix, scalar base and head. Its ordinary scalar moments transfer with the projected linear weight functional because all localized pure directions annihilate ordinary weights. Causally compress any dependent local \((\beta,g)\) pairs (their linear same-clock reconstruction preserves the scalar and marked inputs and outputs). The genuine omitted correction advances from \(U_f\subset F_5\) into \(F_6\). Thus the first law is fully affine, and the true degree-six and marked advances are
\[
\begin{aligned}
 T(\beta p)-\beta Jp&\in g\mathcal P_1&&(\deg p\le5),\\
 T(\beta p)-\beta Jp&\in g\mathcal P_2+\delta\mathbb R\beta L_7&&(\deg p\le6),\\
 Tg,\ T(Cg)&\in g\mathcal P_2+\delta\mathbb R\beta L_7 .
\end{aligned}
\]
The marked lifts \(h,Ch\) are true grade six. These are exactly the numerical input of §3 of the [complete non-C(2) full-affine origin proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-nonc2-zero-complete/README.md). Its argument uses only preserved scalar moments, triangularity and independent local pairs, which we have just paid (it does not need the original reverse corefree premise). The unanchored degree-five family forces a base-live zero before the third proper debut, the anchored affine family clears every preceding extra and the zero head, and Vandermonde makes the zero row itself zero. Its evaluation kills the possible scalar \(L_7\) line. The resulting full-affine bank is impossible by that proof. This excludes \(n=6\).

When \(n=8,z=2\), non-C(2) and (6) give \(F_3=U_f\). Since there are only seven contributing nonterminal ordinary labels, some dirty numerical fibre lies outside them. Its nonterminal indicator \(I_\xi\) is in \(U_f=F_3\) by (4). Then the true product \(q\odot I_\xi\in M_7^0\) is localized, so its head component in (1) must be zero (at least seven other supported labels, degree at most three). Thus it lies in \(U_r\). Subtract the localized difference between the actual grade-four lift and orthogonal lift; the nonzero localized \(q_\perp\)-row would then belong to \(U_r\), impossible by orthogonality. This excludes \(n=8\), including nonterminal dirty copies of clock one.

## 4. The only surviving seven-label cell

We have \(n=7,z=3\). If \(f_3=3\), (6) gives \(F_3=U_f\). Strict growth and the genuine forward caps force
\[
                F_4=U_f+\mathbb Rh,qquad F_5=U_f+h\mathcal P_1 .
\]
Project causally along the genuine core. The actual omitted advance lies in \(\pi F_4=\mathbb Rg\) because \(U_f=F_3\), so the true low signed primitive bank is
\[
\begin{array}{c|ccc}
\deg p\le&3&4&5\\\hline
T(\beta p)-\beta Jp\text{ belongs to}&\mathbb Rg&g\mathcal P_1&g\mathcal P_2
\end{array}
             \qquad Tg\in g\mathcal P_1,\quad T(Cg)\in g\mathcal P_2 .
\]
This is precisely the width-independent four-proper-debut contradiction of §2 of the [actual two-core four-debut proof](../dirk14-m4-two-core-chronology/README.md): the scalar degree-three hull has constant primitive error and affine commutator, scalar degree four has quadratic commutator, and the genuine degree-four/constant and degree-five/affine marked banks have affine/quadratic output error, respectively. Its four-debut argument requires only these low laws, actual triangularity, enough proper base-live labels by exact scalar moments, and the literal prefix handling of repeated/zero-base rows. It neither uses scalar degree six nor the possible \(L_7\) extra at grade seven. Thus this bank is impossible in both values of \(\delta\). We conclude \(f_3=2\).

For any \(f\in F_3\), (6) makes its support use at most the three distinct clocks supporting the whole localized \(U_f\). The true \(q\odot f\in M_7^0\) has a cubic head polynomial, zero at the other at least four raw supported labels, since there the nonzero localized orthogonal head cannot be cancelled by \(U_r\). Therefore \(q\odot f\in U_r\). For every dirty off-grid nonterminal fibre its indicator lies in \(U_f\) by (4). The images of any such distinct indicators in \(U_f/F_3\) are independent: if a linear combination belonged to \(F_3\), its product with the true grade-four lift would belong to \(U_r\), and localizing would put each nonzero coefficient's localized orthogonal head in \(U_r\), contradiction. Since \(\dim(U_f/F_3)=1\), at most one dirty label is outside the seven contributing nonterminal ordinary labels.

Finally if \(\delta=0\) the full refund \(U_f\subset F_5\) is impossible. In that case \(f_5=5\): if \(F_4=U_f\), the invariant outgoing degree-four two-detector forces \(f_5\ge5\); otherwise the actual head in \(F_4\subset U_f+h\) and its clock advance already supply both independent mark directions in \(F_5/U_f\). Thus \(F_5=U_f+h\mathcal P_1\). Projection gives exactly the impossible [universal M5 quadratic-to-cubic bank](../dirk14-width-twenty-marked-full-eleven-m5-two-reverse-core-complete/README.md), with scalar degree at most five quadratic, degree six cubic, and the true marked \(g\mathcal P_1,g\mathcal P_2\) advances into degrees two and three. The omitted correction is in \(\pi F_6=g\mathcal P_2\), the whole true \(F_7=G_7\) yields the cubic bound, and the scalar and mark summation moments required by that bank transfer under the fixed projected ordinary linear functional (pure marked moments through at least degree six). That proof uses summation only through positive exact scalar polynomial integrals and zero marked moments, so the arbitrary projected weight functional is valid. It is not asserted that the uniform coordinate sum is the forward weight. Consequently \(f_4=3\) with \(F_4\ne U_f\), since its cap \(U_f+h\) or an invariant full fourth would give the full refund. We have \(F_4\cap U_f=F_3\), so \(CF_3\subset F_4\cap U_f=F_3\). choosing its genuine head lift yields \(F_4=F_3+\mathbb Rh\), and since the full fifth refund is forbidden, strict growth and the clock advance force \(F_5=F_3+h\mathcal P_1\). These are the stated additional surviving flags for \(\delta=0\). The corresponding \(\delta=1\) full-refund possibility is not excluded.

## Replay

The direct pins provide the common high bands, localized criterion, complete C(2) zero-pool branch, and the exact low-bank obstructions transferred above. The new count, localized pure argument and rank dispatch are mathematical and use no new solver. No unrestricted real stage-bound increase or Lean-native whole-tableau claim is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
