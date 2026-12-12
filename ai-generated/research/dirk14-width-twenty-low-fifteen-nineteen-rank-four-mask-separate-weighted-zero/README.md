# Separate weighted zero: a finite spectrum and the Radau and Lobatto exclusions

In the [rank-four mask case](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-fourth-obstruction/README.md) of the normalized real width-twenty DIRK14 seven-pair chart, assume exactly eight ordinary weights and a weighted class at numerical clock zero. The literal first class is unweighted, so the zero-clock weighted class is a **separate actual class**, not its later peer. Then the ordinary one-parameter hull is subject to a nonzero explicit necessary polynomial of degree at most \(67140\). The fixed left Gauss–Radau and Lobatto grids are both impossible in this scope, with no terminal-clock assumption.

The [weighted literal-origin theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-radau-complete/README.md) excludes the same Radau grid for rank five. Thus under the shared original seven-pair and rank-window hypotheses, the left Gauss–Radau grid is impossible for **either** origin status among the eight-weight cases. This is not an exclusion of unrestricted twenty-stage DIRK or a claim that every eight-weight ordinary grid contains zero.

## 1. Restrict the determinant to proper roles

Use the parent eight-weight hull \(L_8+\lambda L_7+\mu L_6\). The zero weighted node forces \(\lambda=1+\mu\), because the shifted Legendre endpoint values alternate signs. Therefore, putting \(\theta=\mu\), the full weighted hull and its seven nonzero roots have the form
\[
               (L_8+L_7)+\theta(L_7+L_6)=2xW_\theta,
                  \qquad W_\theta\coloneqq J_7+\theta J_6 .
\tag{1}
\]
The ordinary weight at clock zero is **nonzero** in an actual tableau. It comes from the separate weighted class, not the literal first raw. All eight weighted clocks are distinct by the parent theorem. The parent genuine grade-seven argument showed that this separate weighted zero class cannot physically debut before the fourth nonzero base-live debut: the primitive vanishes there and the projected \(v_0\) is nonzero. In particular the fourth **marked** equation in that proof remains valid for this chart.

Use exactly the fourth coefficient determinant \(D_4\) of the parent, with \(a,t,d,e\) ordered nonzero roles among the seven roots of \(W_\theta\). Its \(v\)-data are
\[
 I_r\coloneqq
     \mathcal J\!\left[x\!\!\prod_{\rho\ne r}(x-\rho)\right](1),
 \qquad v_r=I_r^{-1},
\tag{2}
\]
where the product is only over the other six nonzero roots. This is the parent's eight-weight formula, whose full product already includes the clock zero. In particular \(D_4\) never uses \(v_0\). Write \(G_4\) for the product of the four roles and their pairwise differences as before, and \(Q_v\) for \(I_a I_t I_d I_e\). The new proper-role factor is \(E=G_4^{21}Q_v^3D_4\), a polynomial in the nonzero roots. This is the explicit denominator clearing from the parent; every factor is a unit of the actual coefficient field except possibly \(D_4\) itself, which must vanish in the actual proper role. The original eight-node product had factors with a zero role and did not give this restricted result.

The factor \(E\) is unchanged by swapping \(a,t\): the two free initial heads in the determinant swap, giving a minus sign, which is canceled by the odd power of \(G_4\). Thus take its product over the \(420\) assignments consisting of an unordered pair \(\{a,t\}\) and distinct ordered \(d,e\) among the other five proper roots. This symmetric polynomial is an element of \(\mathbb Q[\theta]\), and is necessary.

For the stated degree bound, give a rational expression with denominator \(G_4^jQ_v^k\) a relative node-degree bound \(b\) when its numerator has degree at most \(10j+24k+b\) in the seven nodes (including the dummy scalar variable before evaluation). Each integral \(I_r\) has node degree at most six, and \(v_r\) has relative bound \(-6\) with denominator \(Q_v\). The Hermite inputs \(f_i,m_i\) from the parent have bounds \(-1,0\); the primitive raises a bound by one. The three scaled heads have bound five, since \(P'(d)\) and \(P(d)\) have degrees five and six, respectively. Thus \(\phi,\psi,p_0\) have bounds \(4,5,5\), while \(W,N\) in the parent fourth equation have bounds \(-7,-6\). The two linear forms have numerator degree at most \(90+24-1=113\) and \(120+48-8=160\) after their respective clearing; each factor \(E\) has degree at most \(273\).

At large real \(\theta\), six roots stay bounded near the roots of \(J_6\), and one grows at most linearly. In any role not using that root, every \(I_r\) is at most linear in the unbounded root, so \(Q_vv_r\) is polynomial of degree at most three in it. The cleared determinant is homogeneous of degree three in these \(Q_vv_r\) (one factor from the first row, two from the second) with all other coefficients bounded in that role. Hence such a factor is \(O(|\theta|^9)\). There are \(180\) of these, and \(240\) factors using the unbounded root, each \(O(|\theta|^{273})\). This gives \(180\cdot9+240\cdot273=67140\).

## 2. Nonzero specialization, Radau, and Lobatto

At the Gauss degeneration \(\theta=7/8\), \(W_\theta\) is proportional to \(L_7\), with seven nonzero Gaussian nodes. The actual formula (2) has a unit denominator at all proper nodes at either checked prime. In this degeneration, the formal weight at clock zero becomes zero and \(v_0\) would have a pole. This is harmless: the actual grade-seven argument used the separate zero class with its nonzero weight before deriving \(D_4\), and the seven-proper-role determinant has no such pole. The exact replay confirms at \(3877,6709\) that all \(840\) ordered proper-role determinants are nonzero, proving that the symmetric polynomial above is nonzero. Neither a reduction of a tableau nor the existence of eight nonzero weights at the degeneration is assumed.

At \(\theta=0\) the full hull is the left Gauss–Radau grid, and at \(\theta=-1\) it is the Lobatto grid. Here the origin weight is nonzero. The same exact proper-role test gives nonzero determinants at \(77569\) for Radau and \(3203,4253\) for Lobatto. All role denominators are units and the monic hull splits simply; any actual characteristic-zero role would reduce to one of them. This excludes the two fixed grids in the separate-zero chart. More generally, reduction to one of these checked hulls at its indicated place is impossible whenever the monic hull is integral there.

## 3. Cross-rank conclusion and its limits

The [physical mask count](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md#1-the-actual-mask-and-number-of-weighted-raws) is \(8=13-k-\varepsilon\), where \(k\in\{4,5\}\) is the mask rank and \(\varepsilon\) is one exactly when the literal first class is unweighted. There are precisely two possibilities: \((k,\varepsilon)=(4,1)\) or \((5,0)\). If the ordinary grid contains zero, the first possibility is the separate-zero case established here; the second is the weighted literal-origin case of the earlier proof. Therefore the union has a finite necessary parameter locus, by multiplying this note's polynomial and the [weighted-literal-origin spectrum polynomial](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-finite-parameter-spectrum/README.md). Radau is excluded in both cases. The new Lobatto exclusion is for \((4,1)\); the \((5,0)\) case without the previously required terminal-one premise is not asserted here.

These statements concern the common normalized seven-pair window \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\). They impose neither a claim about the separate chronology-comparison locus nor a change to the unrestricted stage bound.

## Replay

The adapter checks the pinned fourth-obstruction engine and changes only the root polynomial and the \(v\)-data. The standard and direct paths evaluate the same necessary determinant by the independent cleared and actual-row procedures of that engine. This is a written argument with exact arithmetic, not Lean-native.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
