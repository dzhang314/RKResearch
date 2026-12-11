# M6-double, two reverse cores: live-pool rank dispatch and a saturated ordinary-coupled profile

**Scoped results.** Consider the original real ordinary lower triangular twenty-stage order-fourteen tuple
\[
(e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,17,18,19,20),\qquad \dim U_r=2,
\]
with at least one nonzero numerical pool of its escaping reverse head. Then:

* Every forward invariant rank \(z=\dim U_f\ge4\) is impossible, with or without \(C(2)\).
* If the ordinary head product is in \(U_r\), the presence of a zero root of the actual terminal scalar polynomial alone implies impossibility. In particular all \(C(2)\) cases of ranks \(z\le2\) are excluded, as is the ordinary-invisible \(C(2)\) rank-three case.
* A surviving nonzero-coupling case must have \(z=3\) and an exactly saturated local profile described in §4. In particular its terminal polynomial of degree seven has at least four missing fixed nonterminal roots. The possible nonanchored degree-six pencil member instead pays an additional vanishing signed-head moment and has at least three missing roots. There are no unaccounted local residual coordinates.

This is a reduction of the live-pool cell, not a full M6-double or unrestricted twenty-stage exclusion.

## 1. Common bands and the actual ordinary head coefficient

Use the [two-core raw-prefix theorem](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-raw-prefix/README.md), its local trace/criterion, and the common high bands of the [zero-pool rank dispatch](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-zero-nonc2-rank-dispatch/README.md), before imposing pool conditions. Grades are rooted order minus one. We work in original forward coordinates, with \(C=\operatorname{diag}(c)\). The true signed bands are
\[
 M_3=\mathbb Rd\subset U_r,\quad M_4=\mathbb Rd+\mathbb Rq,\quad M_5=\mathbb Rd+q\mathcal P_1,\quad
 M_6=U_r+q\mathcal P_2,\quad M_7^0=U_r+q\mathcal P_3.
\]
Here \(d\) is localized, \(q\) is the true grade-four head lift, and \(M_j=\operatorname{Ann}E_{13-j}\). We may project \(q\) orthogonally away from \(U_r\) when using its high-band coefficients; this leaves its numerical pools unchanged, since the invariant reverse core splits into clock-local sum-zero rows. Use the actual grade-four lift in low products and raw-prefix formulas. The genuine signed moments of that lift through degree nine vanish, so at least eleven distinct numerical \(q\)-pools are nonzero.

The actual terminal is \(c_s=1,b_s\ne0,Ae_s=0\), with \(e_s\in E_7\setminus E_6\). The genuine high forward strip is
\[
\begin{gathered}
 F_6=U_f+h\mathcal P_{5-z},\quad G_7=U_f+h\mathcal P_{6-z}=F_6+CF_6,
 \quad F_7=G_7+\delta\mathbb RL_7(c),\quad\delta\in\{0,1\},\\
 E_7=\mathcal P_7(c)\oplus G_7,\qquad F_j\subset U_f+h\mathcal P_{j-1-z}\quad(j\le6).
\end{gathered}
\]
All invariant and head directions here are terminal-zero; \(L_7\) is the shifted Legendre polynomial normalized at one. The maximal clock-invariant part \(U_f\) and head complement can be chosen with \(h\perp U_f\). Local \(E_7\)-trace on every clock fibre is exactly \(V_x=(U_r|_x)^\perp=\operatorname{span}(1_x,U_f|_x,h_x)\). Indeed a localized member of \(M_6\) cannot have nonzero quadratic head coefficient on just one of the at least eleven supported labels. The true local criterion for a terminal-zero local column is
\[
    w\in U_f\quad\Longleftrightarrow\quad w\perp U_r,\quad q^{\mathsf T}w=0,\quad b\odot w\in U_r .
\]
In particular both \(b,q\) annihilate each localized forward invariant direction, and every localized \(b\odot U_f\) is in \(U_r\). The criteria and high strip use neither a zero-pool premise nor an equality of \(E_8\) with its smaller clock closure.

The genuine grade-six products \(bh,bC^{5-z}h\) belong to \(M_6\). Compare their head polynomials using the orthogonal lift on all the actual supported clocks. There are at least eleven such clocks, and the polynomial difference has degree at most seven. The coefficient bound is therefore exact:
\[
                   bh=u_b+q\gamma(C),\qquad u_b\in U_r,\qquad \deg\gamma\le z-3.
\tag{1}
\]
A negative cap means zero. Thus \(z\le2\) implies ordinary invisibility; at rank three the coefficient is constant.

The genuine terminal representation is
\[
                   e_s=H(c)+u_s+hS(C),\quad \deg H\le7,\quad
 H(1)=1,\quad\deg S\le6-z,\quad u_s\in U_f .
\tag{2}
\]
For \(p\in\mathcal P_5\), pair (2) with \(b(1-c)p(c)\). The terminal side and the grade-seven pure part have zero pairing, and the scalar product is the exact degree-thirteen moment. Hence
\[
                \int_0^1 (1-x)H(x)p(x)\,dx=0 .
\tag{3}
\]
Under \(C(2)\), the literal first zero row has all positive-grade pure entries zero, so \(\delta=0,H(0)=0\). Any polynomial (2) satisfying (3) and \(H(0)=0\) is the fixed \(G=xD\), where
\[
                 D=429x^6-1287x^5+1485x^4-825x^3+225x^2-27x+1.
\]
This follows by unique weighted orthogonality under \(x(1-x)\,dx\), normalization at one, and the rational identities in the raw-prefix replay. In particular \(D\) has six simple proper roots and is reflection-symmetric.

## 2. Transfer of the complete reverse fixed-mesh exclusion

Suppose \(\gamma=0,H(0)=0\), without a stage-order or pool premise. Pair (2) with the localized ordinary row. The localized \(u_s\) and \(bh\in U_r\) have zero ordinary sums. At every nonterminal numerical fibre away from the zeros of \(H=G\) the ordinary pool is consequently zero, using only its nonterminal rows if the clock is one. Moreover its localized ordinary row kills the whole local nonterminal \(E_7\)-trace: the unit by the just-earned zero pool, the localized invariant directions by their pure pairing, and the head by its zero local ordinary sum. Thus the genuine ordinary row on that nonterminal fibre belongs to \(U_r\) and dies in the full reverse quotient. Conversely at least seven distinct contributing nonterminal labels away from one are needed by the positive integral of \((1-x)\) times the squared hull of at most six purported labels (degree at most thirteen). They are exactly the seven roots of \(G\), all with nonzero pools. Hence the full reverse quotient's proper base-live labels, after reflection, are precisely
\[
                           \mathcal D=\{1\}\cup\{D=0\}.
\]

Now §5 of the raw-prefix theorem is conditional only on this numerical mesh; its first three actual intermediate roles and nonzero missing ordinary/mark coefficients are paid by precisely this mesh. Its §1–3 laws and virtual-cut fourth-diagonal guard hold in the whole original tuple without pool conditions. The [uninterrupted fixed-mesh exclusion](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-zero-c2-uninterrupted/README.md) and [complete remaining extra placements](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-zero-c2-complete/README.md) then apply to the same full and intermediate arrays. In particular the intermediate base on the off-mesh missing clock equals the missing line times its actual nonzero coefficient, so its reconstruction, first-three affine fit, all fixed missing-clock role checks, and marked/scalar resultant arguments retain their original scope. The zero-pool and \(C(2)\) premises were used to obtain the exact full base-live mesh in the old derivation; they are not used anywhere in those subsequent actual reverse prefix tests. This proves the stated exclusion, including every anchored case with ordinary invisibility. It does not assert an anchor for general non-\(C(2)\).

## 3. Eliminate ranks four and five

For clarity use the invariant outgoing detector and numerical rank arguments of §1 of the [one-core profile theorem](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-profile-dispatch/README.md). Those arguments use only the common forward band, real scalar moments and clock-local ordinary-annihilating invariant directions, not its lower reverse ranks. Here these same conditions hold by §1.

Projection along \(U_f\), with earliest pivots, leaves exact scalar moments. The degree-six family \(x V_3\mathcal P_2\), for the hull \(V_3\) of the first three distinct nonzero scalar-base-live labels, has three independent primitive values on that prefix (four double roots would exceed degree seven). Its error range above the removed core has dimension at most \(7-z+\delta\), so \(z\le4+\delta\). At \(z=5\), necessarily \(\delta=1\), non-\(C(2)\), \(f_5\ge4\) and \(F_5\subset U_f\). The rank-five proof of that profile theorem uses the degree-five family \(V_3\mathcal P_2\) with the at-most-one cut requiring its omitted part in \(F_5\) to force a base-live zero by the third debut. Then the full-refund degree-six \(x V_3\mathcal P_2\) has independent rank three into \(g\mathcal P_1+\mathbb R\beta L_7\), with an actual zero-coordinate evaluation cutting its dimension at that zero. The cut is nonzero because there \(\beta L_7(0)\ne0\). This is the previous numerical rank-five contradiction, with the same genuine scalar and omitted-advance bounds.

An invariant fourth always gives \(f_5\ge f_4+2\), by the identical degree-four two-detector test along its own invariant projection. At \(z=4\), the fourth cap is \(U_f\) and the fifth cap \(U_f+\mathbb Rh\). If \(f_4=4\) its invariant gain is impossible. If \(f_4=3\), its invariant gain or its noninvariant clock advance forces \(U_f\subset F_5\). Every such full fifth refund at rank four is impossible by the actual full-affine projection argument of §3 of the [non-C(2) zero-pool proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-nonc2-zero-complete/README.md): its genuine banks are scalar degree at most five affine head errors, degree at most six and advances of \(g,Cg\) quadratic head errors plus possible \(\delta\beta L_7\). Here the omitted advance is in \(F_6\) by the full refund, so these exact laws hold. The scalar moments survive by localized \(bU_f\)-annihilation, and causal same-clock pair compression preserves all these scalar/marked columns. That proof obtains an actual numerical zero row, kills the extra scalar line, and applies the full-affine array obstruction, independently of the original \(C(2)\), pool geometry or reverse ranks. Thus non-\(C(2)\) rank four cannot survive, since then \(f_4\ge3\).

It remains at rank four only \(C(2),f_4=2,U_f\not\subset F_5\). The rank argument of the previous rank-window theorem gives \(\dim(F_5\cap U_f)=3\): if fourth invariant its gain gives \(f_5=4\) and missing refund puts the fourth dimension in the single moving line; otherwise \(F_4+CF_4\subset U_f\) already has rank three in \(F_5\), and rank four would be full refund.

We apply **only the numerical terminal-card branch** of the [complete anchored quadratic rank-four proof](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-anchored-rankfour-complete/README.md). Its bilateral quotient construction is causal for the actual local traces in §1: select each fibre's earliest independent evaluation coordinates on \(V_x\), reconstruct others from earlier coordinates, and eliminate its localized forward invariant directions by earliest pivots. Thus with \(Q,I\) the quotient and reinsertion,
\[
 QI=I_{\rm ret},\quad \operatorname{im}I\subset U_r^\perp,\quad
 P_*=I_{\rm orig}-IQ,\quad P_*U_r^\perp\subset U_f .
\]
Here subscripts distinguish the two identity operators. The maps commute with the clock; each quotient row reads only earlier/current coordinates and each reinserted column is supported on its current/later coordinates. Hence \(T=QAI\) is lower triangular. Write \(\beta=Q1,g=Qh\); each fibre has one or two independent nonzero pairs. The literal first origin survives with \(\beta=1,g=0\), zero row (the true C(2) first diagonal is zero), and the terminal remains its own last axis with \(\beta=1,g=0\) and zero column. Indeed \(U_r,U_f\) and \(h\) vanish at that physical terminal coordinate, and adding/deleting independent trace coordinates cannot remove an isolated axis of the trace. Each true nonzero signed pool needs a base-live nonterminal label: \(q\) kills each localized \(U_f\) and \(q_s=0\), so its pooled evaluation on the original local unit transfers to the pairing of the reinserted signed functional with the retained local \(\beta\), excluding the terminal contribution. There are \(20-2-4=14\) retained coordinates, thirteen nonterminal, at least eleven distinct base-live nonterminal labels (at least ten nonzero). Thus the first six nonzero base-live debuts are truly nonterminal; at most two nonterminal extras, just as in the old endpoint proof.

The exact original scalar degree-six law and marked \(g,Cg\) advances have errors in \(g\mathcal P_2\) after projection, since \(AU_f\subset F_7\). The quadratic-coefficient functional \(\lambda(u)=[x^2](QAu/g)\) on \(U_f\) uses the unique head polynomial, not pointwise division. It kills the genuine \(F_5\cap U_f\) (advance in \(F_6\)); scalar inputs of degree at most five on the homogeneous cut \(\lambda(P_*p(c))=0\) therefore have actual affine error. The terminal identity is \(gR(C)=G(C)\beta\) on every numerical nonterminal row, with \(R=-S\) of degree at most two. These are precisely the numerical laws (2)–(4) of the anchored quadratic proof. Its explicit first-four and cut-fifth argument, earlier-copy and new-residual exclusions, fixed Jacobi fifth profile, no-extra before sixth resultants and sixth stop use only these paid laws, actual local pair independence and true chronology. All six selected rows exist before the literal terminal here; their labels and possible heads are allowed to be arbitrary by that proof. No old M4 reverse rank or raw weighted-clean count, and no E8 scalar strip, enters this transfer. It excludes the last rank-four case.

## 4. Nonzero ordinary coefficient: exact determinant saturation, also for the moving terminal pencil

Only rank three can now have \(\gamma\ne0\); write its nonzero constant as \(\gamma\). Equation (2) has \(\deg S\le3\). We adapt the determinant idea of the [earlier anchored coupled census](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-anchored-ordinary-coupled-determinant-census/README.md) with the actual shorter signed moment budget and one fewer retained dimension. No E8 unit gain is presumed.

Let \(d_H=\deg H\). Orthogonality (3) under positive weight entails at least six distinct sign-changing interior roots: otherwise multiply by their hull, of degree at most five, to obtain a constant nonzero sign integral. Thus \(d_H=6\) or seven, and every root is simple and real (six distinct sign-changing roots leave at most one degree, not enough for a further odd multiplicity or a complex pair). None equals one. Write \(\mathcal G\) for their union with one, and define \(\omega_r\) as the integrals of its Lagrange cardinals. This interpolatory quadrature is exact through degree \(d_H+6\) by division by \((x-1)H\) and (3). Each nonterminal \(\omega_r\ne0\), by integrating \((1-x)\prod_{t\ne r,H(t)=0}(x-t)^2\), a positive integral of degree \(2d_H-1\le d_H+6\), whose only nonzero grid evaluation is at \(r\) (where \(1-r\ne0\)). The terminal \(\omega_1=\int H=b_s\ne0\), by (2), summation against \(b\), (1), and zero signed moments through degree nine.

At each actual clock define pools \(B_x=[b]_x,Q_x=[q]_x,H_x^*=[qh]_x\) (the asterisk distinguishes the head pool from the terminal polynomial). Set \(T_B(t)=\sum_x B_x/(t-x)\) and similarly \(T_Q,T_*,T_\omega\). Since \(h,C h,C^2h\in F_6\) and the true grade-four signed row kills \(E_9\), its head moments through degree five vanish. The signed scalar moments through degree nine vanish. Local pairing of (2) gives
\[
       H(x)Q_x+S(x)H_x^*=0,\qquad H(x)B_x+\gamma S(x)Q_x=b_s1_{x=1}.
\]
Their rational transforms are exact:
\[
 T_Q=-\frac{S}{H}T_*,\qquad
 T_B=T_\omega+\frac{\gamma S^2}{H^2}T_*,\qquad
 \det\begin{pmatrix}T_B&\gamma T_Q\\T_Q&T_*\end{pmatrix}=T_\omega T_* .
\tag{4}
\]
Indeed the polynomial remainders from \(HT_Q,ST_*\) vanish by their signed moment bounds. Those from \(HT_B,HT_\omega\) agree by the common scalar moments through \(d_H-1\); \(S T_Q\) has zero remainder. The ordinary head entries are truly the local pools of \(bh\), namely \(\gamma Q_x\). Both \(S\) and \(T_*\) are nonzero, for otherwise the first local relation would confine all nonzero \(Q_x\) to at most seven roots of \(H\), contrary to eleven.

If \(d_H=6\), there is an additional moment guard. The actual scalar quadrature is exact through degree thirteen, while \(\omega\) is exact through twelve but **not** thirteen: the degree-thirteen polynomial \((1-x)H^2\) vanishes on the grid and has positive integral. Thus the first nonzero Laurent coefficient of \(T_B-T_\omega\) at infinity is exactly at \(t^{-14}\). Write \(a\ge7\) for the first nonzero inverse-power exponent of \(T_*\), paid by the five-degree head moments. From (4),
\[
                        a+12-2\deg S=14 .
\]
Since \(\deg S\le3\), this forces \(\deg S=3,a=8\). In particular the additional degree-six head moment vanishes. This proves the tighter head moment bound for the degree-six terminal pencil without importing a stronger original reverse flag.

Let \(r_x=\dim(V_x/U_f|_x)\), including the literal terminal axis. It is at most two, \(\sum_x r_x=15\). Let \(k\) be the number of missing grid nodes (\(r_r=0\)), \(m\) the number of nonzero head-pool labels. At any such label \(r_x\ge1\). At a shared grid/head label the double-pole coefficient on the right of (4) is \(\omega_r H_r^*\ne0\), hence the actual matrix residue on the left is invertible; its rank is at most \(r_r\) by the true local unit/head trace and the annihilation of the localized \(U_f\) by \(b,q\). Thus \(r_r=2\). At a represented grid label without head pool \(r_r\ge1\). So
\[
                         m+d_H+1-k\le15.
\]
At every missing node the determinant on the left is analytic, so \(T_*\) has a zero there by \(\omega_r\ne0\). Write \(K\) for the monic hull of its \(m\) head-live labels and \(E\) for that of the \(k\) missing grid nodes. If degree seven, the head moment bound gives numerator degree at most \(m-7\) over \(K\). If degree six, the extra moment gives at most \(m-8\). Combined with the \(k\) distinct zeros and the preceding rank inequality, both cases saturate:
\[
                        m=14-d_H+k,\qquad T_*=\eta E/K,\quad \eta\ne0.
\tag{5}
\]
Every represented non-grid fibre has exactly one head-live residual direction. Every represented grid fibre has exactly one clean direction plus one additional direction iff its head pool is nonzero. There are no other residuals. To see the clean description at a represented grid label without head pool, its rank is one. If its numerical head were nonzero, zero head pool would make both its signed coefficients zero, hence also the ordinary head coefficient by (1) and the ordinary coefficient by rank one. All entries of the determinant would be analytic there, contradicting the nonzero simple pole of \(T_\omega T_*\) by (5). Thus its unit is nonzero and its head zero. At a shared label a causal two-pair same-clock shear can make one head zero and normalize its nonzero base, retaining the other head; this needs no order of those two directions in physical chronology. These conclusions concern residual coordinates, not individual raw coefficient signs.

The missing nodes are **exactly** the roots of \(H\) for which \(S\ne0\). One is represented by the literal terminal, not missing. At a missing root of \(H\), (5) has a simple zero, and analyticity of \(T_B\) in (4) forces \(S(r)\ne0\), to cancel the simple nonzero quadrature pole. Conversely at a represented root with \(S(r)\ne0\) the actual first local relation forces zero head pool, so (5) is analytic and nonzero there. The correction term in (4) would have a nonzero double pole, impossible for the transform of actual ordinary pools. Therefore \(E\) is proportional to \(H/\gcd(H,S)\), and \(k\ge d_H-3\). At degree seven there are at least four missing roots; at degree six at least three. In the anchored case the origin and terminal are both represented, leaving at most two proper clean nodes. No anchor is asserted for the general non-\(C(2)\) pencil.

For possible subsequent use, the ratio \(\lambda_b=-\gamma S/H=V/E\) is regular at every represented clock, with \(\deg V\le k-(d_H-3)\). After the above causal unit/head shear, the actual projected ordinary/signed row contrast \(E(C)b_*-V(C)W\) (where the covectors are the reinserted original \(b,q\)) is supported only on represented clean coordinates, with value \(\omega_r E(r)\). At a nongrid head this follows from rank one, its nonzero head, the true ordinary head pool and the residue of \(T_Q=-(S/H)T_*\). At a shared fixed head the two-pair shear gives the same ratio for the coefficient on its live head. The determinant residue there, \(B_r H_r^*-\gamma Q_r^2=\omega_r H_r^*\), then subtracts the head contribution and gives the asserted clean value; if no shared head, use the simple ordinary residue directly. This is a forward-local-quotient covector statement, not an automatic support constraint on a differently compressed reverse physical array.

## Replay

The direct pins cover the actual original ingress, complete reverse fixed-mesh tests, width-independent high forward rank and quadratic terminal-card exclusions, and the determinant method. The new work is exact mathematical transfer and rational/local-rank algebra; no new finite mesh specialization or whole-tableau Lean claim is made.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
