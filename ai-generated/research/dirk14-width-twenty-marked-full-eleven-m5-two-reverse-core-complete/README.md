# M5-double: complete exclusion of a two-dimensional reverse core

**Theorem.** There is no real ordinary lower triangular twenty-stage Runge–Kutta tableau of order fourteen with original rank tuple
\[
                    (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,18,19,20)
\]
whose maximal reverse clock-invariant core \(U\subset M_6\) has dimension two.

This closes both \(M_4=U\) and \(M_4\ne U\), without any premise on \(C(2)\), the forward core, numerical clock pools, or the signs of weights and clocks. The proof isolates a universal obstruction to a triangular scalar and marked primitive bank. In particular it does not require the stronger affine scalar primitive errors through degree four or the stronger affine primitive of the constant mark from the adjacent M4-double cell. No unrestricted stage floor is asserted here.

## 1. The actual primitive bank

Use the [common reverse ingress](../dirk14-width-twenty-marked-full-eleven-m5-m6-reverse-ingress/README.md). Grades are rooted order minus one. In actual reverse physical chronology write \(N\) for the reversed transpose, \(X\) for the diagonal reflected clock \(1-c\), and \(v\) for the reversed output weights. The true terminal-zero bands in the M5-double, two-core case are
\[
 \begin{gathered}
 M_3\subset U,\quad M_4\subset U+\mathbb Rq,\qquad
 M_5=U+q\mathcal P_1,\quad M_6=U+q\mathcal P_2,\quad
 M_7^0=U+q\mathcal P_3 .
 \end{gathered}
\]
Here \(\mathcal P_j\) is the real scalar polynomial space of degree at most \(j\), acting by clock evaluations. In particular the actual \(NU\subset M_6\). No assumption \(U\subset M_4\) is needed.

Use the genuine earliest-pivot causal clock-local projection \(\pi\) along \(U\), zero reinsertion \(E\), \(T=\pi NE\), \(\beta=\pi v\), \(W=\pi q\). This is a real triangular numerical array. The actual omitted primitive correction \(-\pi N(I-E\pi)\) lies in \(\pi M_6=W\mathcal P_2\). The true scalar defects of degree at most five are in \(M_6\), those of degree six in \(M_7^0\), and the true marked lifts \(q\mathcal P_1,q\mathcal P_2\) are respectively in \(M_5,M_6\). Consequently the following banks are earned at the original numerical quotient:
\[
\begin{array}{c|cc}
 \deg p\le&5&6\\ \hline
 T(\beta p)-\beta Jp\text{ belongs to}&W\mathcal P_2&W\mathcal P_3
\end{array}
\qquad
             T(W\mathcal P_1)\subset W\mathcal P_2,\quad
             T(W\mathcal P_2)\subset W\mathcal P_3,
\tag{1}
\]
where \(Jp(x)=\int_0^xp(t)\,dt\). Each localized member of \(U\) has sum zero. Thus the actual quotient preserves \(\sum_i\beta_i x_i^j=1/(j+1)\) through \(j=13\) and \(\sum_i W_i x_i^j=0\) through \(j=8\) (since \(q\in M_5=\operatorname{Ann}E_8\)). At least seven distinct **nonzero** scalar-base-live labels exist, by the strictly positive integral of \(x\prod(x-\xi)^2\) over \([0,1]\) if there were at most six such labels.

We prove the impossibility of (1) with these summation conditions and triangularity. As in §2 of the [adjacent two-core zero-pool proof](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-two-core-zero-complete/README.md), retain the earliest independent pairs \((\beta_i,W_i)\) at every clock, reconstructing later dependent pairs linearly from earlier pairs at that same clock. This preserves all tested inputs and outputs in (1) and triangularity. Now restrict to anchored scalar inputs \(p(0)=0\); discard zero-clock zero-head rows and retain only the earliest active zero row. That is again a causal reconstruction for all anchored and marked inputs and outputs. All seven or more distinct nonzero base-live labels remain represented. Each nonzero clock has at most two independent pairs and clock zero at most one active row. Importantly, we do **not** assert the ordinary summation identities after these last compressions; when needed below, a pointwise identity in \(\beta,W\) at the remaining rows is first transferred back through their exact same-clock reconstruction into the original invariant quotient.

Continue with compressed \(T,\beta,W,X\). The actual commutator \(K=XT-TX-T^2\) satisfies
\[
 K(\beta p-WR)\in W\mathcal P_3
         \qquad (p\in x\mathcal P_4,\ R\in\mathcal P_1).
\tag{2}
\]
Indeed \(xJp-J(xp)-J^2p=0\), the first error is in \(W\mathcal P_2\), and its clock and matrix advances are in \(W\mathcal P_3\). There is also the stricter actual implication
\[
 \begin{gathered}
  p\in x\mathcal P_3,\quad R\in\mathbb R,\qquad
  T(\beta p-WR)=\beta Jp-WQ_1,\quad Q_1\in\mathcal P_1\\
                 \Longrightarrow\quad K(\beta p-WR)\in W\mathcal P_2 .
 \end{gathered}
\tag{3}
\]
For (3), the scalar inputs \(xp,Jp\) have degree at most five, and the marked inputs \(xR,Q_1\) have degree at most one. The first primitive output's clock shift also has mark degree at most two.

A commutator in (2) or (3) with enough distinct earlier live-head zeros vanishes identically. At an input's first nonzero row its commutator equals minus the squared diagonal times that input. Two such zero-commutator inputs with independent evaluations on the next two consecutive rows, both zero earlier, therefore force both diagonals zero; if the two clocks are distinct, testing the input with values \((1,0)\) at the second row also forces their direct triangular tap zero.

## 2. The actual first three proper clocks, and at most one early extra

A proper debut is the first row with nonzero scalar base at a distinct nonzero clock; all other rows are extras. Let \(a,b,c\) be the first three proper labels. On the three-dimensional scalar input family
\[
                    p=xV_3R,\qquad V_3=(x-a)(x-b)(x-c),
                    \qquad R\in\mathcal P_2,
\tag{4}
\]
the anchored scalar inputs and outputs are zero through the entire strict fourth proper-debut prefix. The scalar primitive evaluation map on \(a,b,c\) is injective: if all three values vanished, \(Jp\) of degree at most seven would have four distinct double roots (zero and those three labels). In particular none of these three proper rows may be head-dead. Nor may a completed unequal repeat of any of their labels occur in that prefix: its independent pair with that proper row would force all scalar primitive values at that label to vanish. Both statements also follow from the explicit nonzero evaluation of \(J[x(x-t)V_2^2](t)\), where \(t\) is that nonzero proper label and \(V_3=(x-t)V_2\); scaling by \(x=tu\) gives the strict sign integral of \(u(u-1)V_2(tu)^2\) even for negative \(t\).

Every extra in this prefix must therefore be a fresh head-only row at a new label, or the one active zero. Each supplies a distinct additional root to the cubic head multiplier in (1) for every input in (4). Two such extra roots would leave multiplier dimension at most two for three independent scalar primitive evaluations. Thus before the fourth proper debut there are precisely the three proper rows, possibly with one extra at a distinct clock \(t\). All these rows are head-live.

## 3. One extra before the fourth proper debut is impossible

Assume there is such an extra. The first four rows are the three proper debuts and the extra, in their actual order. They are at four distinct live-head labels. There is no obstruction to the extra appearing before the first proper; all inputs below vanish on the whole initial prefix, so its placement among these four rows is immaterial.

The compensated inputs \(f=\beta p-WR\), \(p\in x\mathcal P_4,\ R\in\mathcal P_1\), zero on those four rows form a three-dimensional **parameter** space. The scalar-only plane is \(xV_3\mathcal P_1\); the possible marks are exactly the line \(R\in\mathbb R(x-t)\), by interpolation at the three nonzero distinct proper clocks, irrespective of the scalar base on an active zero. Their actual commutators are zero by (2). The larger space \(\mathcal G\) of \(p\in x\mathcal P_5,R\in\mathcal P_2\) zero on those same four rows has dimension five, with injective projection to its scalar parameter \(p\), since a pure quadratic mark zero on the four live heads is zero.

The next two actual rows exist. If both are extras before the fourth proper debut, the scalar-only \(p=xV_3\) still has zero inputs and outputs through them. Its quadratic multiplier in (1) would have the three distinct roots supplied by the initial extra and both additional extras; a repeat pays a root by the independent local pairs. These roots are distinct: no third pair at one clock, no second active zero, and a base-live peer of the initial head-only would be a proper debut. The now zero multiplier would make \(Jp\) vanish at \(a,b,c\), impossible by the double roots. Thus at least one of the next two rows is a new proper debut.

If those two rows are at distinct clocks, the compensated three-dimensional space above has rank-two evaluation on them. On two new proper clocks this follows from the scalar-only plane; on a proper and an extra, the scalar plane distinguishes the proper while the mark line distinguishes the extra. In the latter case the extra clock is distinct from \(t\): any base-live peer there would count as a new proper debut, and another head-only or active zero is impossible. For a repeated earlier proper clock its independent pair ensures a nonzero read of the mark line. By (2) both diagonals and their direct tap vanish. Thus all \(\mathcal G\) outputs vanish through the two rows. If they are two new proper debuts, there are five distinct nonzero scalar labels, so the scalar primitive kernel has dimension one (degree at most seven, double origin); the cubic mark has root \(t\) and dimension at most three. If they are a proper and an extra, the kernel dimension is two, and the cubic mark has two distinct roots (dimension at most two). In each case the dimension of possible scalar parameters is at most four, contradiction. This argument permits a new proper debut at the earlier head-only \(t\), for which the existing mark root remains paid.

The sole remaining possibility is a consecutive same-clock pair at a new nonzero proper clock \(d\ne t,a,b,c\), with independent pairs. At least one scalar base is nonzero. Their evaluation on the three-dimensional compensated space has rank two (the scalar-only plane has nonzero evaluation and the line \(R=x-t\) reads an independent local component). Hence both diagonals vanish; their mutual tap is not assumed zero.

Take the scalar-only \(p=xV_4\), \(V_4=(x-d)V_3\). Its actual commutator is zero by (2) and the first four live heads. The inputs \(\beta p,\beta xp\) and their outputs vanish through this pair. Their multipliers \(Q_2\in\mathcal P_2,Q_3\in\mathcal P_3\) in (1) have roots at \(t,d\), and \(Jp(d)=J(xp)(d)=0\) by the independent pair. The next row cannot be an extra: it would supply a third distinct root to \(Q_2\) (repeat via independent pairs), making \(Jp\) zero at all four proper labels with derivative zero there, impossible in degree six. Thus it is a new proper \(e\), possibly \(e=t\). The first nonzero scalar input \(\beta p\) there and its zero commutator force its diagonal zero. Both primitive outputs now vanish through this row too. Write
\[
 Q_2=\kappa(x-t)(x-d),\qquad Q_3=\kappa(x-t)(x-d)L_1,\qquad
     \kappa\ne0,\quad L_1\in\mathcal P_1;
\]
the nonzero \(Q_2\) follows from the same double-root argument. Eliminating the head at each base-live \(a,b,c,e\) gives \(J(xp)=L_1Jp\) at those labels, without head or pole division. The polynomial difference of degree at most seven also has the double roots \(d,0\), hence at least eight roots counted with multiplicity. It is identically zero. Leading coefficients and successive origin multiplicities force \(L_1=6x/7\), so differentiation gives \(xp'=5p\). This makes \(p\) a monomial, contrary to its four distinct nonzero roots. The one-extra chronology is excluded.

Consequently the first four actual rows are distinct nonzero proper debuts. The fourth must also be head-live: otherwise the three marked inputs \(W,XW,X^2W\) have zero outputs there and force its taps to the first three distinct live heads zero. The exact scalar primitives on \(x,x^2\) at this dormant row would then give incompatible diagonals \(x_4/2,x_4/3\).

## 4. An explicit fourth is already impossible

If the fourth diagonal is zero, the fifth is explicit too. For a fresh proper fifth use \(\beta xV_4\), where here \(V_4\) is the hull of the first four proper labels; for any extra interpolate their head ratios by \(P\in x\mathcal P_3\) and use \(\beta P-W\). The first nonzero value and (2), with its four earlier live-head zeros, give the actual fifth diagonal zero in all cases.

The divided-difference obstruction §§5–6 of the [previous five-row proof](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-two-core-zero-complete/README.md) up to its mesh argument now applies. Its fourth-node highest divided difference annihilates *quadratic* scalar errors, so (1) suffices in place of the earlier affine bound. Its fourth/fifth marked arguments require only the advances of \(W\mathcal P_1,W\mathcal P_2\) into degrees two/three, also in (1). In detail, normalize the first four heads to one and set \(\rho_i=x_i\beta_i/W_i\) in the original compressed coordinates. With \(\delta_m\) the highest divided difference on the first \(m\) distinct live-head labels, \(\delta_mT=\kappa_m\delta_{m-1}\) on the chronological prefix for \(m=4,5\) (if the fifth is fresh head-live): actual explicitness removes its last coordinate, and the indicated marked laws give the moment kernel. Hence for \(B_j^{(m)}=\delta_m(x^j\rho)\),
\[
 ((j+2)\kappa_m-1)B_{j+1}^{(m)}
   =(j+2)\kappa_m x_m B_j^{(m)},
 \qquad
 \begin{cases}0\le j\le3&m=4,\\0\le j\le4&m=5.\end{cases}
\]
The cited nested consecutive-moment argument excludes a fresh head-live fifth (including active zero). The exact scalar contrast if the fifth is dormant or repeats then gives
\[
                   \delta_4(x^j\rho)=\lambda t^{j+2}/(j+2)
                      \quad (0\le j\le5),\qquad \lambda\ne0,
\]
where \(t\ne0\) is its label. The fourth recurrence at consecutive indices forces \(t=x_4\), so this fifth is the fourth's independent same-clock peer. The separate [sixth-row obstruction](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-two-core-complete/README.md), §§2–4, now applies, since its sixth diagonal uses only the cubic commutator (2) and four distinct earlier heads, its marked kernel uses only \(T(W\mathcal P_2)\subset W\mathcal P_3\), and its scalar moments through degree six kill the cubic error by a five-node divided difference or by an actual local scalar contrast. Its nonzero two-second-difference contradiction excludes every sixth placement. No fixed ordinary mesh, affine marked advance of the constant head, or affine scalar error through degree four was used in these transfers.

## 5. An implicit fourth forces an exact compensated affine primitive

Assume instead that the actual fourth diagonal is nonzero. On the degree-four constant-mark family
\[
                f=\beta p-Wr,\quad p\in x\mathcal P_3,\quad r\in\mathbb R,
                      \qquad f_1=f_2=f_3=0
\]
the parameter dimension is two. The coefficient of \(x^2\) in the actual primitive multiplier of (1) is a linear functional on this family (uniqueness since the first four heads are at distinct live labels). Its kernel has dimension at least one. By (3), every member of this kernel has zero commutator (the first three live-head zeros); thus its fourth input must vanish, since the fourth diagonal is nonzero. The four scalar interpolation constraints define exactly a one-dimensional parameter line, spanned by the unique
\[
               Y=\beta P-W,\qquad P\in x\mathcal P_3,
                 \quad P(x_i)=W_i/\beta_i\quad(1\le i\le4).
\tag{5}
\]
Indeed the scalar-only degree-four input \(\beta x\prod_{i=1}^3(x-x_i)\) is nonzero at the fourth, so the fourth constraint on the original two-dimensional family is independent. Thus the kernel is precisely the line in (5); in particular the **actual** primitive of \(Y\) is affine-marked. Put
\[
        U_1=TY=\beta JP-WQ_1,\qquad V=T(XY)=\beta J(xP)-WQ_2,
                  \quad Q_1\in\mathcal P_1,\quad Q_2\in\mathcal P_2.
\tag{6}
\]
We use \(U_1\) for this vector, not for the invariant core. All \(Y,XY,U_1\) vanish on the first four rows and belong to the class in (2) (\(JP\) is anchored of degree at most five). Therefore
\[
                         KY=K(XY)=KU_1=0 .
\tag{7}
\]

The polynomial \(H_1=JP-PQ_1\) vanishes at the first four proper labels and zero, so it is either zero or
\[
                  H_1=\alpha x V_4,\qquad \alpha\ne0,
\tag{8}
\]
where \(V_4\) is their monic hull. If \(H_1=0\), comparing the top and first nonzero coefficients of \(JP=PQ_1\) shows \(P\) is a nonzero monomial of degree \(m\ge1\), and \(Q_1=x/(m+1)\). Then \(U_1=X Y/(m+1)\), and \(KY=0\) implies \(T(XY)=X^2Y/(m+2)\). At a first nonzero input of \(XY\), its zero commutator gives diagonal zero and hence \(T(XY)=0\) there, contradicting this identity at its nonzero clock. So \(XY=0\). Restore this pointwise relation to the original invariant quotient through the same-clock reconstruction: at a nonzero label both \(\beta,W\) are reconstructed linearly, and at zero it is automatic. Its summation gives \(\int_0^1 xP(x)\,dx=0\), impossible for a nonzero monomial, since the marked first moment and scalar moments are exact. Thus (8) holds. It implies \(\deg P=4\), a simple zero of \(P\) at the origin and \(Q_1(0)\ne0\) by the simple origin root of \(H_1\).

Likewise \(H_2=J(xP)-P Q_2\) vanishes at those four proper labels and zero, and has degree at most six. Consequently \(H_2=L H_1\) for some \(L\in\mathcal P_1\). Set \(S=Q_2-LQ_1\in\mathcal P_2\). Then
\[
 J(xP)-LJP=P S,\qquad V=L(X)U_1+S(X)Y.
\tag{9}
\]
Because \(P\) has a simple origin zero, \(S(0)=0\). Comparing leading terms and the degree-two origin term in the polynomial identity, write
\[
     S=ax^2+bx,\qquad L=\ell x+m,\qquad
                   \ell=(5-30a)/6,\quad m=-2b.
\tag{10}
\]
Here \(a,b\) are new polynomial coefficients, independent of the earlier clock labels in §2.

## 6. The next two actual rows must be an explicitly paired clock

The compensated degree-five, affine-mark family with zero inputs on the first four rows has parameter dimension three, with basis represented by
\[
                           Y,\quad XY,\quad B=\beta xV_4 .
\]
Indeed the scalar-only line is the hull input, and the two affine mark parameters are realized by the first two vectors. All commutators vanish by (2). The analogous degree-six, quadratic-mark family \(\mathcal G\) has dimension five and injective scalar parameter projection, since a pure quadratic mark zero on four live heads is zero.

At row five, \(Y_5\ne0\). On a fresh proper new label, zero \(Y_5\) would also give zero \(TY_5\) by causality, hence a new nonzero root of (8), impossible. On any extra (fresh head-only, active zero, or a repeat of a first-four proper label) nonzero follows from its live head or independent local pair. At row six at least one of \(Y_6,B_6\) is nonzero by the same local trace distinction, or by \(B_6\ne0\) at a fresh proper debut.

If rows five and six have distinct labels, their evaluations of \(Y,XY,B\) have rank two: when both \(Y\) values are nonzero, their distinct labels distinguish the first two columns; otherwise the fifth \(Y\) and sixth \(B\) give independence. Both diagonals and the direct tap are zero by (2). All \(\mathcal G\) primitive outputs vanish through the six rows. With \(j\in\{0,1,2\}\) new proper labels in rows five and six, the scalar primitive evaluation kernel on the \(4+j\) distinct nonzero proper labels has dimension \(2-j\), because the primitives are of degree at most seven with double origin. The \(2-j\) distinct extras force that many distinct roots of every cubic multiplier in (1), using independent pairs for repeats, so the multiplier dimension is at most \(2+j\). The possible scalar parameter dimension is at most their sum four, contradicting dimension five. These counts include a fresh head-only extra away from all proper labels and the unique active zero. An extra and a new proper label at the same clock would be the same-clock case, not this distinct case.

Therefore rows five and six are a pair at one new nonzero proper clock \(e\), not among the first four. A third pair at an earlier clock, a second active zero, or two head-only pairs at one clock cannot occur. Their two independent local pairs give rank two for \(Y,B\), since \(eV_4(e)\ne0\), so both diagonals vanish. Their direct tap is **nonzero**: if zero, every \(\mathcal G\) output would vanish on all six rows, with five distinct proper labels and an independent pair at \(e\). The latter forces both scalar primitive and cubic multiplier zero at \(e\). Again scalar kernel dimension one plus multiplier dimension at most three contradicts dimension five.

By (9), row five now gives \(S(e)=0\), since its earlier \(Y\) inputs and its diagonal are zero and \(Y_5\ne0\). On row six the actual \(U_{1,6}=T_{65}Y_5\ne0\). Its entire live input prefix for \(Y\) is at clock \(e\), hence \(V_6=eU_{1,6}\). Using (9) and \(S(e)=0\) gives \(L(e)=e\). Since \(e\ne0\), (10) now forces precisely
\[
             a=-1/18,\quad b=e/18,\qquad
             L=(10x-e)/9,\qquad S=-x(x-e)/18 .
\tag{11}
\]

## 7. The exact three commutators exclude every later clock

From (7), \(TU_1=XU_1-V\). Apply (7) separately to \(XY\) and \(U_1\), and use (9)–(10). With \(D=T(X^2Y)\) and \(G=T(XU_1)\) this gives
\[
 \begin{aligned}
 (1+a)D+\ell G&=(X-b)V-mTU_1,\\
 -aD+(2-\ell)G&=(X+m)TU_1+b V .
 \end{aligned}
\]
The determinant at (11) is \(7/9\ne0\). Thus this linear system yields the actual vector identity
\[
 D=q_U(X)U_1+q_Y(X)Y,
 \quad
 q_U=(e^2-10ex+30x^2)/21,\qquad
 q_Y=-x(x-e)(6x-e)/42 .
\tag{12}
\]
The replay checks the exact coefficients and determinant by polynomial expansion; no clock values are specialized.

Consider \(Z=(X-e)Y\), which has zero inputs through both paired rows and satisfies \(KZ=0\) by (7). If it has a first nonzero input at any later row, that row has diagonal zero. Both \(TZ\) and \(T(XZ)\) therefore vanish there. The two actual identities from (9),(12) are
\[
             TZ=(L-e)(X)U_1+S(X)Y,\qquad
             T(XZ)=(q_U-eL)(X)U_1+(q_Y-eS)(X)Y.
\]
Their coefficient determinant at clock \(x\) is exactly
\[
                   (L-e)(q_Y-eS)-(q_U-eL)S
                           =-5x(x-e)^3/63 .
\tag{13}
\]
The first nonzero \(Z\) cannot be at \(e\) by its definition. At every other nonzero clock (13) forces \(Y=0\) there, also impossible. At zero, the first equation and \(L(0)-e=-10e/9\ne0\) force \(U_1=0\). But \(Y=-W\ne0\) at that row, and (6) gives \(U_1=-WQ_1(0)\ne0\), since (8) has simple origin. This excludes zero as well. Hence \(Z=0\) throughout the compressed array.

Return this pointwise relation to the original invariant quotient via the pair reconstruction (at a removed zero-clock row, \(Y=-W\), and the only potentially nonzero head was retained at the active zero). Multiplying the restored relation by \((x-e)P(x)\) and summing, its scalar degree ten and mark degree six use the actual exact original-quotient moments:
\[
  0=\sum_i(x_i-e)P(x_i) Z_i
         =\int_0^1(x-e)^2P(x)^2\,dx>0 .
\]
This final contradiction uses real coefficients and positive integration, not signs of individual weights or clocks.

Thus the bank (1) itself is impossible. It was earned for every original M5-double, two-core allocation, completing the stated real exclusion.

## Replay

The direct pins are the genuine M5/M6 reverse ingress and the two adjacent numerical divided-difference endpoint arguments. The new exact replay checks the implicit-fourth operator elimination (11)–(13); the chronology, primitive dimension and moment arguments above are mathematical. There is no whole-tableau Lean-native certificate or unrestricted stage-floor change in this packet.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
