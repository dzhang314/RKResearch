# Two cubic-pure head stages are impossible at the strict SDIRK7 floor

An eight-stage strict SDIRK method (one nonzero common diagonal) of ordinary order at least seven cannot have **both physical rows three and four pure through rooted size four**, over any characteristic-zero field. This closes total hiding of the cubic defect with exactly two zero weights, and all fully hidden cubic cases with at least five distinct nonzero-weight clocks. The test permits repeated clocks and a zero sixth weight. It does not assume that the relevant physical stages have nonzero weights.

This supplements the [visible quadratic ghost proof](../strict-sdirk7-eight-real-visible-ghost/README.md), whose normalization and two-ended crossing model are reused. All stage grades below start at zero. A cubic-pure stage means all entries of the actual homogeneous defect space \(F_3\) vanish on that physical row.

## 1. Two literal front rows

Use \(B=A/\gamma,\ z=1/\gamma,\ x=B{\bf1},\ C=\mathrm{diag}(x),\ N=B-I\), and \(g=2Bx-x^2\). The first two clocks are \(1,1+u\) with \(u\ne0\), and their seed values are \(1,\kappa(u)\), where \(\kappa(u)=1+2u-u^2\). The previous actual front calculation supplies \(F_3=\langle g,Ng\rangle\), its injectivity on the first two rows, \((C-I)g=\kappa(u)Ng\), and \([B,R]{\bf1}=0\) with \(R=CB-BC-B^2\).

A cubic-pure third row cannot be phase Z (zero tap from row two). That phase would give \(g_3=\kappa(u)=0\), but \((Bg)_3=2-u\ne0\) through its only earlier tap. Thus it is phase A, with \(y=x_3=1+2u\). As in the visible-ghost proof, \((Bg)_3=g_3=0\) gives
\[
 h(u)=4u^3-12u^2+3u+2=0 .
\]
In particular \(\kappa(u)\ne0\): the cubic \(h\) is irreducible mod 19 and hence over the rationals, while \(\kappa\) has degree two. Both the quadratic and cubic stage-order relations \(Bx=x^2/2\), \(Bx^2=x^3/3\) hold (pointwise on each cubic-pure row).

Let \(W(X)=u-1+(2-u)X\) and \(U(X)=(X-1)(X-1-u)\). On rows one and two, \(W\) equals their actual seed and \(U\) vanishes. On row four, assume cubic purity as well. The contributions of the first two rows to \(BW(x)\) cancel because \(Bg=0\) on row four and the only other two seed entries there or before it are zero. They vanish termwise for \(BU(x)\). Thus the sole actual tap \(p=B_{43}\) at clock \(y\), and the unit diagonal at \(a=x_4\), give
\[
 pW(y)=JW(a)-W(a),\qquad pU(y)=JU(a)-U(a),
\]
where \(J\) is the polynomial primitive from zero. In particular
\[
 W(y)(JU(a)-U(a))-U(y)(JW(a)-W(a))=0. \tag{1}
\]
If \(a=y\), the row-three cubic purity gives \(JU(y)=U(y)\) by the same argument on that row. Then \(U(y)=2u^2\ne0\) forces \(p=0\). Equal row sum and equal \(Bx\) at the two rows determine the same two taps to the literal first/second rows (distinct clocks). Equal taps, clock and unit diagonal make the two stages equal on every tree, contradicting the full \(E_5\) rank. Thus \(a\ne y\).

The left side of (1), multiplied by six, is exactly
\[
a^2h(u)-2(a-1-2u)q_u(a),\qquad
q_u(a)=(2u^2-4u-1)a^2+(-12u^2+21u+6)a+6u^2-9u-3 .
\]
Consequently \(q_u(a)=0\), with no assumption about any other clock.

## 2. Exact rear branch when weight six is zero

If \(b_6\ne0\), use the previous literal Z or A rear model. For \(b_6=0\), use the following replacement. Put \(v=x_8-x_7\ne0\) and \(k=B_{76}\). By \(D(1)\),
\[
 b_8B_{86}=-b_7 k,\qquad b_8B_{87}=v b_7 .
\]
If \(k=0\), the whole sixth strict column vanishes; \(Be_6=e_6,\ Ce_6=x_6e_6,\ Re_6=-e_6\) give the same full reverse frame contradiction as before. Thus \(k\ne0\). The actual reverse rank proof of \(b[B,R]=0\) uses only the last two weights and distinct clocks, not \(b_6\). Its sixth column is \(b_8B_{87}k(2x_7-x_6-x_8)=0\), so \(x_6=x_8-2v\). Likewise the global physical row identity
\[
 bR(zI-C-I)=\kappa(v)bRN
\]
only needs the last two coordinates to identify its two members in \(\mathrm{Ann}(E_3)\). Here the sixth component of \(bR\) is \(-2v b_7k\); that of \(bRN\) is \(b_7(1-\kappa(v))k\). Since \(x_8=z-1\), the sixth component of the identity reads
\[
 -4v^2=\kappa(v)(1-\kappa(v)).
\]
Cancel \(v\ne0\): the genuine terminal-ghost phase **G** requires
\[
 j(v)=v^3-4v^2-v+2=0.
\]
Use the actual grade-two row \(bK_{\rm G}(zI-C)\) with \(K_{\rm G}(Y)=(Y-1)(Y-1-v)\). It clears the last three physical coordinates because \(b_6=0\) and its last two clocks in the reflected variable are \(1,1+v\). There is no weighted division across a ghost.

## 3. Fixed-fourth-clock crossing certificate

The actual front A grade-two lift and the rear grade-two lift (Z, A or G) clear three rows each. Their four grade-six crossing identities from the visible-ghost proof still apply with no middle pivot. Use that proof's notation \(F,G,T,L,M,S_i\); with \(G\) in this notation denoting the advanced reverse polynomial, not the phase label. In addition to \(Q=\langle F,G\rangle_0=0\) and \(zL=aT\), multiply the two-clock pairing by \(T\), substitute \(zM=x_5T\), and cancel only \(z\ne0\). This gives the necessary identity
\[
 z(TS_2-MS_1)-a(TS_1-MS_0)=0.
\]
These three equations are valid even when \(T=0\).

Use the integral quotient with basis \([1,\alpha,\alpha^2,\beta,\alpha\beta,\alpha^2\beta]\) specified by
\[
 \alpha=4u,\quad H=\alpha^3-12\alpha^2+12\alpha+32=0,\quad
 A=\alpha^2-8\alpha-8,\quad C_0=-6\alpha^2+42\alpha+48,\quad
 D_0=3\alpha^2-18\alpha-24,
 \quad \beta=Aa,\quad \beta^2+C_0\beta+AD_0=0.
\]
These are exactly \(16h(u)=0\) and the cleared monic lift of \(8q_u(a)=0\). The two latter causal polynomials become
\[
 C_1=AzL-\beta T,\qquad
 C_2=Az(TS_2-MS_1)-\beta(TS_1-MS_0).
\]
Every actual solution evaluates this finite free coefficient ring. Modulo 101 its reduction is a field: the cubic has no root, and \(C_0^2-4AD_0\) has quadratic character \(-1\) in the cubic field. The independent exact arithmetic performs the following checks:

| Rear phase | Projected pair in \(z\) | Exact lowest/highest exponents |
| --- | --- | --- |
| Z | \(Q,C_1\) | \([0,6],[0,6]\) |
| A | \(\mathrm{Res}_v(Q,C_1),\ \mathrm{Res}_v(Q,C_2)\) | \([8,29],[10,52]\) |
| G | \(\mathrm{Res}_v(Q,j),\ \mathrm{Res}_v(C_1,j)\) | \([0,18],[0,18]\) |

Here each model polynomial is cleared by rational constants and its globally divisible powers of the already nonzero \(z\). In A the Sylvester determinant degree bounds before leading cancellation are 36 and 60. The checker computes the exact initial coefficients of the determinant and of its reversed version by a signed column/subset expansion over the integral basis; it checks all the dropped endpoint coefficients and matches the first nonzero coefficients to their actual mod-101 residues. It independently evaluates and interpolates the residue determinant at enough distinct prime-subfield nodes for the **whole** degree bound, including evaluation points with apparent leading drops in \(v\). G uses bounds 18 and 18 and the same check. Z uses the directly checked degrees and determinant. After stripping only the exact nonzero-\(z\) factors, the displayed pairs have residue Bézout identity one at full degree. In Z the dividend's monomial zero check is not required; full degrees and coprimeness are checked directly.

The corresponding Sylvester determinant for the final pair is a unit in the residue coefficient algebra. Multiplication by it on the integral rank-six basis therefore has determinant nonzero modulo 101, and it is a unit after extension to the rational coefficient algebra. Its evaluation in any proposed characteristic-zero field cannot be zero. A common root would force a zero Sylvester determinant, so all three charts are impossible. This argument makes no claim that arbitrary characteristic-zero solutions of equations must reduce modulo 101.

## 4. A clock-stable hidden cubic plane is also impossible

If \(F_3\) is fully supported on ghosts and \(CF_3\subseteq F_3\), apply \((C-I)(C-(1+u)I)\) to a vector in \(F_3\). It belongs to \(F_3\) and kills the first two coordinates, hence is zero. Consequently every row with clock outside \(1,1+u\) is cubic-pure. The first three chronological clocks are distinct by the actual front phase proof, so row three is pure. If \(a=x_4\) is not a head clock, rows three and four are both pure, which has just been excluded.

If \(a\) is a head clock, let \(p_1,p_2,p_3\) be the physical fourth-row predecessor taps, and \(q=g_4\). Write \(x_2=1+u,\ y=1+2u,\ k_0=\kappa(u)\ne0\). The row sum, the definition of \(g\), the global clock/tap relation, and \(3 Bx^2-x^3=(B+C)g\) respectively give a four-equation linear system in \((p_1,p_2,p_3,q)\) with coefficient matrix
\[
\begin{pmatrix}
1&1&1&0\\
2&2x_2&2y&-1\\
k_0&k_0^2&0&-(a-1)\\
3k_0&3k_0x_2^2&3k_0y^2&-k_0(a+1)-(a-1)
\end{pmatrix}.
\]
The last identity follows by expanding \([B,R]{\bf1}=0\); it does not assume row-four purity. For \(a=1,x_2\) respectively, the resultants of these determinants with \(h(u)\) (cubic first) are \(-3612672,10273536\), checked in the exact replay. Thus the unique solutions are the literal row-one and row-two clones, respectively (the earlier row itself satisfies the same equations with padded zero taps). These are impossible.

If all cubic defects are hidden and there are exactly two ghosts, \(F_3\) is the coordinate plane on the literal first two rows by its head injection, so is clock-stable. With at least five distinct nonzero-weight clocks, clock stability follows from the [native hidden-clock invariance theorem](../../lean/RKCert/Research/SDIRKSevenEightStageGhostExclusion.lean): the two independent paid Legendre vectors in \(F_4\) leave precisely the hidden \(F_3\) in its ghost kernel. Thus the result is not restricted to a two-helper layout or to distinct physical clocks. The separate [four-clock companion](../strict-sdirk7-eight-real-four-clocks/README.md) handles the maximal four-ghost candidate without assuming clock stability.

## Replay

In this directory run `python3 -B solve.py` with Python 3 and SymPy (the shared adjacent crossing profile source is imported). The solver also accepts `--lean-data PATH` to emit its explicit modular Bézout coefficient arrays. The source `HiddenHeadScalar.lean` independently checks the fourth-row polynomial identity and the correctly signed terminal ghost cubic over a commutative ring, and the two finite-field formation tests on stock Lean. The emitted `HiddenHeadReceipts.lean` checks every coefficient of the three finite-field Bézout identities in bounded chunks on stock Lean; the four tested versions are 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The algebraic projections and degree guards are checked by the exact Python replay; no assembled native HasOrder wrapper is claimed.

