# Mixed second-forward-ghost gate after the fourth proper weight

## Scope

Use the actual normalized characteristic-zero no-local/no-early
invisible one-physical-dirty DIRK11/13 chart, with two pre-fourth
ghost clocks \(q,r\), proper reverse clock \(b=1\), and final
proper reverse clock \(a\). This note further assumes an
unweighted \(h\)-only row occurs strictly between actual \(b,a\)
in physical reverse order. No numerical ordering is assumed.
This is a necessary gate, not an unrestricted lower bound or a
proof that any candidate from the
[expanded anchor](../dirk11-thirteen-invisible-two-pre-fourth-expanded-anchor/README.md)
is realized.

Use the [ordinary guard proof](../dirk11-thirteen-invisible-two-pre-fourth-ordinary-guards/README.md)
and [actual two-pre-fourth ingress](../dirk11-thirteen-invisible-pointwise-zero-z1-two-pre-fourth-finite/README.md).
In particular use the literal anchors and terminal-zero paid
spaces, not just scalar quadrature. Let \(I\) denote anchored
integration, \(W(P)=wP(X)\), \(N=A^{\mathsf T}/z\) with physical
index reversed, and \(X=(1-c)/z\). Here \(z\) is the nonzero
original reverse clock at \(b\), not the dirty slot count.
Write \(B=\ell(X-q)\), \(R=XS\), and use the same
\(K_0,U,\varepsilon,T_2,\nu\) as in the expanded anchor:
\[
\begin{aligned}
 NW(R)-W(IR)&=K_0 G,\\
 NW(XR)-W(I(XR))&=UK_0G+\varepsilon L,\\
 N(X^2 V)+W(M_2)&=T_2G+\nu L,\qquad M_j=I(X^jP).
\end{aligned}
\]
The five physical \(h\)-only numbers are distinct and their
\(G,h\) entries all live. The old three proper weights have
\(V=0\). The only dirty row is literal forward second and
has \(g\ne0,\ h=w=0\); actual forward origin and terminal
are not among the proper-clock or ghost rows.

The tempting next weighted error on \(X^2R\) is redundant.
\(W((X-1)(X-a)R)\) is supported at most at the literal
forward origin. \(X\) kills the actual forward terminal, not
necessarily the forward origin. The latter is reverse last
and has zero diagonal, so the \(N\)-image is zero. The three
weighted errors obey a pure ordinary identity. The gate below
uses a different rooted payment and a literal forward primitive.

## 1. The first two forward ghosts and their anchored quadrature

At a ghost between \(b,a\), the weighted \(R\) and \(XR\)
inputs include only actual \(b\). Thus
\((U(s)-1)K_0(s)G_s=0\). The physical \(s\) differs from
\(q,r\), the only roots of \(K_0\), so \(U(s)=1\). The guard
\(U(1)\ne1\) makes the affine slope live; hence
\(s=(1-U_0)/U_1\) is the **only** intervening ghost.
The remaining two ghosts are after \(a\) in reverse, say
\(t,u\) in that order. In forward gauge write \(x=c_t/c_a\),
\(y=c_u/c_a\). Thus \(u,t\) are the first and second forward
rows after the one dirty row, then comes \(a\). The proper
interior \(a\) has \(c_a\ne0\).

Every pure weighted row pays \(C(5)\) on itself:
\(Ac^k-c^{k+1}/(k+1)\) belongs to the genuine \(F_{k+1}\)
for \(k\le4\); the first two vanish by \(C(2)\), the third
is \(g\), the last two lie in \(F_4=\langle g,h\rangle\),
\(F_5=\langle g,h,ch\rangle\). All these entries vanish
at \(a\). Also \(A_{a,\mathrm{dirty}}=0\) because
\(h=(A-\xi/2)g\) and the sole \(g\) entry is live, and
\((Ah)_a=0\) because \(Ah\in F_5\).
Hence the \(a\) row pays exact degree four with endpoints
\(0,1\) and only \(x,y\) as additional donor clocks.
If they collapse to at most one extra clock \(v\), the nodal
tests \(t(t-1)(t-v)\) and \(t^2(t-1)(t-v)\) have integrals
\(-1/12+v/6\), \(-1/20+v/12\). The first forces \(v=1/2\)
and the second is then nonzero. This covers fewer than
one extra clock as well. Hence \(x,y\) are distinct and
neither is \(0\) or \(1\), without assuming anything about
numeric ghost aliases away from this first pure row.

The degree-four nodal test gives \(10xy-5(x+y)+3=0\);
in particular \(2x-1\) and \(2y-1\) do not vanish.
Write \(J=10x-5\), \(D=5x-3\); then \(Jy=D\).
With \(d_a=A_{aa}/c_a\), the own cardinal integral gives
\[
 12(x-1)(5x-2)d_a=Q(x),\qquad Q(x)=10x^2-12x+3. \tag{A}
\]
Indeed if \(v=x+y\), the integral is \(d_a(42-30v)=6-5v\).
Multiply by \(J\) and use \(Jy=D\). Also \(5x-2\ne0\),
since \(x=2/5\) would force \(y=1\).

For taps \(w_t=A_{a,t}/c_a,\ w_u=A_{a,u}/c_a\), the
\(t(t-1)\) and \(t^2(t-1)\) tests give
\[
 12(x-y)w_t x(x-1)=2y-1,\qquad
 12(y-x)w_u y(y-1)=2x-1 .
\]
Both taps are live only after checking these clock losses.
With \(F(v)=(2v-1)v(v-1)\), the undivided relation is
\(w_tF(x)+w_uF(y)=0\), and the true \(Ah\) read is
\(w_th_t+w_uh_u=0\). Thus
\(w_t(h_tF(y)-h_uF(x))=0\). The proven tap and clock lives
permit \(k=h_t/h_u=F(x)/F(y)\). No contact or zero tap is
excluded by an unearned division in the marked ratio.

## 2. Literal second-forward-ghost equation

Let \(\eta=\xi/c_a\) and
\(\lambda_d=A_{u,\mathrm{dirty}}/c_a\). The true first two
nonconstant primitives at **first** ghost \(u\) imply,
after subtracting to remove its own diagonal:
\[
             6\lambda_d\eta(\eta-y)=-y^3.
\]
These primitives are legitimate because \(C(2)\) and
\(g_u=0\) hold; no higher \(C(j)\) is presumed at a ghost.
At **second** ghost \(t\) the dirty tap is \(k\lambda_d\)
from \(h=(A-\xi/2)g\). Its tap to \(u\) may be any \(p\).
For \(d_t=A_{tt}/c_a\), the true primitives are
\[
 2(k\lambda_d\eta+py+d_t x)=x^2,\qquad
 3(k\lambda_d\eta^2+py^2+d_t x^2)=x^3 .
\]
Using the first identity removes both dirty parameters
and \(p\):
\[
 6d_t x(x-y)-2x^3+3yx^2=k y^3.
\]
Putting in the undivided marked ratio and \(Jy=D\), the
complete denominator-cleared factor is
\[
 -x(5x-3)(10x^2-10x+3)
     \bigl((12-30x)d_t+P_3(x)\bigr),
 \qquad P_3(x)=50x^3-100x^2+69x-15 .
\]
The three prefactors are live: \(x\ne0\),
\(5x-3=Jy\ne0\), and \(10x^2-10x+3=J(x-y)\ne0\).
Consequently
\[
                (12-30x)d_t+P_3(x)=0. \tag{B}
\]

## 3. Paid reverse read cancels the unknown weighted carrier

The genuine marked row
\[
       N(X^3V)+W(M_3)=T_3(X)G+(\eta_0+\eta_1X)L,
       \qquad \deg T_3\le4
\]
belongs to \(Z_7\). The first term is paid by \(X^3G\in Z_6\)
and \(NZ_6\subset Z_7\); the weighted part uses the true
degree-six primitive error with \(7+3+1=11\). The
terminal-zero \(Z_7\) is exactly \(G\mathcal P_4+L\mathcal P_1\).
Indeed its \(E_3\)-annihilator condition kills four ordinary
powers and the sole \(g\) coordinate. Five distinct live
ghosts split off \(G\mathcal P_4\); six remaining nonterminal
pure sites leave a two-dimensional annihilator, precisely
\(L\mathcal P_1\) by the ordinary barycentric basis.

Let \(\Pi=(X-q)(X-r)(X-s)\), \(\gamma_a=G_a/w_a\).
The weighted identities give these actual normalized taps
at each sampled ghost (including zero taps to later rows):
\[
 \alpha_a=\frac{(U-1)K_0}{(a-1)R(a)},\qquad
 \alpha_b=\frac{K_0-R(a)\alpha_a}{R(1)} .
\]
Their actual readings are \(N_{j,a}w_a/G_j,N_{j,b}w_b/G_j\).
No contribution is hidden at forward origin (reverse last),
dirty (zero weight), actual forward terminal (\(R(0)=0\)),
or old three (\(S=0\)). The denominators \(a-1,R(a),R(1)\)
are live by the proper ordinary numbers. In particular
\(\alpha_a\) is a constant multiple of \(\Pi\) even when
\(a\) numerically aliases a ghost.

Write \(\Pi=X^3+p_2X^2+p_1X+p_0\). At \(t\), \(N(\Pi V)\)
has only its own ghost contribution and the weighted \(a,b\)
contributions: earlier ghosts are roots of \(\Pi\), earlier
old weighted \(V\)'s are zero. Since the genuine commuting
cubic gives \(NXV=XNV-N^2V\), the exact diagonal read is
\[
 \frac{A_{tt}}{z}
 =\left.
 \frac{T_3+p_2T_2+p_1(XB-C)+p_0B
 -\Pi(1)\alpha_b(\gamma_b-P(1))
 -\Pi(a)\alpha_a(\gamma_a-P(a))}{\Pi}
 \right|_{X_t}.
\]
The numerator vanishes at \(q,r,s\) by the same actual
zero/weighted-only chronological reads. This is a polynomial
quotient of degree at most one, not a rational approximation;
its read at \(t\) divides only differences of actual distinct
ghosts. The weighted own reverse diagonal at \(a\), from
\(NW(XR)-NW(R)\), has carrier coefficient \(\alpha_a(a)\).
The quotient coefficient is \(-\Pi(a)\alpha_a/\Pi=-\alpha_a(a)\).
Scale both by \(z/c_a\):
\[
 d_a=d_0+d_H\gamma_a,\qquad d_t=t_0+t_1x-d_H\gamma_a.
\]
The sum is independent of \(\gamma_a\), including \(d_H=0\)
when \(\Pi(a)=0\). Combine (A),(B), with no division by \(d_H\):
\[
 2(x-1)\bigl(P_3(x)-6(5x-2)(d_0+t_0+t_1x)\bigr)+Q(x)=0. \tag{C}
\]
This is the mixed carrier-free quartic, not obtained by
another pure weighted moment.

The companion Lean module **RKCert/ReviewedNative/DIRK11TwoPreFourthMixed.lean**
checks four denominator-free scalar bridges over commutative
rings, not the full rooted ingress.

## 4. The actual forward cubic head pins both clocks and diagonals

There is a stronger identity using genuine \(F_4\), not
claiming \(C(4)\) at the two ghosts. The true head
\(Ac^3-c^4/4\in F_4=\langle g,h\rangle\) has \(t/u\)
ratio \(k=h_t/h_u\), because \(g=0\) at both. Subtract
\(k\) times the first ghost \(u\) equation from the second
\(t\) equation to cancel the dirty \(c^3\) input. With
\(d_u=A_{uu}/c_a\) the resulting true marked primitive is
\[
 4\bigl((p-k d_u)y^3+d_t x^3\bigr)=x^4-k y^4 .
\]
Subtract the corresponding true lower-degree comparative
primitive (second power, multiplied by \(y\)) to get
\[
 12d_t x^2(x-y)=3x^4-4y x^3+k y^4.
\]
Eliminate \(d_t\) using the actual second-ghost identity
before its simplification in Section 2:
\[
                 x^3(x-2y)+k y^3(2x-y)=0. \tag{D}
\]
Apply \(kF(y)=F(x)\), \(Jy=D\) (here \(D=5x-3\) as a
symbol, not the equation label). The full numerator of
\((\text{D})F(y)\) multiplied by \(J^4\) is exactly
\[
             x(5x-3)(10x^2-10x+3)Q(x)^2 .
\]
All removed factors are live for actual clock reasons,
not because a modular test omitted them:
\(x\ne0\), \(5x-3=Jy\ne0\), and
\(10x^2-10x+3=J(x-y)\ne0\), proved in Section 1.
Since the coefficient field has no nilpotents, this gives
\[
 Q(x)=0,\qquad
  x+y=\frac65,\quad xy=\frac3{10},\qquad
 d_a=0,\quad d_t=1-x .
\]
The sum follows from \(x^2J+xD\) or directly
\(Q(x)(2x-1)\) reduction in \(Jy=D\); equivalently
\(J(6/5-x)-D=-Q(x)\).
The product follows from the nodal equation.
Equation (A) gives \(d_a=0\) using \(x\ne1,2/5\).
Equation (B) gives \(d_t=1-x\), since substitution has
remainder exactly \((5x-1)Q(x)\), and \(12-30x\ne0\).
Thus the first forward pure weighted row has zero own diagonal
and its two preceding physical ghost clocks are the two interior
three-node Radau numbers relative to that row, in either order.
No ordering of the coefficient field is needed.

There is also a pure carrier consequence for the already
paid polynomial \(T_3\): its leading quartic coefficient
equals **1**. To see it, \(Ah\in F_5\), and its coefficient
on \(g\) is zero because \((Ah)_{\rm dirty}=0\) at the
second physical forward row, where \(g\) is live. Thus
\(Ah=(\varphi_0+\varphi_1 c)h\).
In forward normalized gauge the difference between the two
\(Ah/h\) values is
\[
 \frac{(Ah)_t}{c_a h_t}-\frac{(Ah)_u}{c_a h_u}
 =d_t+\frac{x^2-k y^2-2d_t x}{2k y},
\]
using the paired true first nonconstant primitive. Add
\(x-y\) and multiply by \(2k y F(y)\), a live factor by
Section 1. With \(d_t=1-x\), the result is
\[
 F(y)x(3x-2)-F(x)y(3y-2)
 =-xy(x-y)(6xy-4x-4y+3)=0.
\]
Thus \(\varphi_1=-1\). Scaling and reflecting makes
\(N^{\mathsf T}h=(\text{constant}+X)h\).
Moreover \(h^T X^4G\ne0\): the four lower moments
\(h^T X^jG\) for \(j\le3\) vanish by paid order, and the
five live \(hG\) coordinates at distinct ghosts cannot
also annihilate the fifth by Vandermonde. All weighted
primitive terms and \(L\) are killed by \(h\), and \(hV=hG\).
Pairing the honest grade-seven \(T_3\) row with \(h\) then
shows \([X^4]T_3=1\).

The Lean module includes the cubic-head elimination and
complete factorization, diagonal factor, and last slope
factorization over commutative rings. Applying field
cancellation and using physical chronology, paid flags,
and moment ranks are the separate arguments above.
