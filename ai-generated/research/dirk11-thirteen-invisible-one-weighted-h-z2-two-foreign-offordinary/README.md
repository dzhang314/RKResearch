# Two foreign \(h\)-only heads and a foreign weighted head in DIRK11/13

**Result.** In the characteristic-zero normalized invisible one-numerical
cubic-dirty DIRK11/13 chart with \(q=1,z=2,\alpha=\nu=0\), suppose both
\(h\)-only ghosts and the weighted fourth-head number are genuinely foreign
(outside all seven ordinary numbers). This remaining case is impossible.
Together with the
[ordinary weighted-head two-foreign exclusion](../dirk11-thirteen-invisible-one-weighted-h-z2-two-foreign-ordinary/README.md)
and the earlier ordinary/terminal \(h\)-only alias results,
this completes the normalized \(q=1,z=2\) chart. This is not an
unrestricted lower bound for DIRK11: the real interval stays **13–14**.

## 1. A genuine affine-over-cubic shadow

Use the [exact physical census and degree-30 clock ingress](../dirk11-thirteen-invisible-one-weighted-h-z2-clock/README.md).
The weighted head is an equal-\(h\), opposed-weight pair at a foreign
number, so mask it by \(W'(Q)=W(Q)-Q(x)G/k\), where \(x\) is its
normalized number and \(G_i/b_i=k\ne0\) on both members. This only
changes the test input, never the tableau. Use \(X=(1-c)/z_*\) with
actual nonzero reverse pivot \(z_*\), \(N=A^{\mathsf T}/z_*\) in
literal reverse order, \(u,v\) for the two other foreign heads, and
\(\eta\) for the same-clock dirties. The four live \(h\) numbers
\(x,u,v,\eta\) are distinct. The first masked \(x_1\) has
\(G\ne0,D=0\); \(x_2\) and all four original ghosts have live \(D\).
The pure ordinary weights have no numerical aliases from these
three heads. The dirty \(D\)s cancel on every pure moment—even
if their number is ordinary—and \(D_T=0\).

The actual primitive fits, with zero outputs through the third
corrected ordinary weight, are
\[
 \begin{gathered}
 P=Xm,\quad m=X^2+rX+s,\quad s=r^2/(r+6),\quad
 V=W'(P),\quad \mathcal C=XN-NX-N^2,\quad\mathcal CV=0,\\
 NV=W'(IP)+\ell D,\qquad
 N^2V=W'(I^2P)+\ell\Psi D,\qquad \ell\ne0,\\
 \Psi(X)=((4r+3)X-r)/(5(2r+3)),\quad
 I^2P-\Psi IP=\Xi P,\quad\Xi=-rX(X-1)/(10(2r+3)).
 \end{gathered}\tag{1}
\]
They use the actual no-departure ingress, since \(G_i/b_i=k\)
on both foreign weighted members. The \(G\) coefficients are
removed by the literal zero reads at the first \(x_1\).
The first two corrected proper ordinary weights are the old
roots of \(m\); the third is pivot 1. The fourth and fifth
are \(b,a\) respectively, in either assignment of the exact
monic complement. None of the \(D\)-live ghosts nor \(x_2\)
is through pivot; the origin and terminal are the actual
endpoints, respectively last and first in reverse.

Define
\[
 \begin{gathered}
 F=(X-x)(X-u)(X-v),\qquad H=(X-\eta)F,\qquad
 M_*=(X-1/z_*)(X-1)m(X)(X-a)(X-b),\\
 H_*(X)=XJ_4(z_*X).
 \end{gathered}
\]
The actual quadratic multiplier of \(h\) in the sextic identity
vanishes at \(\eta\) and remainingly is affine \(L\), allowing
a constant. For each genuine foreign \(h\) number
\(w=x,u,v\), its nondirty physical head value is
\(S_0 M_*(w)/[(w-\eta)L(w)]\) for some nonzero scale \(S_0\),
also equal on the pair at \(x\). In particular \(L(w)\ne0\).
The numerical \(Dh\) sums kill three powers and are
\(C_0/H'(w)\) at the four \(h\)-numbers, \(C_0\ne0\).
Thus the pure \(D\)-sums on the three foreign heads are
\(C_0 L(w)/(S_0M_*(w)F'(w))\).
The degree-five ordinary Lagrange cardinals, with the
partial fractions of \(L/F\), give
\[
 D_j^{\mathrm{num}}
    =\frac{C_0 L(j)}{S_0 M_*'(j)F(j)}
\]
at each ordinary nonterminal \(j\). At a pure ordinary
interior this is its individual \(D_i\) because there is
no unweighted head alias and the two dirty entries cancel.
Using \(b_i j J_4(z_*j)M_*'(j)=K_J\ne0\), the exact shadow is
\[
 \ell D_i/b_i=-H_*(j)\Lambda(j)/F(j),\qquad
 \deg\Lambda\le1 ,\tag{2}
\]
with \(\Lambda\) a nonzero scale multiple of \(L\).
We may absorb constants into \(S\), so that at any
\(w=x,u,v\) its normalized physical head is
\(h(w)/S=M_*(w)/[(w-\eta)\Lambda(w)]\) with one live \(S\).
No condition on the affine slope or on \(\Lambda(\eta)\) is
assumed.

## 2. Four actual reads, one free coefficient, and the next event

Put \(g_j=(NV)_j/b_j,\ j_j=(N^2V)_j/b_j\),
\(U_j=IP(j)-g_j\) at the pure ordinary interiors.
The three zero outputs and the fourth-driver formula
below give the exact interpolation
\[
 U_j F(j)=H_*(j)\Lambda(j),\qquad
 j\in\{\text{two old roots},1,b\}.\tag{3}
\]
At the three early numbers \(U_j=IP(j)\). At \(b\), use
\(j_b=\Psi(b)g_b+\Xi(b)P(b)\) and the actual commutator
\(j_b=(b-1)(g_b-d_bP(b))\), with \(d_b=N_{bb}\).
These give two cases:
* With a \(D\)-live zero weight before \(b\) after pivot, the
  [actual first-ghost detector](../dirk11-thirteen-invisible-one-weighted-h-z2-foreign-dirty/README.md#4-reuse-of-the-first-ghost-gate-outside-the-preceding-alias-scope)
  pays \(d_b=0\). The lead ghost is at
  \(\rho=q_*=(3r+5)/(2(r+2))\) from \(\Psi(\rho)=\rho-1\).
  Thus \(g_b=\Xi(b)P(b)/(b-1-\Psi(b))\).
* With no such pre-ghost, all earlier \(NV\) is zero.
  The actual \(j_b=d_bg_b\) then gives
  \(d_b=\vartheta(b-1)\), \(g_b=\vartheta(b-1)P(b)/(1-\vartheta)\),
  and the genuine monic quadratic after division by \(b-1\)
  of
  \[
   (b-1)\vartheta^2-\Psi(b)\vartheta
         -(\Xi(b)/(b-1))(1-\vartheta)=0 .
  \]
  Here \(\vartheta\ne0,1\) follows from the actual fourth
  equations and \(\Xi(b)P(b)(b-1)\ne0\); both possible
  roots are kept. The
  [true compensated flag proof](../dirk11-thirteen-invisible-one-weighted-h-z2-late-ordinary-alias/README.md#4-alias-fourth-without-a-preceding-d-live-event)
  gives \(\mathcal C E=0\), \(E=NV-\vartheta(X-1)V/(1-\vartheta)\),
  zero through \(b\). It uses the three live early \(D\)
  samples and the true fourth diagonal, not an alias
  assumption. At the first next event, either pure \(a\)
  or a \(D\)-live ghost, \(NE=0\) by first possible support.
  If it is a ghost its number is
  \(\rho=(\psi_0+\vartheta)/(\vartheta-\psi_1)\),
  \(\Psi=\psi_0+\psi_1X\). If it is \(a\), the additional
  pure equation \(j_a=\vartheta(a-1)g_a\) is required.

Put \(F=X^3+tX^2+f_1X+f_0\), \(\Lambda=l_0+l_1X\).
For fixed free parameter \(t\), (3) has rows
\((U_j,jU_j,-H_*(j),-jH_*(j))\) and right hand side
\(-U_j(j^3+t j^2)\) in \((f_0,f_1,l_0,l_1)\).
The replay checks its determinant a unit in both driver
cases, including both diagonal roots when present.
Consequently \(f_0,f_1,l_0,l_1\) are affine in \(t\).
Write the monic pencil \(F^{(0)}+tF^{(1)}\),
\(F^{(1)}\) monic quadratic. No slope or \(U_b\)
on its own is divided. The relevant ghost \(\rho\)
is outside all seven ordinary numbers by the exact
ordinary role checks.

If the lead ghost is a foreign head instead of dirty,
\(F(\rho)=0\) and the live leader \(F^{(1)}(\rho)\)
fixes \(t\) exactly. This head is then forward *after*
the first pure \(a\) (if it is \(x_2\), the other
\(x_1\) is also forward later). At \(a\) the combined
dirty tap is zero because \(g=h=0\), and its genuine
\(C(5)\) holds on all four positive powers. The other
two normalized foreign numbers are the roots of
\(F/(X-\rho)\). For their true forward numbers
\(s_1,s_2\), and \(A=1-z_*a\), the degree-four nodal
input \(X(X-s_1)(X-s_2)(X-A)\) must have primitive
zero at \(A\) since it kills all available taps,
**including** the current diagonal. Its primitive is
\(A^3[-3A^2+5A(s_1+s_2)-10s_1s_2]/60\).
The replay checks the factor in brackets is a unit
for that exact cubic specialization, in both pre and
post driver cases. Thus a lead ghost must be dirty.

## 3. A dirty lead makes a pure \(Ah\) numerator have only forbidden roots

In this alternative \(\eta=\rho\) and \(F(\rho)\ne0\).
The dirty row is \(j_2\), since \(j_1\) is literal
forward stage 2 and cannot precede \(a\) in reverse.
This holds whether the dirty lead is before or after
\(b\). In either case \(j_2\) is **not available** at
the literal first pure forward interior \(a\).
At \(a\), \(F_5=\langle g,h,ch\rangle\) gives actual
\(C(5)\) and \(Ah=0\). The dirty class contributes no
pure moments because \(Ag=0\). The only potential
nonzero numerical donors are \(A\) itself and the
three forward head numbers \(w^\flat=1-z_*w\) for
\(w=x,u,v\); \(O\) at zero is harmless. A missing
head has physical tap zero. The true degree-four
cardinal at that number is still a valid sample:
its primitive at \(A\) must then be zero. Thus
one can use all three cardinal formulas **without
assuming their chronological availability** in this
dirty-led branch. Also \(j_1\) has \(h=0\).

Let \(z=z_*\), and \(\Phi(T)=\prod_{F(w)=0}(T-w^\flat)\).
For a normalized head \(w\), write
\(Q_w(T)=\Phi(T)/(T-w^\flat)\).
The anchored cardinal for its head is
\[
 B_w(T)=\frac{T(T-A)Q_w(T)}
             {w^\flat(w^\flat-A)\Phi'(w^\flat)} .
\]
Both donor factors in \(M_*(w)\) at \(w=1/z,a\)
cancel the first two denominator factors:
\(w^\flat(w^\flat-A)\Phi'(w^\flat)
=z^4(w-1/z)(w-a)F'(w)\).
Define \(O(X)=(X-1)m(X)(X-b)\) and
\(R(X)=O(X)C(X)\), where
\(C(w)= I[T(T-A)Q_w(T)](A)\).
The pure actual row \(Ah=0\), divided by \(S\),
therefore requires
\[
 \sum_{F(w)=0}
      \frac{R(w)}{(w-\rho)\Lambda(w)F'(w)}=0 .\tag{4}
\]
Only the factor \(z^{-4}\ne0\) was omitted.
The three denominators are live by the exact distinct
physical head numbers and sextic values. In particular
\(\mathcal N=\operatorname{Norm}_F\Lambda\ne0\).

### 3.1 A polynomial numerator with a universal degree-four bound

Define
\[
\begin{split}
 \mathcal N&=l_0^3-tl_0^2l_1+f_1l_0l_1^2-f_0l_1^3,\\
 A_\rho&=X^2+(t+\rho)X+f_1+t\rho+\rho^2,\\
 A_\Lambda&=l_1^2X^2+(tl_1^2-l_0l_1)X
                   +l_0^2-tl_0l_1+f_1l_1^2 .
\end{split}
\]
Then \((X-\rho)A_\rho\equiv-F(\rho)\) and
\(\Lambda A_\Lambda\equiv\mathcal N\) modulo \(F\).
These hold even if \(l_1=0\) or \(\Lambda(\rho)=0\).
Lagrange coefficient extraction at the three simple roots of
the actual monic cubic gives (4) as
\[
 \frac{\mathcal T(t)}{F(\rho)\mathcal N},\qquad
 \mathcal T(t)=-[X^2]\operatorname{rem}_F(R A_\rho A_\Lambda).
\]
Here \(\mathcal T\) is a **polynomial** in \(t\) because
\(F\) is monic; no variable divisions entered its definition.

The following proves \(\deg_t\mathcal T\le4\) uniformly,
so a modular high-coefficient drop alone is not used.
The coefficients of \(Q_w\) are
\[
 Q_w(T)=T^2+[-2-z(w+t)]T
              +[1+z(w+t)+z^2(w^2+t w+f_1)].
\]
Thus \(C(X)\) has the form
\(A_2(X^2+tX+f_1)+D_1(X+t)+D_0\) with constant
coefficients in \(t\). The top three \(X\)-coefficients
of \(R=OC\) are therefore \(A_2,\ A_2t+A_1,\
A_2 f_1+A_1t+A_0\), for constants \(A_i\) in \(t\).

For the degree proof only, work first over the rational
function field of independent coefficients of the affine
pencil, \(O,C,\rho\). Generic \(F\) has simple roots and
no contact with \(\rho\) or the simple affine root
\(\lambda=-l_0/l_1\). Since \(\mathcal T\) is polynomial
in those coefficients, a generic degree bound transfers
to every specialization, even at contacts, constant
\(\Lambda\), or \(\Lambda(\rho)=0\).
The sum (4) equals the \(X^{-1}\) coefficient of
\(R/[F(X)(X-\rho)\Lambda(X)]\) at infinity minus
the residues at \(\rho,\lambda\). Multiply by
\(F(\rho)\mathcal N\).
* Put \(d=l_0-\rho l_1\). The leading denominator
  coefficients are \(l_1,\ tl_1+d,\ td+f_1l_1-\rho l_0\).
  Using the three top numerator coefficients above,
  the numerator of the \(X^{-1}\) coefficient, over
  \(l_1^3\), simplifies exactly to
  \(A_0l_1^2-A_1d l_1+A_2(d^2+\rho l_0l_1)\).
  It has \(t\)-degree at most two. Since generically
  \(l_1\) has \(t\)-degree one, and
  \(\deg_t(F(\rho)\mathcal N)\le1+4\),
  this term has order at \(t=\infty\) at most four.
* The contribution of the \(\rho\)-residue after
  multiplication is \(R(\rho)\mathcal N/\Lambda(\rho)\),
  of order at most \(1+4-1=4\).
* For the \(\lambda\)-residue use
  \(\mathcal N=-l_1^3 F(\lambda)\). The product after
  this cancellation is \(-F(\rho)l_1^2R(\lambda)/(\lambda-\rho)\),
  of order at most \(1+2+1=4\), since \(\lambda\) has
  bounded order at infinity and generically
  \(\lambda-\rho\) has order zero.
This proves the degree bound. The three cleared
coefficient identities are checked also in **degree-identity.py**.

### 3.2 Four interpolation contacts exhaust the polynomial

For each of the four actual interpolation roles \(j\) in (3)
the exact replay checks \(F^{(1)}(j)\ne0\), and that the four
parameters \(t_j=-F^{(0)}(j)/F^{(1)}(j)\) are distinct.
At \(t_j\), \(F(j)=0\), and (3) with \(H_*(j)\ne0\) gives
\(\Lambda(j)=0\). Thus \(\mathcal N(t_j)=0\).
Also \(\mathcal T(t_j)=0\) **exactly**, not merely modulo a
prime: \(O(j)=0\), and either \(\Lambda=0\) identically
there, making \(A_\Lambda=0\), or \(O\) is divisible by
the live affine \(\Lambda\). In the latter case
\(O A_\Lambda\equiv0\bmod F\) by the displayed adjugate
identity at that \(t_j\). This argument does not require
the degenerate contact cubic to remain squarefree.

The degree-four leading coefficients of \(\mathcal N,\mathcal T\)
are checked live in the **whole** relevant clock towers.
The uniform degree bound and four distinct known roots
force \(\mathcal T\) to be a nonzero constant multiple
of \(\mathcal N\) in every permissible characteristic-zero
field. But at an actual tableau \(\mathcal N\ne0\) by
the three live head denominators. This contradicts
(4), finishing both dirty-led cases. A second \(Ah\)
row at \(b\) is not needed and is not assumed.

## 4. No pre-ghost and immediate fifth also fails

The only alternative still available would be pure \(a\)
as the first next event in the compensated case.
Then \(NE_a=0\) gives \(j_a=\vartheta(a-1)g_a\).
By (1) the genuine scalar
\(g_a=\Xi(a)P(a)/(\vartheta(a-1)-\Psi(a))\) is fixed
(the denominator is live by the ordinary role gate).
This adds a fifth linear row \(U_a F(a)=H_*(a)\Lambda(a)\)
to the pencil in (3). The exact replay verifies its
leader in \(t\) is live, so it fixes \(F,\Lambda\).
It also checks the actual divided output
\[
 E_a/b_a=g_a-\frac{\vartheta}{1-\vartheta}(a-1)P(a)\ne0 .
\]
Since \(E\) was literally zero through \(b\) and at any
intervening possibilities (no \(D\)-live event), the
first-support commutator \(\mathcal C E=0\) forces the
**actual fifth diagonal** \(d_a=0\).

In forward all three head donors are before \(a\) in
this chronology: their \(D\)-live versions all followed
\(a\) in reverse. Both dirties may be available, but their
combined tap is zero in the true pure \(C(5)\) moments
since \(Ag=0\) at \(a\). There is no \(a\) diagonal and
no earlier pure interior. Thus the literal anchored
degree-four test \(T\Phi(T)\) annihilates all its donor
inputs and would require \((I[T\Phi(T)])(A)=0\).
The replay shows this is a unit for the actual cubic
fixed by the fifth reverse row. This contradicts the
last chronology and completes the chart.

## 5. Exact replay and scope

Run **python3 degree-identity.py** and
**python3 check.py --prime 103 --prime 127** with SymPy
and python-flint. The latter recomputes the rational
degree-30 Jacobi projection, the unique \(r\) ratio,
both old and complementary assignments, and in the
post case both monic diagonal roots. The clock towers
have rank 120 before and 240 after the diagonal
quadratic, retaining both old-order assignments.
It checks all actual new division leaders, the missing
donor nodal units, the four contact parameters and
degree-four leaders, and the independent final
zero-diagonal primitive. The seven ordinary ghost
roles are checked fully at 103.
These use fixed monic bases; nonzero modular
multiplication determinants give nonzero rational
determinants in every characteristic-zero field
under each permitted root assignment.
The universal degree bound and exact ordinary contact
factor argument are supplied above, not inferred
from one modular factorization. No ordering,
integrality of a hypothetical tableau, or
analytic realization is assumed.
