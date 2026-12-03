# Single-contact dispatch for all five evaluated sites of the moving dense-six head

Let a physical eleven-stage dense-six head have five evaluated sites:
0 and y are truthful primitive sites; a,b,c are bad primitive sites
with two genuine contrast modes and pairwise independent response
vectors. Assume full physical rank eleven through six, two safe
seventh-degree discrepancies in \(KP_1\), the standard two-actuator
attachment, eight distinct raw stages with all ordinary weights
nonzero, and exactly one shared old evaluation clock r. For the
nonsingular [movable three-bad two-mode opening](../erk12-f11-movable-three-bad-two-mode-head),
**no genuinely retained r, at any of the five possible old sites or
at any raw position, can give order twelve.** Here genuinely retained
means the actual padded incoming row differs from the corresponding
old row. A literal duplicate can instead be merged without changing
the method. No unrestricted stage bound is asserted.

The [separate Gaussian construction](../erk12-f11-three-bad-retained-gaussian-inlet)
shows why the two lowest adjoints alone do not settle this question.
The previous packets close a bad r in the
[interior](../erk12-f11-three-bad-retained-live-closure),
[penultimate](../erk12-f11-three-bad-penultimate-quartic-exclusion),
and [terminal](../erk12-f11-three-bad-terminal-contact-exclusion)
positions. The new work below closes **both truthful sites**, and also
gives a shorter interior proof applying to truthful and bad sites alike.

As before \(K=K_2L,\ K_2=X(X-y),\ L=(X-a)(X-b)(X-c)\),
\(T=1-X\), and N is the monic polynomial of the seven off-site raw
nodes. The signed scalar cardinal weights are fixed on twelve distinct
nodes by order twelve. Define \(G_i=\lambda_i K(c_i)N'(c_i)\) there.
Put \(M_r=U_r+\mu_r\) for bad r, \(M_r=U_r\) for truthful r. This
is the vector of actual marked seventh-profile values at r, since
safe profiles vanish there. It is **not** known to vanish merely
because clocks coincide. Write \(d_j=\lambda T^j B-\lambda
T^{j+1}/(j+1)\), and \(Z_t\) for the raw stage vector minus its
old decoded polynomial evaluated on those same raw stages.

## 1. Off-site canonical first row also for truthful r

The original pure six moments and the covariance tests (1) of the
interior packet hold with the three physical bad sites a,b,c.
Here let r be either truthful site. On all eight raw sites a single
physical pure column has a degree-at-most-four numerator P over
\(L [(X-r)N]'\), i.e. \(\lambda_iU_i=P(c_i)/
[L(c_i)((X-r)N)'(c_i)]\). At each bad s,
\(P(s)=-b_s\mu_s L'(s)(s-r)N(s)\). These follow by seven-degree
cardinal interpolation of the six pure moments, leaving two affine
barycentric parameters. For \(d_0\), the off-site safe tests give
numerator p constant over \(K N'\).

If \(p\ne0\), interpolate \(Q=pP/G\) on the seven off-site nodes.
In the five original marked tests, insert the degree-four polynomial
\((X-r)L\): old-site contributions and the retained raw contribution
all vanish, leaving \(\sum Q(c_i)/N'(c_i)=0\). Thus \(\deg Q\le5\).
Inserting the three respective bad-site cardinals among a,b,c,r
gives \(Q(s)=-\mu_s p/[K_2(s)/(s-r)]\), without using the
fourth (own-site) equation. The seven-node integrated Bezout identity is
\[
 pP(Y)=\int K(X)\frac{Q(Y)N(X)-Q(X)N(Y)}{X-Y}\,dX.
\]
The top two coefficients give \(Q\perp K P_1\); at all three bad
sites their true cardinal weights give \(Q\perp K/(X-s)\).
Thus \((X-y)Q\) is orthogonal through degree four for the
positive weight X and has degree at most six. The span of the monic
degree-five and degree-six orthogonal polynomials has only a
one-dimensional subspace vanishing at y (consecutive polynomials have
no common zero). Two independent Q are required by separate mode
values at a,b. This contradiction proves \(d_0\) is supported at r.
The bad-site version was proved separately in the interior packet. In
either case an off-site terminal must have clock 1.

## 2. A single physical rank argument for an interior r of either kind

Suppose the terminal is off-site and the off-site part of \(d_1\)
is nonzero. This is automatic if r is not the penultimate, by
strictness in its last two columns. The seven-site interpolation on
the off-site raw stages gives \(d_{1,i}=\kappa(c_i-1)/
[K(c_i)N'(c_i)]\), with \(\kappa\ne0\). Its six off-site nonterminal
entries are all nonzero; its terminal entry is zero. Among the seven
**nonterminal** slots write \(S_n\) for the span of \(Z_t\) through
size n there. They contain the safe K, XK, and \(CS_n\subseteq
S_{n+1}\) for \(n\ge7\), by the root-leaf identity. Also \(d_1\)
kills \(S_{10}\) by the original covariance identity. We split
according to the actual seventh profile at r.

* If \(M_r=0\), all seventh-size profiles vanish in that coordinate.
  On the other six nonterminal sites their rank is at least three.
  This is the two-mode rank proof in the penultimate packet: after
  subtracting compensated mass at r, the six pure moments on the seven
  off-site nodes have three sources only, with old weight \(W_s\)
  at each bad s (pooled exactly if \(s=r\)). If both modes lay in
  the safe \(KP_1\) after correction, both would give polynomials R
  with \(\deg R\le4,\ R(s)=-\mu_s/K_2(s)\), for which
  \((X-y)R\) is a multiple of the same \(J_5\). This contradicts
  their independent values at a,b. Starting from these at least
  three dimensions and their first three clock multiples fills all
  six off-site nonterminal coordinates: proper invariant subspaces
  cannot contain K, nonzero on those six distinct nodes. All these
  multiples still vanish at r. This contradicts the six nonzero
  off-site entries of \(d_1\).

* If \(M_r\ne0\), then \(S_7\) has dimension at least three (two
  safe directions and a column nonzero at r). It contains a vector
  nonzero in **every** nonterminal coordinate: add a suitable multiple
  of the safe K to this last column. A proper clock-invariant space
  cannot contain that vector. Since nonzero \(d_1\) kills \(S_{10}\),
  the dimensions of \(S_7,S_8,S_9,S_{10}\) must be exactly 3,4,5,6.
  Their annihilators are \(d_1P_3(C),d_1P_2(C),d_1P_1(C),d_1P_0(C)\):
  the six established nonzero entries suffice for Vandermonde
  independence. The direct \(d_2,d_3\) and transported
  \(d_1B,d_1TB\) rows kill the needed actual profiles through size
  nine and eight, respectively, by the unary-extension and leaf
  computations in the interior packet. For either kind of old
  contact the correctly compensated seventh-grade space contains
  every \(E h+Um\) with \(\deg h\le6\), zero entries at 0,y and
  \(h(s)=\mu_s m\) at a,b,c; these are safe \(KP_1\) plus the two
  actual modal generators. Hence the transport subtraction is
  valid here as well. Removing the terminal with \(T=d_1=0\), the
  [four-slot rigidity](../erk12-f12-live-four-slot-reverse-rigidity)
  and its zero-entry extension force \(d_{1,i}/\lambda_i\) to be a
  nonzero constant times \(T_i\) or \(T_i^2\) at every nonterminal
  site. Comparing on the six off-site nonterminal sites gives
  \(G_i T_i^{\ell-1}=\mathrm{const}\), with \(\ell=1\) or 2.

  Put \(F=(X-y)L\), a monic quartic, and \(N_6=N/(X-1)\).
  Actual degree-eleven scalar quadrature now gives
  \[
    \int_0^1 K(X)(1-X)^\ell F(X)\,dX
     =-\sum_{N_6(t)=0} G(t)(1-t)^{\ell-1}F(t)/N'_6(t)=0.
  \]
  The six-site barycentric sum of a quartic is zero. But \(K=XF\)
  and the integral is \(\int X(1-X)^\ell F^2>0\).
  This simple square obstruction is independent of Gaussian
  resonance, the choice of the old response plane and the position
  of r inside the seven nonterminal rows.

## 3. Penultimate and terminal exceptions for truthful r

If r is penultimate, the only remaining case is \(d_1\) supported
at r. Its coefficient there is nonzero, so \(M_r=0\), in this case
\(U_r=0\). All its original profiles vanish through ten and its
strict raw row \(B_r\) kills the cumulative grade-nine space on the
six earlier stages. If \(B_r=0\), this is the literal old truthful
row. Otherwise the [quartic proof](../erk12-f11-three-bad-penultimate-quartic-exclusion)
applies without modification to the seven off-site pure moments:
the three bad sources retain their old weights, now with none
pooled because r is truthful. Its six-earlier-site rank lower
bound of three, strict word identities, constant third-band ratio,
and nonzero \(B_r\) use only these three bad sources, the five
evaluations and the actual \(M_r=0\). It forces \(F=J_4\).
Both primes in that packet exclude every assignment of those four
roots to the actual moving head.

If r is terminal and \(r\ne1\), the nonzero terminal coefficient
of \(d_0\) forces \(M_r=0\), here \(U_r=0\), and \(Z_{t,r}=0\)
through eleven. The seven off-site pure moments again retain the same
three bad sources; the [terminal rank-four proof](../erk12-f11-three-bad-terminal-contact-exclusion)
makes \(S_{10}\) all seven earlier coordinates by positivity for X.
The actual \(B_r\) kills it and must vanish. The retained stage is
a literal duplicate. This includes a terminal contact at the origin.

The last case is the truthful terminal \(r=y=1\). No assumption on
its actual actuator is permissible. On the seven off-site stages the
six pure moments now have **four** possible effective sources: the three
old bad sources and the separate terminal effective source
\(-\lambda_rU_r\). With \(\widetilde L=(X-y)L\), each mode admits a
polynomial P of degree at most four over \(\widetilde L(c_i)N'(c_i)\)
for \(\lambda_iU_i\). At each of the three bad s one still has
\(P(s)=-b_s\mu_s\widetilde L'(s)N(s)\).

If the seventh-size rank on those seven earlier stages were less than
four, a nonzero mode combination would have corrected vector in the
safe \(KP_1\). As in the preceding proofs its actual actuator then
equals \(K_2 R\) there, with \(\deg R\le4\) and
\(R(s)=-\mu_s/K_2(s)\). Consequently \(P(c_i)=G_i V(c_i)\)
where \(V=(X-y)R\), of degree at most five. The seven-node integrated
Bezout identity with V and N yields \(V\perp KP_1\) from its two
highest coefficients and \(V\perp K/(X-s)\) at all three bad sites
from their scalar cardinal weights. These combine into
\[
                    \int_0^1 X(X-y)^2 R(X)P_4(X)\,dX=0 .
\]
Taking the test to be R gives \(R=0\), impossible for a nonzero mode
combination by independence at a,b. Thus \(S_7\) has rank four and
\(S_{10}\) is the full seven-dimensional space. Yet \(d_1\) kills it
and is zero at the terminal and nonzero at the distinct off-site
penultimate. This rules out the last truthful placement.
The bad-terminal \(r=1\) case is proved in its own packet.

The explicit low-order inlet and the four separate chronological
checks remain useful independent controls, but adjusting a single
retained old clock in this moving three-bad architecture cannot settle
the nineteen-stage upper question. No condition involving two retained
contacts or a dead raw weight was used or claimed.

## Replay

The source and own-site polynomial tests and the two final quartic-square
contradictions are checked using exact rational polynomial rank and
Gram determinants. The four earlier packets are pinned.

    sha256sum -c MANIFEST.sha256
    RK_RESEARCH_DIR=/path/to/ai-generated/research python3 -B verify.py | cmp - verify.log
