# A single disjoint repeat in the real 12+8 degree-seven fold: frame and nonzero-pool exclusion

This is a scoped order-fourteen exclusion, not a general restriction on
twenty-stage DIRK tableaux. Use the real twelve-old/eight-new fold and
the literal old hypotheses of the
[shared-endpoint transfer](../dirk14-degree-seven-c2-two-anchor-single-overlap-cap/README.md):
a degree-seven decoder with kernel $F_6$, five distinct literal pure
old copies containing both endpoints and supporting all old weight,
old padded ranks $5,6,7$, and the actual sixth old primitive defect zero
at those endpoints but live at some pure copy. The new block has eight
individually nonzero physical weights and exactly seven numerical labels,
all disjoint from the old pure labels. One new label occurs twice and
the other six occur once. No assumptions on chronology, signs, or
separation distances are made. This leaf recovers the exact adjoint
frame for both pools and rules out a **nonzero pooled weight** on the
repeated pair. Zero individual weights, other multiplicities, and old
overlaps are not included.

## True column spaces in the original physical rows

Use $X=1-c$, and let $B$ be the monic hull of the five pure old
copies. Put $Z_m$ equal to the actual rooted residual span through
size $m$ and $W_m=Z_m^\perp$ in the eight physical new coordinates.
The old rank proof in the shared-endpoint transfer applies here
without its specified placement. Indeed all seven numerical new
sites are off $B$, so evaluations of $BP_3$ are injective.
The two old degree-at-most-seven directions are
$D(F_7+cF_7)\subset Z_8$. Adding an actual second leaf pad
and the actual size-nine scalar corolla gives $BP_3\subset Z_9$.
The decoder clock commutator and corrected unary commutator vanish
at the five old pure copies, have degree at most eight, and belong to
$BP_3$. Thus $XZ_m,NZ_m\subset Z_{m+1}$ for $m\ge8$, where $N$ is
the actual new residual action. The two correction residuals satisfy
$\gamma_6\in Z_8$, $\gamma_7\in Z_9$. In particular
$BP_{m-6}\subset Z_m$ for $9\le m\le13$.

The original unary tests with leaf pads give
$D_j=N^\top(wX^j)-wX^{j+1}/(j+1)\in W_{13-j}$
for $0\le j\le5$, and the actual printed sixth correction
has moments zero through degree five. The scalar rule pays every
polynomial through degree thirteen. These are conclusions about the
original physical tableau, not constraints on a trial auxiliary row.

Reverse the physical new chronology throughout. Number the two
copies at $X=s_0$ in this order as $a<b$ and write $V=e_a-e_b$.
Powers of degree at most six interpolate the seven distinct numerical
labels where $B$ is live. Thus $D_0,D_1$ are in the line $\mathbb RV$.
The other six rows satisfy the true first two scalar primitive
equations in the lower-triangular conjugated reverse matrix
$A=\operatorname{diag}(w)^{-1}N^\top\operatorname{diag}(w)$.
The first physical reverse row must be $a$: a singleton has nonzero
clock, since $0$ is old, and its self alone cannot give both $X$ and
$X^2/2$. At $a$, with actual self $\delta$, one has
$(D_1-s_0D_0)_a=w_a s_0^2/2\ne0$. Hence $W_{12}=\mathbb RV$.

The true advance $N^\top V\in W_{11}$ is not on this line. Otherwise
$Au=\delta u$ with $u=w_a V/w$, where division is coordinatewise.
If an off row intervenes, the first such row at $X=t_0$ has donors
$a$ and self, so its first-head tap is
$t_0^2/[2(t_0-s_0)]\ne0$ by the first two true scalar reads.
That contradicts $Au=\delta u$. If instead $b$ is adjacent to $a$,
then $(D_1-s_0D_0)_a+(D_1-s_0D_0)_b
=(w_a+w_b)s_0^2/2=0$, since their only donors have clock $s_0$.
Then $u=1$ on both copies. The first off row has only these two head
donors and self, and the same true scalar reads require their total
tap to be $t_0^2/[2(t_0-s_0)]\ne0$, contradicting $Au=\delta u$ too.

Set $H=w_a(N^\top V-\delta V)$, so $H_a=0$, and put $h=H/w$.
The numerical pooled projection of $H$ is nonzero. On the seven
labels it is the full cofactor of $BP_5$:
for the hull $Q_7$ of those labels,
$\overline H_y B(y)=\kappa/Q_7'(y)$ with $\kappa\ne0$.
This follows by taking the leading degree-six coefficient in the
seven Lagrange cardinal polynomials and using Vandermonde rank six.
In particular all six off heights and the later height $h_b$ are
live. The two copies cannot be adjacent even without the
hypothesis $N^\top V\in\mathbb RV$: adjacency forces their pooled
weight zero by the same original test, and then $D_0$ says their
total row taps are equal. With $u=1$ on each, $Au=h+\delta u$
would force $h_b=0$.

The actual clock pads $H,XH,X^2H$ are independent modulo $V$,
since their pooled projection has seven live values at distinct
clocks. With $V$ they give $\dim W_9\ge4$, so $Z_9=BP_3$.
Consequently the actual sixth printed correction on every weighted
row is a polynomial $S=K_6+\gamma_6$ of degree at most eight:
$\gamma_6$ is an evaluation of $BP_3$, and
$K_6=D(A_o c^6)-J_c c^6$ is of degree at most seven in $X$ and
agrees with the old correction at its pure copies. This polynomial
vanishes at both endpoints. The genuine printed moments for
$j=0,\ldots,5$ give $\int_0^1 X^j S(X)\,dX=0$ using scalar degree
at most thirteen. If $\deg S\le7$, write $S=X(X-1)R_5$ and test
with $R_5$ to get $-\int_0^1 X(1-X)R_5^2=0$, contradicting the
live old sixth correction. Thus $\gamma_6$ has degree eight and
is independent of the two old degree-at-most-seven directions
in $Z_8$. All three have the factor $B$, so seven distinct
off-$B$ labels preserve the independence. Comparing dimensions
with the actual pads now gives

$$
 W_{11}=\mathbb RV+H P_0,\quad W_{10}=\mathbb RV+H P_1,\quad
 W_9=\mathbb RV+H P_2,\quad W_8=\mathbb RV+H P_3 .
$$

The upper dimension bounds at $11,10,9$ use $BP_5,BP_4,BP_3$;
the bound at $8$ uses the three just-established residuals.
Here $P_d$ denotes polynomials of degree at most $d$.
The actual orders of the tests therefore give the following
identities on **every original physical reverse row**:

$$
\begin{aligned}
 Au &=h+\delta u,\\
 A p(X)&=Jp(X)+hK(p)(X)+u\{\delta p(s_0)-Jp(s_0)\},
       &&p\in P_5,\\
 A(X^jh)&=hR_j(X), &&0\le j\le2.
\end{aligned}
$$

Here $J$ is the primitive from zero, $K(1)=K(t)=0$, and
$\deg K(t^j)\le j-2$ for $2\le j\le5$; $t$ denotes the input
polynomial variable. The coefficient of $u$ in each scalar
identity is obtained at the very first physical head where $h=0$.
The marked law follows by transposing actual unary closure on
$X^jH\in W_{11-j}$; its possible vertical term is zero because
the first row sees only its own zero height. Its multiplier
satisfies $\deg R_j\le j+1$.

## Legitimate auxiliary translation for a nonzero pair pool

Normalize the first off clock $t_0\ne0$ to $1$, dividing the
physical matrix, clocks, $\delta$ and $h$ by $t_0$ and rescaling
the polynomial identities accordingly. Write $s=s_0/t_0$,
so $s\ne0,1$, and use $x$ for normalized clocks. The first off
row occurs before the return. Its first-head tap is
$h_1=1/[2(1-s)]$ and its actual third primitive gives
$K(t^2)=\mu=(1-s)(1-3s)/3$ in these units.

Put $r_w=w_a/w_b$ and $m=1+r_w$. In this section $m\ne0$.
At a row with both head donors available denote their combined
actual tap by $W_s$. At each off row $Au=h$ gives
$A_{ib}=(W_s-h_i)/m$; the same identity with tap zero holds
before the return. At row $b$ write
$v_s=(W_s+r_w\delta)/m$ and $g=h_b/m$. The actual
$Au=h+\delta u$ gives $A_{bb}=v_s-g$.

Make an auxiliary lower-triangular bank, for local
impossibility only. Replace the first physical head by a
zero row at origin and set its height to zero. Retain the
other numerical clocks, and use pre-rescaling height $g$ at
the returned clock and $h_i$ at each off clock.
At each off row keep the original other off taps,
retain $W_s-h_i$ on the return if it is available, and
replace the remaining $h_i$ of the combined head tap by
$(1-s)h_i$ into origin and $s h_i$ into the first off clock.
This first off donor is available even at its own row.
At the returned row use the original preceding off taps
divided by $m$, keep $v_s-g=A_{bb}$ on its self, and
distribute $g$ into origin and the first off clock in the
same proportions.

For scalars the off-row change is $h_i\Xi(p)$ with
$\Xi(p)=(1-s)p(0)+sp(1)-p(s)$. At the return the
virtual tap $v_s$ first changes original action to
$(Ap+r_w\delta p(s))/m=Jp+gK(p)$; its subsequent
change is $g\Xi(p)$. Thus the first two primitive
identities are unchanged, and for the third the new
multiplier is $\mu+\Xi(t^2)=(1-s)/3\ne0$.
The **actual** auxiliary cubic height is therefore
$\widetilde h=(1-s)/3$ times the displayed pre-rescaling
height; its first proper value is $1/6$. All higher
scalar multiplier degrees are retained.

For the original marked inputs at an off row after
return, the auxiliary tap at the returned clock times
$g$ is $(W_s-h_i)g=A_{ib}h_b$. At row $b$ the
kept self with height $g$ gives precisely the original
self marked contribution divided by $m$. At earlier
off rows the second copy is not available in either
matrix. In each case the only remaining change to a
pre-rescaling marked action is the added tap to clock
$1$, giving $s h_1$ times the pre-rescaling output height.
This is a constant multiplier for each $0\le j\le2$.
Multiplying all heights by $(1-s)/3$ preserves these
true degree bounds. Thus the original actions, without any
merging assumption about the actual stages, give an
auxiliary bank satisfying precisely the six scalar and three
marked hypotheses of the
[separated local fifth calculation](../dirk14-eight-old-diffuse-d2-separated-five-cap/README.md),
including zero origin and all proper heights live.
Its seven proper numerical labels are all distinct.

The regular alternative of that calculation forbids
a fifth separated proper clock. Its monomial alternative
forces $\widetilde h\propto x^d$ on all seven auxiliary
proper rows for $1\le d\le3$. Converting back, on
original pooled labels we have
$\overline H_y=\ell\,\overline w_y y^d$ for a fixed
$\ell\ne0$: at the repeat this uses
$g=h_b/m=H_b/(w_a+w_b)$ before uniform normalization,
and at all other labels it uses the original individual
heights. Therefore the **original** test is

$$
 0=H^\top B^2
  =\ell\sum_{\mathrm{late}\ i}w_i X_i^dB(X_i)^2
  =\ell\int_0^1 X^d B(X)^2\,dX .
$$

The first equality is $B^2\in BP_5\subset Z_{11}$.
All old weighted sites are roots of $B$; the scalar
degree is $d+10\le13$, and the integral is strictly
positive on the real interval apart from isolated
zeros. No sign assumption on individual weights is
used. This rules out the nonzero pooled case.

## Replay

The exact symbolic checks below bind the original first
off and repeated-head equations, the auxiliary tap
identities and all paid scalar degrees. The proofs of
cofactor rank and positivity are given above. Canonical
dependencies: the shared-endpoint transfer at
`167e037e` and the separated local calculation at `b54bd6d7`.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
