# A genuine eighth reverse row on the moving quartic old fold

This is a real **partial construction** for the 8+12 fold, not an
order-14 Runge–Kutta tableau. It combines a degree-thirteen scalar
rule, eight literal reverse rows (72 low scalar/marked reads), and
two separately prescribed forward restore rows on their own
unfilled reverse positions. No global high adjoint tests or
remaining reverse rows are claimed. The old degree-four decoder
and its single nonpromoting restore are from the
[actual quartic inlet](../dirk14-eight-old-quartic-nonpromoting-single/README.md).
This leaf keeps the old orientation of the
[seven-row quartic attachment](../dirk14-eight-old-quartic-null-scalar-seven/README.md)
but moves a different physical reverse head.

## Actual branches and scalar rule

Use the strict negative old scale from the seven-row attachment.
Its old reflected copies are at $1,X_b$ and the first forward
restore, hence the last reverse position, is at $X_*$, with
$1<X_*<X_b$. Outside-interval quadrature nodes are allowed:
the required scalar integral remains on $[0,1]$. Put
$W=X(X-1)(X-X_b)(X-X_*)$.

Use the literal moving reverse head of the
[earlier degree-five old construction](../dirk14-null-restore-constant-eight/README.md)
**only for its first seven rows**, at $r=3/2$ with its actual
sixth clock $z$ free. The replay verifies the predecessor bytes
and imports only the moving-head definitions, not its old
scale, late scalar rule or selected $z$. The true head chronology
is $0,1,r,1,u,z,v$. Both original radicals choose fixed branches:
the plus radical using the unnormalized quadratic coefficient at
$z$, and the smaller monic root of the exact unsquared gate at
$v$. All denominators, live heights, discriminants and read
pivots on the final box are guarded. The 63 literal comparisons
are exact by the
[original moving fifth identities](../dirk13-14-moving-fifth-square/README.md);
the inherited evaluator also encloses each separately.

At any guarded $z$, the five prescribed proper labels $Y_i$
and pooled heights $h_i$ of that head give the exact moments
$m_j=\sum_i Y_i^{j+1}/(h_i E_Y'(Y_i))$,
where $E_Y$ is their normalized hull. At the repeated label
$1$ there are two equal physical weight shares, so its pooled
height is the actual second height divided by two. Keep the
constant proper cofactor $U=\eta^3\alpha$. Solve
\[
  \int_0^1 W L X^j\,dX=\alpha\eta^j m_j,\qquad 0\le j\le5,
  \qquad L=X^4+\sum_{k=0}^3 c_kX^k .
\]
The four lowest equations use the fixed, strictly invertible
Gram matrix for $W$; $W<0$ on $(0,1)$. Eliminating the four
coefficients leaves the exact two equations $\alpha A_0(\eta)=C_0$,
$\alpha A_1(\eta)=C_1$ with $C_0=-\int_0^1 WL_0^2>0$, where
$L_0$ is the monic zero-perturbation solution. Thus solve the
degree-at-most-five polynomial $C_1A_0-C_0A_1$ and take
$\alpha=C_0/A_0$. The denominator is strictly nonzero.

For $E=\prod_i(X-\eta Y_i)$ the hull $\Omega=WEL$ has degree
thirteen. The five cardinal identities on the prescribed labels
give the exact cofactor matches
$\int \Omega/(X-X_i)=X_iU/h_i$, $X_i=\eta Y_i$. The sixth
moment gives $\int\Omega=0$: in the moment sum for $E$ all
five evaluations vanish. Therefore the cardinal weights on
the thirteen distinct sites integrate all polynomials through
degree thirteen. Every individual weight is nonzero and the
repeat is split into two nonzero equal shares, for fourteen
live physical shares. At any of the ten proper late labels
$t$, with full proper late hull $K_{10}$ and old copy hull
$B_2=(X-1)(X-X_b)$, the weighted-height coefficient is
$U/(B_2(t)K_{10}'(t))$. This proves the nine zero tests against
$B_2P_8$ by the leading-cardinal-coefficient formula. The
first reverse origin is a true zero height, not an extra
marked share.

## Nested IVT and literal eighth

Use the third filler root of $L$ in increasing order. On the
seven existing physical reverse rows let $p_0,p_1$ be the
degree-five scalar representatives of $h+\kappa g,Yh+\kappa g$.
For the prospective clock $y=t/\eta$ set the actual height
$h=tU/\bigl(\int\Omega/(X-t)\bigr)$. Subtract the representatives
from the two original marked equations to obtain the actual
self surpluses $E_0=h-p_0(y)$, $E_1=yh-p_1(y)$; their RHS are
$V_0=hV_0^{\rm pol}(y)-Jp_0(y)$ and
$V_1=hV_1^{\rm pol}(y)-Jp_1(y)$, in the notation of the prior
head evaluator. One common self coefficient $d$ must satisfy
$dE_i=V_i$. At the exact $\Delta=V_0E_1-V_1E_0=0$ selected
here, $E_0$ and $V_0$ are both live, so take $d=V_0/E_0$.
The six scalar and $g$ inputs on the first seven positions
are a live square; solve exactly for its seven taps after
subtracting the self input. The two adjusted equations then
give the two original marked readings, so all 72 reads hold.

At fixed rational $z$, exact sign bisection selects the simple
scale root and third filler. The true $\Delta$ has opposite
signs at $z=2.691,2.693$; the replay narrows this outer
bracket 100 times while preserving strict signs. On the final
outer interval there are uniform opposite signs and nonzero
derivatives for the scale branch and all four filler roots
inside fixed disjoint tubes. Both outer endpoint evaluations
are inside those same tubes. Thus compactness and uniqueness
give continuous scale and filler functions there; all actual
divisions stay live, so the ordinary IVT gives a true zero
of $\Delta$. The branch is near
\[
 z=2.691628463159157,\qquad \eta=0.5490088446082,\qquad
 L^{-1}(0)\simeq\{0.07522,0.24526,0.48495,0.76526\}.
\]
The interval inequalities, not these displayed decimals,
establish existence. The replay guards individual weights,
scalar separation, and a nonzero eighth self. The scalar
order-fifteen comparison $15\sum b_iX_i^{14}-1=-15\int X\Omega$
is strictly positive. This is solely a scalar comparison;
it is not an order claim for the incomplete method.

The first forward new row at $X_*$ is still a physical
double-null restore at old unit clock $a$. Choose the fourth,
unused filler for the second forward row. Its reflected
physical clock gives an old unit clock outside all old/new
predecessor labels, with $\sigma\ne0$ and $F/\sigma\ne0$.
The replay rebuilds the two original split rows, using a
free first self and a nonzero second-to-first tap, and checks
their row sums and $N\sigma=F$ at these two positions.
Neither row shares matrix entries with the eight paid reverse
rows. Their remaining reverse low laws and the entire high
continuation still require proof.

## Replay

Requires SymPy and python-flint. The public inherited sources
are pinned by their manifests in the executable; no network
or numerical fitting is needed.

```sh
sha256sum -c SHA256SUMS
PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
```
