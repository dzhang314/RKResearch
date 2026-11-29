# No six-stage compensated continuation after moving the honest dense-six endpoint

This strictly strengthens the [two fixed-head obstruction](../erk11-seventeen-dense-six-observers/README.md). Scale every row of its short eleven-row head by **any** real $\theta\ne0$, with its dense decoder expressed in the new physical coordinate, so that the honest old endpoint is now at $\theta$. No six-stage compensated extension in the sense of the linked note has order eleven. The statement also holds for a scaled repaired head (the old proof uses no honest endpoint for this head). All high clocks, taps and weights remain unrestricted. Neither an impossibility at arbitrary 17-stage width nor a limitation on uncompensated high rows follows.

In fact the argument for the short head applies to *any* eleven-stage head with the following properties: dense through size six; its decoder at 0 is the honest origin and at $\theta$ is a physical stage whose incoming row is $J_\theta\Pi$; the cumulative flat discrepancy spans through sizes $8,9,10,11$ are exactly $X(X-\theta)\mathcal P_{m-3}$, respectively. They hold for every nonzero rescaling of the rational short head: a size-$n$ derivative acquires the common scalar $\theta^{n-1}$ under $X=\theta Z$.

Let $Q=\beta_0\operatorname{ev}_0+\beta_\theta\operatorname{ev}_\theta+wE$, exact through degree ten by the size-11 flat span. The case $\theta=1$ was already proved. Henceforth $0,\theta,1$ are distinct. Call $0,\theta$ **masked**. Use $H_f(x)=\int_x^1f(y)\,dy$, high derivative defect $\Delta_t=\Phi_t^{hi}-E X^{|t|-1}$, high innovation $Z_t=ED_t+\Delta_t$, and define the row and functional
\[
 e_f=w f(C)B-wH_f(C),\qquad
 F_f(t)=w f(C)\Delta_t-\beta_\theta f(\theta)D_t(\theta).
\]
With $f=1$, the vanishing of $F_1(t)$ is the full rooted output equation; every $D_t(0)$ vanishes.

If $t$ is $s$ with a new root and $k$ extra leaves, $n=|s|$, then
\[
 F_f(t)/n = F_{H_{fX^k}}(s)+e_{fX^k}Z_s .
\]
Indeed $\Delta_t/n=C^k[B Z_s-E JD_s]$ while $D_t(\theta)/n=\theta^k J D_s(\theta)$ by the literal honest row. The degree-ten rule and Fubini give $w(fX^k)(C)EJD_s+\beta_\theta(fX^k)(\theta)J D_s(\theta)=I(H_{fX^k}D_s)$; $J D_s(0)=D_s(0)=0$. Expanding the right gives the displayed identity. Use it only at total degree permitted by order eleven.

For flat $s$, $\Delta_s=D_s(\theta)=0$. Taking $f=1,k=0,1,2$ and the flat spans through sizes $10-k$ shows that $e_{X^k}$ sums to zero at **every unmasked group**, including zero-net-mass groups, by polynomial interpolation. Each grouped column with unmasked clock $z$ and mass $W_z$ thus has future weighted moments $W_z(1-z^{k+1})/(k+1)$ for $k=0,1,2$. Each unmasked *effective* group ($W_z\ne0$) at $z\ne1$ requires at least two distinct future donor clocks after its first occurrence, each contributing nonzero total: the normalized variance is $(1-z)^2/12$. In particular this assertion allows the target group itself to repeat.

Let $N$ count the distinct effective unmasked groups. Necessarily $N\ge4$: if the whole scalar rule had at most five effective sites, the square of their nodal product would have degree $\le10$ and positive integral. The complete real census is short.

**Four effective unmasked groups.** There are exactly six genuine scalar sites: $0,\theta$ and the four groups. The degree-ten quadrature on six nodes containing 0 must be left Radau. Its other five sites are the distinct roots of
\[
 462x^5-1260x^4+1260x^3-560x^2+105x-6.
\]
Indeed their monic product is orthogonal to degree four for the positive weight $x$, by applying the quadrature to $xP_5q$. The companion verifies those moments, leading coefficient and five disjoint sign isolators in $(0,1)$; uniqueness follows by the positive Gram. Thus none of the groups is at 1. Look at the last *first occurrence* of the four groups; its index is at least four, and two distinct future donors are required, so it is exactly the fourth. The final two slots have nonzero weights and distinct clocks. They come from the six scalar sites: a new unmasked site of net zero mass would need both remaining slots at that *same* site. If the fourth clock is $z$ and the two donor clocks are $u,v$, their degree-two exact moments demand
\[
 6uv-3(1+z)(u+v)+2(1+z+z^2)=0
\]
by the zero integral of $(X-u)(X-v)$ on $[z,1]$. The exact rational interval checker rejects **all 75** choices of any nonzero Radau $z$ and any two distinct six-node sites $u,v$, even when one equals $z$.

**At least five effective unmasked groups.** There can be at most four distinct such groups other than 1: the last first occurrence again needs two future donors among six slots. Thus there are exactly five groups including 1, and the first four slots are the four distinct effective groups outside $\{0,\theta,1\}$. Let $z$ be the fourth and $l$ the slot in the last two whose clock $\tau$ is not 1. Both final slots have nonzero weights, the other is at 1, and $\tau$ is either masked or one of the four earlier clocks. The two-node equation with one donor 1 implies $\tau=(1+2z)/3\ne z$. Moreover the moment at $z$ needs the literal tap $B_{l,4}\ne0$.

Let $\delta$ be the coordinate row $e_l$ when $\tau$ is masked, or $e_l-e_j$ when it repeats the earlier row $j<4$. For every $f\in\mathcal P_2$, its row $e_f$ is a scalar times $\delta$: the five grouped equalities above eliminate all other coordinates. At least one of $e_1,e_X$ is nonzero. Otherwise their literal column $l$ would require zeroth and first moments on $[\tau,1]$ from only the final possible clock 1, although $w_l(1-\tau)\ne0$ and $(1+\tau)/2\ne1$. This also covers $l=6$, when no donor exists.

Take a flat $s$ of size at most eight and $t=[s]$. The recurrence gives $F_{H_{X^k}}(t)=0$ for $k=0,1$: $H_{X^k}$ has degree at most two, $\delta Z_s=\delta ED_s=0$ by the mask/duplicate, and $F_g(s)=0$ for flat $s$. Now apply actual rooted outputs to the root with child $t$ and $k$ leaves, $k=0,1$. These have size at most eleven, hence $e_{X^k}Z_t=0$. The nonzero row just obtained forces $\delta Z_t=0$. For the duplicate this equals $|s|\delta B ED_s$ by equal clocks; for each masked clock it is the same expression by the honest Old coordinate at $\theta$ or origin at $0$. Thus $\delta B ED_s=0$ for every flat $s$ through eight. But their span $X(X-\theta)\mathcal P_5$ interpolates all five unmasked groups independently. Test the group $z$, which occurs only in slot four, to get $B_{l,4}=0$ by strictness at the earlier duplicate $j<4$, if any. This contradicts its required nonzero value.

The proof works in every ordered field with these hypotheses: pass to a real closure for the Radau isolating intervals, and note that the rational interval separation and positive rational Grams persist. The proof combines elementary exact algebra with the [verified input ranks](../erk11-seventeen-dense-six-observers/replay.py); it is not a Lean tableau theorem. Run `python3 -B radau.py` and `sha256sum -c manifest.sha256`.
