# Five literal diffuse-D2 reverse rows with a live origin return

This is a positive **partial** construction in the
[restored eight-old/twelve-live-late frame](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md),
but with diffuse $H=D_2$ rather than overlap-local $D_2$.
An independently live return to the same origin supplies a
real new signed marked direction. The moving prefix has five
literal reverse rows. Its $r=3/2$ member has a signed degree-13
scalar rule on twelve distinct sites with all fifteen assigned
old/late weights live. Neither the remaining seven reverse rows,
the full restore, nor a new ordinary order is claimed.

## Literal causal prefix

Use $X=1-c$, $B=(X-1)(X-a)(X-b)$ and write
$\widehat A_{ij}=w_jN_{ji}/w_i$, with **both** indices
already reversed. The true scalar defects and marked
actions in the target diffuse frame have the form

$$
 \widehat A X^j = X^{j+1}/(j+1)+h T_j(X) \quad(0\le j\le5),
 \qquad
 \widehat A(X^j h)=h R_j(X)\quad(0\le j\le2),
$$

where $h=H/w$, $T_0=T_1=0,\ T_2=1$,
$\deg T_j\le j-2$ for $j\ge3$, and $\deg R_j\le j+1$.
Indeed, $H\in W_{11}$ and $H\perp BP_7$, so its nonzero
pooled off projection needs at least nine different sites.
The four pads $H P_3$ are independent and exhaust the
restored rank-four annihilator $W_8$. Padding any
higher-degree element of $W_9,W_{10},W_{11}$ into
$W_8=HP_3$ would force a polynomial of degree four
to equal one of degree at most three at these nine sites.
This gives $W_9=HP_2,W_{10}=HP_1,W_{11}=HP_0$.
The low equations use $D_j\in W_{13-j}$ and
$N^\top(X^jH)\in W_{10-j}$. Higher actions are unclaimed.

Use $Y=X/\rho$ and normalized heights $h/\rho^3$.
Multiply the normalized reverse row entries by $\rho$
to get the entries for physical $X$. The normalized
clocks and corresponding heights are

$$
 0,\ 1,\ r,\ 0,\ z=-\frac{r(r+1)}{r^2-4r+1};
 \qquad
 0,\ \tfrac16,\ q=-\frac{r^2(r-2)}{6(2r-1)},\ 1,\
 h_z=-\frac{r^2(r-2)(r+1)(5r^2-14r+5)}{6(r^2-4r+1)^3}.
$$

The guard is
$r(r-1)(r+1)(r-2)(2r-1)(r^2-4r+1)(5r^2-14r+5)\ne0$.
The first proper row is the true trapezoid; the second
is $(r-d-k,k,d)$ with $k=(q-r^3/6)/(1-r)$,
$d=r/2-k/r$. At the return the taps on $1,r$ are
$u_1=1/(1-r),u_r=1/[r(r-1)]$, and the self tap is
$R_0(0)-u_1/6-u_rq$; use the initial zero tap to pay
the row sum. Here $T_3(Y)=1+r+(1/2-r)Y$, and
$T_4,R_1$ are genuinely read at $1,r,0$, $R_0$ at $1,r$.

At $z$ use scalar cardinals on $0,1,r,z$, acting on
$P_3$. The missing scalar degree-four equation is
the hull $(t-z)t(t-1)(t-r)$; its true residual vanishes.
Transfer the origin tap from the first origin to the
return by the amount needed to pay the first mark.
This does not affect the scalar actions or $Yh$.
At $r=3/2$ the transferred tap is the nonzero
$225/58564$. The true cubics $T_5,R_2$ come from
$1,r,0,z$. The replay checks all nine indicated reads
on each of the five causal rows over $\mathbb Q(r)$.

## Independent real signed scalar attachment

Take $r=3/2$, $\rho=1/1000$, $a=4\rho$, $b=5\rho$,
$\eta=10^{-30}$. Let $C$ be the monic hull of the three
assigned proper nodes $y=\rho(1,3/2,15/11)$.
Write $W=-XB$. Choose monic quintic $Q$ with five
rational moments:

$$
 \int WQ\,p=-\sum_i\frac{\eta}{h_i}\frac{p(y_i)}{C'(y_i)}
       \quad(p\in P_2),\qquad
 \int WQ\,C=\int WQ\,XC=0 .
$$

Here $h_i$ are normalized heights and all integrals
are on $[0,1]$. The rational moment Gram matrix on $P_4$
is invertible. With $\Omega=XBCQ$ the three chosen
cardinal numerators $\int\Omega/(X-y_i)$ are
exactly $\eta/h_i$, and $\int\Omega=\int X\Omega=0$.
The quintic has a sign change in each of five disjoint
rational brackets $(.17,.18),(.37,.38),(.59,.60),
(.78,.80),(.93,.94)$, so each contains one simple real
root. Together with $1,0,a,b,y_1,y_2,y_3$ the roots
give twelve distinct sites. Cardinal integration and
division by the monic degree-12 hull prove exactness
on $P_{13}$.

Split each overlap mass equally between its old and
late copy. Write $\kappa_0$ for the origin cardinal
numerator, $m_0$ for its mass. Put
$m_0(1-\eta/\kappa_0)$ on the first origin (normalized
height zero) and $m_0\eta/\kappa_0$ on the return
(normalized height one). Assign the unprocessed filler
heights $\eta/\kappa_i$; this does not construct their
later rows. If $L$ is the monic nine-site off hull,
then $m_i=\kappa_i/(B(X_i)L'(X_i))$ and the exact
grouped product is $\overline{HB}_i=\rho^3\eta/L'(X_i)$.
The first eight moments vanish and the ninth is
nonzero by the degree-eight coefficient in scalar
Lagrange interpolation. This is not inferred merely
from enclosure cancellation. Outward arithmetic checks
all site separations and weight liveness, the split,
the largest filler root's restore divisor $-(B^2)'$,
and the regular old decoder ratio $995/996$.

## Replay

Run python3 -B replay.py in this directory with SymPy
and python-flint. Compare output against expected.txt
and run sha256sum -c SHA256SUMS. The arithmetic
replay is self-contained; the restored-frame theorem
is cited for the target interpretation.
