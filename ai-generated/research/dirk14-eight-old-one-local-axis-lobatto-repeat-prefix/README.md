# Six actual reverse rows with a nonflat Lobatto repeat and one-local D2

This is a **positive partial** construction outside the
[overlap-confined S exclusion](../dirk14-eight-old-one-local-axis-local-s-complete-cap/README.md).
Take only one true local $H=D_2$ at the first old overlap;
its actual transpose $S=N^\top H$ has an independent,
nonflat direction on a repeated proper off clock.
The six physical reverse rows satisfy the genuine local
scalar and marked reads below. A concrete member has an
independent exact signed degree-13 scalar attachment with
all fifteen assigned old/late weights live. The remaining
six reverse rows and full restore are not constructed.

## Moving literal geometry

Use the weighted, reversed lower-triangular action
$\widehat A_{ij}=w_jN_{ji}/w_i$ after reversing both indices.
Write $h=H/w$ and $s=S/w$, so $\widehat A h=s$ is an
actual read, not a chosen independent mark. Normalize the
first nonzero physical clock to $a=1$. The origin row has
zero self and both heights zero. The $a$ row is the actual
trapezoid, with $h_a=1/6$, $s_a=1/12$.
All other rows in this prefix have true $h=0$, so their
first three scalar reads are pure; their tap to $a$
is exactly $6s$.

On the other rows keep the necessary scalar form
$\widehat A X^j= X^{j+1}/(j+1)+s T_j(X)$ for $3\le j\le5$,
where $\deg T_j\le j-3$. The marked outputs are
$\widehat A(X^js)=sR_j(X)$ for $j=0,1$ off the $a$ axis,
with $\deg R_j\le j+1$. These are the true grade bounds
in the restored frame if $\{S,XS,X^2S\}$ have at least
four distinct numerical support labels off the $a$
axis: the actual $W_8$ is $\mathbb R H+S P_2$,
$W_9=\mathbb R H+SP_1$, $W_{10}=\mathbb R H+\mathbb R S$,
$W_{11}=\mathbb R H$. This follows by grade padding
and comparison of polynomials on those four labels.
For the partial construction we check the literal
equations without assuming any high completion.

Choose a nonzero endpoint $y$ and the two distinct
interiors

$$
     u=\frac{1-1/\sqrt5}{2}\,y,\qquad
     v=\frac{1+1/\sqrt5}{2}\,y .
$$

Require $a\notin\{0,u,v,y\}$ (the algebra is also
valid with either interior first). The chronology
is $0,a,u,v,y,y$. At the first interior the actual
pure scalar $P_2$ action and the $a$ tap give
$s_u=u^3/[36(u-1)]$ and $T_3=3(u-2)(u-1)$.
At the second interior the true scalar $P_3$ action
and its $a$ tap give
$s_v=v^3(2u-v)/[36(u-1)(2v-u)]$.
These heights are live by the guarded Lobatto ratios.
In fact $s_v/s_u=-v/u$ exactly. Set
$s_y=-5(s_u+s_v)\ne0$ on the first endpoint row.
The original height interpolant off $a$ is
$L=\mu t(10t^2-12yt+3y^2)$ with $\mu\ne0$ fixed
by $L(u)=s_u$, and $C=t(t-y)(t^2-yt+y^2/5)$
is the four-site off hull. The original oriented
primitives of $C,tC,L,tL$ all vanish at $y$.

Read $T_4$ and $R_0$ on the two actual interior rows.
For a polynomial $p$, write $K(p)=\sum_{j=3}^4
[t^j]p\,T_j-6p(a)$ on $P_4$, and $Jp(X)=\int_0^X p$.
The actual scalar $C$-read gives
$Q=K(C)=-y(t-y)/(50\mu)$: this affine identity is
read at the two interiors using
$JC+LQ=C(t/5-3y/10)$. Likewise the actual first
marked read gives $F=K(L)+6s_a-R_0=(t-y)/2$
since $JL+LF=(15\mu/2)C$ and the two true contacts
calibrate the affine polynomial $F$.
At $y$, the full scalar cardinals on $0,a,u,v,y$
through $P_4$ therefore have $a$ tap $6s_y$,
and the true first mark is paid. Read the genuine
$T_5,R_1$ on $u,v,y$ by quadratic interpolation.

At the returned $y$, choose any different live
height $s'_y$. Use the same five **earlier** scalar
donor labels and the scalar cardinals through $P_4$
with height $s'_y$; the new row has zero self tap.
Its genuine $a$ tap is $6s'_y$, different from the
earlier physical row. The missing degree-five scalar
hull $(t-a)C$ has zero primitive at $y$ because
$JC=J(tC)=0$. Its coefficient in the scalar defect
has already vanished at the first endpoint (where
$s_y\ne0$), so the fifth read still holds.
For the first and second marked inputs the interpolants
on the earlier scalar donors are $L$ and the
degree-four remainder of $tL$, each with the $a$
value corrected by a multiple of $C$.
Their primitives vanish at $y$ by $JL=J(tL)=JC=0$.
Thus the old actual marked proportionalities
hold with $s'_y$ as well. The new self is zero,
so its genuinely unequal own marked input does
not change the read on that row.

The replay performs all these literal tests on every
row at $y=1/2,\ s'_y=1$ over $\mathbb Q(\sqrt5)$.
In particular it checks actual lower triangularity,
true $D_0,D_1,D_2$, $\widehat A h=s$, and the three
higher scalar and two marked reads on the off rows.

## Signed scalar attachment at the fixed member

Set physical $X=\rho Y$ with $\rho=1/1000$; the
normalization multiplies row entries by $\rho$,
$h$ by $\rho^3$, and $s$ by $\rho^4$.
The second old overlap is $b=4\rho$, to be placed
after the constructed prefix. Use $\eta=10^{-30}$.
In the rest of this section $a=\rho$ and $u,v,y$
denote physical nodes. Let $B=(X-1)(X-a)(X-b)$,
$C_2=(X-u)(X-v)=X^2-yX+y^2/5$, and
$W=-XB(X-y)$. The two assigned cardinal numerators
are $\kappa_u=\eta u/s_u$, $\kappa_v=\eta v/s_v$
with normalized heights, and $\kappa_v=-\kappa_u$.

For a monic quintic $Q$, prescribe
$\nu_i=\int_0^1 WQ X^i\,dX$ as follows:
$\nu_0=(\kappa_u-\kappa_v)/(v-u)$,
$\nu_1=y\nu_0/2$,
$\nu_{j+2}=y\nu_{j+1}-(y^2/5)\nu_j$ for $j=0,1$,
and $\nu_4=0$. The rational moment Gram is
invertible. The actual hull $\Omega=-WC_2Q$
then satisfies $\int\Omega=\int X\Omega=0$;
its two proper cardinal numerators are exactly
$-\nu_1+v\nu_0=\kappa_u$ and
$-\nu_1+u\nu_0=\kappa_v$.
The quintic has a sign change in each of five
disjoint rational brackets, checked outwards:
$(.21,.22),(.41,.42),(.62,.63),(.80,.82),(.93,.95)$.
Each contains precisely one simple real root.
These roots and $1,0,a,b,u,v,y$ give twelve
distinct sites. Cardinal integration and the two
degree-12 hull moments prove exactness on $P_{13}$.

Split each old-overlap scalar mass equally between
its old and late occurrence. For the two actual
endpoint rows, split the total mass so that their
signed normalized mean $s$ equals $\eta y/\kappa_y$:
the split parameter is
$(\eta y/\kappa_y-s_y)/(s'_y-s_y)$.
Both pieces are individually live by outward
checks. The remaining filler heights are prescribed
as $\eta X_i/\kappa_i$; their rows are not solved.
If $L_8$ is the monic hull of the eight distinct
nonzero proper off sites (the origin has $s=0$),
the exact grouped $\overline{SB}$ vector is
$\rho^4\eta/L_8'(X_i)$. Thus the seven actual
$BP_6$ moments of $S$ vanish, and the next does
not, by scalar Lagrange interpolation.
This is an exact scalar residual argument, not
just that a numerical enclosure contains zero.
All raw weight divisors, the regular old ratio,
and the terminal filler restore divisor are guarded.

## Replay

Run python3 -B replay.py with SymPy and python-flint,
compare expected.txt, and run sha256sum -c SHA256SUMS.
This is only a literal six-row prefix and exact
scalar attachment, not an ordinary-order or width bound.
