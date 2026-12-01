# Literal twelve-old DIRK14 search bank with a co-site quiet, then a dirty return

This is a partial real lower-triangular bank, **not** a 20-stage
order-fourteen method. There are twelve physical old rows, no
assigned output weights and no new reverse block. The clocks are,
in physical order,

$$
0,\ -1,\ 2,\ \tfrac47,\ \tfrac{6-\sqrt{14}}{11},\
\tfrac{6+\sqrt{14}}{11},\ 1,\ 1,\ \tfrac{15}{16},\
\tfrac18,\ \tfrac13,\ \tfrac78 .
$$

Rows 7 and 8 are distinct physical rows at clock $1$, with actual
normalized $f$ marks $1/35$ and $0$. Row 9 has the new nonzero
mark $825/401408$. The five literal rows pure through rooted size
seven are $1,8,10,11,12$, at distinct numerical clocks. In
particular the eighth is not a virtual average of neighbouring
dirty stages. The next physical row is intentionally dirty, so
this bank is outside the six-pure-copy pure-suffix restriction.

Let $F_j$ be the span of original ordinary rooted stage
discrepancies through size $j$, and write $P_j$ for coefficient
polynomials of degree at most $j$ evaluated at physical clocks.
The certificate checks all 85 rooted profiles through size
seven on the original twelve rows, and obtains

$$
F_3=0,\quad F_4=\mathbb Rh,\quad F_5=hP_1+\mathbb R q,\quad
F_6=hP_1+qP_1,\quad F_7=hP_1+qP_2 .
$$

Here $h=Ac^2-c^3/3$ is live just at the two cubic anchors;
$q$ is one fixed nonzero rescaling of $Ah$ with its two
anchor components removed. Both forms, including their nonzero
heights and all true scalar and unary reads, are checked from the
literal triangular rows. The entire $P_7+F_6$ feature matrix
has exact rank 12, giving a square degree-seven old decoder.

## Exact construction

The marked proper rows use the scalar basis on the clocks
$S=(0,r,z,v,1)$, with $r=4/7,\ z,v=(6\mp\sqrt{14})/11$.
Use $Jp(x)=\int_0^x p(t)\,dt$, and set

$$
P=t(t^3-\tfrac{12}7t^2+\tfrac67 t-\tfrac4{35}),\qquad
D=-2(t-1),\quad U=-\frac{(t-1)(31t-4)}{12}.
$$

Writing $C_j$ for the monic hull of the first $j$ clocks of
$S$, we have $JP-PD=(11/5)C_5$. The corresponding actual
scalar multiplier at $C_5$ is
$M=5(t-1)(55t-52)/132$; the polynomial checks give
$J(tP)-PU\equiv JC_5+PM\equiv0\bmod C_5$.
The four original marked rows have heights $q_y=P(y)$.
The lower hull multipliers at $C_3,C_4$ are the affine
interpolants of $-JC_j(x)/P(x)$ on their available proper
nodes. The monic nested basis for the off-anchor scalar action
is $1,t,C_2,C_3,C_4,C_5$. Its first three multiplier values
are minus the actual anchor functional, calibrated so the
first C(2) tap and the affine cubic slope hold. The two true
cubic anchor values are realized by literal rows, using
cardinals through degree two. The script constructs all
coefficient rows from these formulas and checks the whole
scalar/action ledger.

The quiet row at $1$ has self coefficient zero and is the
ordinary degree-six quadrature on the five original scalar
labels of $S$. Its two marked moments vanish because
$\int P=\int tP=0$. The previous dirty row at the same
clock remains a separate donor.

At the ninth clock $y=15/16$, the original centered $(c-1)q$
action and the scalar hull make its mark $m$ solve

$$
C_5(y)\big(J(tP)(y)-JP(y)-m(U(y)-D(y))\big)
 +(y-1)(m-P(y))\big(JC_5(y)+m M(y)\big)=0 .
$$

Choose the rational root $825/401408$, distinct from $P(y)$.
The uncentered $q$ action then determines the separate tap into
the old quiet coordinate at $1$ (the remaining endpoint tap
is into the old dirty coordinate). Inverting this split uses
only $P(1)=1/35\ne0$. No old row is changed.

The final three pure rows each use the seven available
off-anchor physical donors of the first nine rows plus
their own self. Solve the literal eight-by-eight hard
system for the six true scalar moments and the two true
marked zero actions. Their chronological taps into both
anchors, and into any intervening pure rows, are zero
by construction. Each solve is exact over $\mathbb Q(\sqrt{14})$.

The rank of $P_7+F_6$ is verified on the actual rows. Therefore every
old vector can be written uniquely as the scalar evaluation of
a degree-seven polynomial plus a vector of $F_6$. On the five
pure rows this decoder is literal evaluation. Also $AF_6\subset
F_7$ vanishes there, so the actual arbitrary-input old row
actions are its primitive plus only the two scalar corrections
at degrees six and seven. This is a valid old side of the
degree-seven fold, not a certification of any eight new rows.

## Replay

No other repository packet is required. Exact arithmetic, Python
3 and SymPy:

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
