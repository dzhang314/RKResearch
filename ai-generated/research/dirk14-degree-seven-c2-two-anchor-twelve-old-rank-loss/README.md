# Exact three-density twelve-old bank for the degree-seven DIRK14 search

This is a **partial old bank** for a real 12-old/8-new fold,
not a weighted DIRK tableau and not an order-fourteen result.
All twelve lower-triangular old rows and both actual low
marks are literal. The physical clocks are

$$
0,\ -1,\ 2,\ \tfrac47,\ \tfrac{6-\sqrt{14}}{11},\
\tfrac{6+\sqrt{14}}{11},\ 1,\ 1,\ \tfrac{15}{16},\
\tfrac{9-\sqrt{11}}{14},\ \tfrac13,\ \tfrac78 .
$$

There are five distinct actual quiet sites (rows $1,8,10,11,12$)
through rooted size seven. At clock $1$ rows 7 and 8 are distinct
physical donors, with actual normalized marks $1/35$ and zero.
The genuine dirty row 9 is at $d=15/16$ and has mark
$m=825/401408$. The replay computes all original 85 rooted
profiles through size seven. With $F_j$ the span of the
stage discrepancies, $P_j$ coefficient polynomials up to
degree $j$, $h=Ac^2-c^3/3$, and $q$ a fixed nonzero rescaling
of $Ah$ after removing the two nonzero anchor components,

$$
F_3=0,\quad F_4=\mathbb Rh,\quad F_5=hP_1+\mathbb Rq,\quad
F_6=hP_1+qP_1,\quad F_7=hP_1+qP_2 .
$$

The actual feature rank of $P_7+F_6$ is 12. The square
decoder reproduces scalar polynomials through degree seven,
has kernel $F_6$, and acts as literal evaluation at the five
actual quiet sites. On those sites the actual action on any
old vector is the decoder primitive plus the actual degree-six
and degree-seven scalar correction coefficients, because
$AF_6\subseteq F_7$ vanishes there.

## Exact high-action rank loss

Put $\rho_6=Ac^6-c^7/7$, $\alpha=A(c^2q)$, and
$V=F_7+cF_7=hP_1+qP_3$. The following is checked on all
twelve original physical rows, not just the quiet ones:

$$
\alpha+\tfrac{56}{65}\rho_6\in V,\qquad
\dim V=6,\qquad \dim(V+\mathbb R\rho_6)=7.
$$

In the displayed order $(h,ch,q,cq,c^2q,c^3q)$ the coefficient
of $c^3q$ in this identity is exactly $27/13$. In particular,
the old precursor span $V+\mathbb R\rho_6+AF_7$ has dimension
seven, rather than eight for a generic choice of the two high
actions. Modulo $F_6$ it has three directions. This is the
old-only dimension relevant to the necessary weighted
grade-eight intersection. It does **not** imply actual
existence of a five-dimensional new reverse flag.

## Moving the first post-ninth pure row

The first nine rows are constructed directly from the exact
mixed co-site flag. Let
$P=t(t^3-12t^2/7+6t/7-4/35)$, and let
$C=t(t-1)(7t-4)(11t^2-12t+2)/77$ be the monic hull
of the five initial off-anchor numerical sites.
Their actual scalar primitive law has $JP-PD=(11/5)C$
for $D=-2(t-1)$ and $Jp(x)=\int_0^x p(t)\,dt$.
The first four proper marked rows have $q=P(c)$; the
two-anchor taps and the degree-three/four/five nested
hull multipliers are reconstructed in the source, with
the actual low and marked actions subsequently checked.
After the split at $1$, the original centered $(c-1)q$
read admits the rational mark $m$ at the new clock $d$.
Its actual row is restored by the separate uncentered
$q$ tap at the previous quiet coordinate. No earlier
row changes.

On the five live marked clocks, the cofactor functional

$$
\chi(v)=\sum_i \frac{v_i}{q_i \Pi_5'(c_i)},\qquad
\Pi_5=\prod_{\text{five live marked clocks }c_i}(t-c_i),
$$

kills $qP_3$ and hence $V$. On the literal first nine rows,
$\chi(\rho_6)=-65/33$ and $\chi(\alpha)=56/33$.
Thus the necessary ratio for rank loss on the remaining
pure coordinates is $\alpha/\rho_6=-56/65$, interpreted
as an undivided identity when $\rho_6=0$.

For the first post-ninth pure row at a prospective $x$,
let $a_d,a_x$ be its actual taps at the old ninth and
new self, and put $\delta=m-P(d)$. The scalar hull and the
actual centered marked action give

$$
C(d)a_d+C(x)a_x=JC(x),\qquad
(d-1)\delta a_d-(x-1)P(x)a_x=JP(x)-J(tP)(x).
$$

Other coefficients are restored by the cardinal low moments
and the separate uncentered tap at clock $1$. The original
sixth scalar defect is
$\rho_6=d C(d)a_d+x C(x)a_x-J(tC)(x)$, because $tC$ is
monic of degree six. The other high action is
$\alpha=J(t(t-1)P)(x)+\rho_6+
d(d-1)\delta a_d-x(x-1)P(x)a_x$, using $A(cq)=0$.
The exact rational gate is

$$
65\alpha+56\rho_6=
\frac{2x^3(x-1)^3(14x^2-18x+5)^2}
     {7(42x^3-73x^2+37x-5)} .
$$

The two nonendpoint real roots are distinct and avoid the
denominator: the source checks the exact gcd. Use the
smaller $(9-\sqrt{11})/14$. The script checks real
separation from the preceding clocks and the full actual
hard eight-by-eight solve, including $\rho_6\ne0$.
The other root is not needed in the fixture.

For rows 11 and 12 a genuine causal tap into row 10
provides one more control each. Solve the ordinary six
scalar and two marked equations together with the ninth
linear read

$$
A(c^2q+56c^6/65)_i=(56/65)c_i^7/7 .
$$

This enforces $\alpha+56\rho_6/65=0$ on those rows.
The replay checks that the tap at row 10 is individually
nonzero in both, that both original solves are live, that
the five quiet sites remain literal, and that the complete
old feature matrix and the original grade spaces retain
their ranks. There is no forward-in-time entry, zero
coordinate alias, or new-block assumption.

## Replay

Standalone exact Python and SymPy; no prior packet imports:
```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
