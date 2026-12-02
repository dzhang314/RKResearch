# A literal unequal fourth-clock return and exact scalar attachment in the diffuse DIRK14 chart

This is a **positive six-row actual reverse prefix** and an independent
exact scalar attachment to the regular eight-old, twelve-new topology.
All late labels are off the three measured old sites. There is one
physical proper pair, at the fourth distinct proper reverse clock,
with unequal true quadratic heights and two individually live
weights. A completed 20-stage tableau or ordinary order fourteen
is **not** claimed.

Use the
[true diffuse read conventions](../dirk14-eight-old-diffuse-d2-separated-five-cap/README.md)
and the
[regular eight-old bank](../dirk13-two-free-copy-eight-bank/README.md).
In normalized reverse clock $Y$, its scalar/mark targets are
\[
 \widehat A Y^j=Y^{j+1}/(j+1)+h T_j(Y)\quad(0\le j\le5),
 \qquad
 \widehat A(Y^j h)=h R_j(Y)\quad(0\le j\le2),
\]
with $T_0=T_1=0,T_2=1,\deg T_j\le j-2$ for $j\ge3$,
and $\deg R_j\le j+1$. An actual reverse row means its
original coefficients on all currently available physical
columns, not a fit only on pooled marked values.

## Six physical rows, including the actual unequal repeat

In the separated-four chart from the cited fifth-proof leaf,
write
\[
 H_3(Y)=(aY+bY^2+cY^3)/6,\quad
 a+b+c=1,\quad C=Y(Y-1)(Y-r)(Y-z).
\]
The first two proper rows calibrate the affine $F$ with
$JH_3+F H_3=k C$; the fourth proper clock is
$w=ab/(b^2-6ac)$ and its height is $L(w)$ for
$L=H_3+\theta C,\ \theta=-k/F(w)$.
Here $J$ has zero constant and differentiates to its input.

Choose $r=3/2,w=2$, $a=-4,b=10,c=-5$,
so $bw=-5a$ and $cw^2=5a$. This gives the real
strictly distinct first clocks $0,1,3/2,1/2,2$.
The individual true heights, including the return at $2$,
are
\[
       (0,1/6,-1/16,-1/48,2/21,4/21).
\]
The replay reconstructs the actual scalar cardinal rows
causally on 2, 3, 4 and 5 available distinct clocks.
The first two proper rows determine $T_3,R_0$; the
third determines $T_4,R_1$ and the fourth $T_5,R_2$.
The earlier high reads are tested all over again on the
same original physical rows. No marked coefficient is
artificially stipulated at a row whose lower reads fail.

Put $P_5=(Y-w)C$ and let $L_1=YH_3+\theta w C$,
the true degree-four interpolant for $Yh$ before the
return. The special shape gives
$J^2H_3(w)=J^3H_3(w)=0$, hence
$J P_5(w)=J^2L(w)=J^2L_1(w)=0$.
For example, integrating $kC=JH_3+F H_3$ twice
shows $J^2C(w)=0$; also
$J P_5(w)=-J^2C(w)$.
Thus the exact five-site $P_4$ cardinal integral row
at $w$ is of precision five and kills both centered
marks $(Y-w)h$ and $Y(Y-w)h$. Split its scalar tap at
$w$ between the two actual physical columns using the
difference $4/21-2/21$ to make its uncentered $h$ read
zero too. It now kills all three original marks on
the actual six inputs. Call this row $Q_w$. The true
return is twice the original fourth proper row
(padded by a zero self tap) minus $Q_w$.
It has twice the original true height and pays all
nine displayed reads, as directly verified over
the rationals. This is not a duplicate or a deletion.

## Exact signed scalar attachment, independent of the late arrows

Set $X=Y/5$. The four prescribed proper $X_i$ are
$1/5,3/10,1/10,2/5$, with the repeated numerical
height interpreted only here as its true equal-share
mean $1/7$. Use ordinary $h_i$ at the other three.
Let $L_4$ be their monic hull. Use rational density
$T$ of degree eight with
\[
 \int_0^1X(1-X)T(X)p(X)\,dX=
 \sum_{i=1}^4 \frac{X_i}{h_i L_4'(X_i)}p(X_i)
 \quad(p\in P_3).
\]
The positive shifted Jacobi norms fix its first four
Jacobi coefficients. Set all other coefficients zero
except the degree-eight Jacobi coefficient $10^9$.
This gives exactly eight distinct simple real roots
in $(0,1)$, certified by exact rational isolation.
They are distinct from the prescribed sites and endpoints.
The first six are the unused proper reverse labels;
the last two are the reflected proper old copy labels.
The actual old regular-bank denominator guards are all
strictly verified at this allocation.

Let $\Omega=X(X-1)L_4T/\gamma$ with $\gamma=[X^8]T$.
Its fourteen scalar weights are the integrated cardinal
weights, so they integrate $P_{13}$ independently
of any unresolved late row. Each is strictly live.
Use two equal nonzero shares at the repeated proper
label, as used for its mean above. The exact test
$L_4/(X-X_i)$ gives
$h_i=-X_i/(\gamma M_i)$ on the four prescribed
sites, where $M_i=\int_0^1\Omega(X)/(X-X_i)\,dX$.
At the six unused labels use the same formula merely
to define their as-yet-unpaid target height.
With $B$ the actual reflected old copy hull and $K$
the hull of the ten proper new numerical labels,
the true weighted height pool is
$-1/(\gamma B(X_i) K'(X_i))$ at each proper label.
The origin height is zero. Thus the attached weighted
mark kills $BP_8$, including the necessary $BP_7$
budget. No positivity of the discrete weights is
assumed. This identity is independent of the choice
of future taps.

## Replay and scope

With SymPy and python-flint:

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```

This checks 54 actual causal prefix reads, the exact
degree-eight density equations, real isolation, signed
weights, and all old-bank divisors. It does not assert
a seventh physical reverse row, the later high tests,
or the complete old/new tableau of order fourteen.
