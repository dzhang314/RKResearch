# Four separated marks cannot precede the first quiet row in the two-anchor C(2) bank

**Scope.** Consider a real lower-triangular C(2) bank with initial
physical clocks $(0,a,b,r,z,v,u,1)$ all distinct, in that chronological
order. In this prefix the true cubic discrepancy $h=Ac^2-c^3/3$
is supported on the two live anchors $a,b$. Put $f=Ah-hS(c)$
with $S$ the affine fit of $(Ah)/h$ on these anchors. Suppose
$f$ is nonzero at all four physical leaders $r,z,v,u$, and the
row at $1$ is pure through rooted size seven. Let $F_j$ span
genuine ordinary rooted stage discrepancies through size $j$.
If $\dim F_6=4$ and $\dim F_7=5$, this prefix is impossible.

The result is independent of any extension, weighted order
conditions, signs of quadrature masses or ordering by numerical
clock value. A nonzero quiet clock can be normalized to $1$.
Repeated clocks, reordering the anchors and leaders, and different
grade ranks are not excluded here. This is not a whole-method bound.

## Original action budget

Write $Jp(y)=\int_0^y p(t)\,dt$ and let $P_d$ denote coefficient
polynomials of degree at most $d$. Appending a leaf or unary root
gives $cF_j,AF_j\subseteq F_{j+1}$; the unary operation subtracts
the scalar action by a unary corolla of the same size. Since the
two live anchor labels and the four live off-anchor labels are
disjoint, the ranks force $F_6=hP_1+fP_1$ and $F_7=hP_1+fP_2$.
Set $q$ to be a nonzero constant rescaling of $f$. On each off-anchor
row, $Ah,A(ch)$ remove the two anchor taps as $q_y\mathcal L_y(p)$
on a polynomial probe $p$, with $\mathcal L_y$ affine in $y$.
The only inversion uses $h_a h_b(b-a)\ne0$.

Consequently the off-anchor part of its scalar action through degree
five is $Jp(y)+q_y \mathcal K(p)(y)$. Here $\mathcal K(p)$ is
affine for fixed $p$ of degree at most four, and quadratic for
degree at most five: the actual $Ac^d-c^{d+1}/(d+1)$ discrepancies
are in $F_{d+2}$, and the removed anchor functional is affine.
The true outputs $Aq,A(cq)$ on those rows are $q_yR_0(y),q_yR_1(y)$
with multiplier degrees at most $1,2$, by $Af\in F_6$,
$A(cf)\in F_7$. At the pure row $1$, all four marked reads are
zero. Its two anchor taps vanish and its remaining scalar taps
are degree-five exact on $(0,r,z,v,u,1)$.

## A quiet row forces a Radau mark and zero diagonal

Let $P$ be the degree-at-most-four polynomial through the actual
$q$ on $(0,r,z,v,u)$ only, and let $C_5=t(t-r)(t-z)(t-v)(t-u)$.
Thus $P(0)=0$ and $P$ is nonzero at the four leaders. Put
$E=JP$ and $T=J(tP)$. At all four leaders the off-anchor
data of $q,cq$ are $P,tP$, including the current self coordinate.
The true marked and scalar actions give $E=PD$, $T=PU$ at
these four clocks, where $D=R_0-\mathcal K(P)$ is affine and
$U=R_1-\mathcal K(tP)$ is quadratic. They also agree at $0$, so

$$
E-PD=kC_5,\qquad T-PU=C_5 V,\qquad \deg V\le1.
$$

If $k=0$, write $D=d_0+d_1t$. Differentiating $E=PD$
gives $(1-d_1)P=DP'$. Since $P(0)=0$, comparison at its
lowest nonzero term forces $d_0=0$; then coefficient comparison
forces $P$ to be a nonzero monomial. At the quiet row let $w_1$
be the true self coefficient. The actual mark there is zero,
not $P(1)$, so exactness through degree five gives
$E(1)=w_1P(1)$ and $T(1)=w_1P(1)$. A nonzero monomial
cannot satisfy $T(1)-E(1)=0$. Thus $k\ne0$, and degrees in
the first identity give $\deg P=4$. Scale $q$ to make $P$ monic.

The quiet endpoint cardinal gives $w_1=JC_5(1)/C_5(1)$,
with $C_5(1)\ne0$. Integrating the first identity by parts gives

$$
kJC_5(t)=(t-d_0)E(t)-(1+d_1)T(t).
$$

Since $T(1)=E(1)$, its value at $1$ is $-D(1)E(1)$.
Insert this into $E(1)=w_1P(1)$ to obtain
$E(1)\,[kC_5(1)+D(1)P(1)]=0$. Its bracket is $E(1)$ by
the first identity. Hence $E(1)=T(1)=0$ and the quiet self
coefficient is exactly zero. The first identity also forces
$P(1)\ne0$ because $C_5(1)\ne0$.

These are the first two moments of the monic quartic with
origin root, so $P=tA_3$ with

$$
A_3=t^3-\sigma t^2+\frac65(\sigma-1)t-\frac{3\sigma-4}{10}.
$$

The case $\sigma=2$ has $P(1)=0$ and is excluded. At
$\sigma=4/3$, $P$ is divisible by $t^2$, as are $E-PD$
and hence $C_5$, contradicting the simple origin in $C_5$.

Put $F=T-tE$. Subtracting $t(E-PD)$ in the second
identity gives $F-P(U-tD)=C_5(V-tk)$. Multiplying by $k$,
reducing modulo $P$, and removing the common factor $t$
gives the exact three-coefficient relation

$$
k(F/t)\equiv (E/t)(V-tk)\pmod{A_3}.
$$

The column determinant of $E/t,\ tE/t,\ F/t$ reduced modulo
$A_3$ is
$-(\sigma-2)^2(3\sigma-4)^2(7\sigma-12)/12000000$.
The relation forces it to vanish; there is no inversion of
either reduced polynomial. Thus $\sigma=12/7$, for which
the actual mark polynomial also satisfies $\int_0^1 t^2 P=0$.
By the first primitive identity, $\int_0^1 C_5=\int_0^1 t C_5=0$:
integrate $E-PD$ and $t(E-PD)$ using $E(1)=0$ and
the three mark moments. Hence the five predecessor taps are
in fact a degree-six quadrature, by division by $C_5$.

## The earlier third-leader read now contradicts liveness

Let $w_x$ denote the weights at predecessor clocks. Exactness
through degree six gives $\sum_x w_x P(x)x^j=0$ for $j=0,1,2$.
Writing $A_4=C_5/t$, the four-height cofactor formula gives
$w_xP(x)A_4'(x)=\lambda$ at $r,z,v,u$. The common constant
is nonzero, since otherwise all four weights would vanish
and exactness on $t$ would fail. This uses signed, not
positive, weights.

At the earlier third leader $v$, and at its two marked
predecessors, all actual off-anchor donors are roots of
$C_4=C_5/(t-u)$. The fourth primitive action therefore makes
$JC_4(x)/P(x)=-\mathcal K(C_4)(x)$ affine on $r,z,v$.
Let $B_3=C_4/t$, so $A_4'(x)=(x-u)B_3'(x)$ there.
Multiplying the affine annihilation by the cofactor weights
gives $\sum_{x=r,z,v}w_x(x-u)JC_4(x)=0$. The omitted
terms at $u$ and $0$ vanish. Its degree is at most six,
earned above, so this is exactly

$$
0=\int_0^1 (t-u)JC_4(t)\,dt
=\frac{(1-u)^2}{2}\int_0^1 C_4(t)\,dt
 -\frac12\int_0^1 (t-u) C_5(t)\,dt .
$$

The last integral vanishes by the two hull moments, and
$u\ne1$, hence $\int_0^1 C_4=0$. Using $C_5=(t-u)C_4$
gives $\int_0^1 t C_4=\int_0^1 t^2 C_4=0$ as well.
Both $C_4$ and $P$ are monic quartics with an origin root
orthogonal against $1,t,t^2$. Their difference is $tS_2$
of degree at most three, and testing against its factor
$S_2$ gives $\int_0^1 t S_2(t)^2\,dt=0$. Thus $C_4=P$,
contradicting the nonzero marked heights at $r,z,v$.

## Replay

Self-contained exact SymPy arithmetic verifies the polynomial determinant
and the integral identities. From this directory:

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
