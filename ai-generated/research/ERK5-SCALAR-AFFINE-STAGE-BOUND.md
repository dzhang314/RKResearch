# Scalar affine tests still force six ERK stages at order five

A real explicit Runge–Kutta method of order five on scalar equations
$y'=x(t)y+g(t)$ needs **six stages**, the same minimum as for
ordinary order five. The scalar tests
[do miss an independent linear word condition](RK-LINEAR-TEST-DIMENSION.md),
but the remaining equations already rule out five stages.
For the cleared formal coefficient equations, six is also the minimum
over every nonzero commutative ring with identity in which $5!$ is a
unit. If $5!$ is not a unit, no stage count suffices. This is a written
proof, not a new Lean certificate.

## Without scalar forcing, five stages suffice

For the homogeneous scalar equation \(y'=a(t)y\), the minimum
at order five is **five**. The constant-coefficient case \(y'=y\)
forces the fifth-degree term in the stability polynomial, so fewer
than five explicit stages cannot work. The following tableau attains
five. Its rows are listed below the diagonal; all omitted entries
are zero.

| Stage | Entries below the diagonal | Weight |
|---|---|---|
| 1 | | \(1/36\) |
| 2 | \(1\) | \(11/96\) |
| 3 | \(1/4,\;1/4\) | \(-4/9\) |
| 4 | \(23/125,\;-22/125,\;24/125\) | \(125/288\) |
| 5 | \(0,\;6/25,\;4/25,\;1/5\) | \(125/144\) |

Write \(a_j,g_j\) for the Taylor coefficients at the start of the
step. For \(y'=a(t)y+g(t)\), the exact step and the tableau agree
through degree four in the step size. At degree five, the tableau
minus exact coefficient is
\[
 \frac{(a_0^2+a_1)g_2-(a_0a_1+a_2)g_1+(a_1^2-a_0a_2)g_0}{60}.
\]
The [exact replay](erk5-scalar-homogeneous-replay.py) obtains this
polynomial directly from the scalar ODE and the stage equations.
It vanishes when \(g=0\). But for \(y'=ty+t^2,\ y(0)=0\), the
tableau gives coefficient \(1/12\) in place of \(1/15\).
Thus the tableau does not pass scalar affine order five.
The same replay checks all ordinary conditions through order four.

This distinguishes the sharp stage counts: five on homogeneous
scalar tests, six on scalar affine tests, and six for ordinary order
five. The rational identities also verify the corresponding cleared
formal conditions over nonzero commutative unital rings with \(5!\)
invertible. This witness is exact arithmetic, not a Lean certificate.

## Which equations are needed?

For a tableau $(A,\mathbf b)$ put
$$
 \mathbf c\coloneqq A\mathbf1,\qquad
 C\coloneqq\operatorname{diag}(\mathbf c),\qquad
 B_i\coloneqq\mathbf b^{\mathsf T}\!A^i,\qquad
 \mathbf d\coloneqq A\mathbf c,\quad
 \mathbf e\coloneqq AC^2\mathbf1,\quad
 \mathbf f\coloneqq A\mathbf d .
 \tag{1}
$$
Use the palm moments (including the tall and bushy specializations)
and the three individual mixed moments:
$$
 B_i C^k\mathbf1=\frac{k!}{(i+k+1)!}\quad(i+k\le4),\qquad
 B_0C\mathbf d=\frac18,\quad
 B_0C^2\mathbf d=\frac1{10},\quad
 B_0C\mathbf e=\frac1{15}.
 \tag{2}
$$
The only relaxed pair is replaced by its sum:
$$
 B_1C\mathbf d+B_0C\mathbf f=\frac7{120}.
 \tag{3}
$$
Indeed, for each positive terminal forcing index, the coefficient
of that forcing term separates its prefix word except when the
prefix letters of weights one and two commute. This can occur
only at order five and gives the canonical sequences $(0,1,1)$
and $(1,0,1)$. Their individual exact weights are $1/40$ and
$1/30$. Scalar tests therefore give their sum. The zero-terminal
representatives add no constraints: they replace a final $j$ by
$(j-1,0)$, as in the [word correspondence](RK-LINEAR-TEST-DIMENSION.md).
All other scalar coefficients through order five give (2).

## Proof

The cleared tall condition makes $5!$ a unit and forces at least
five stages. Pass to a maximal residue field, where all fractions
below make sense, and suppose there are exactly five stages. Write
$x=c_2$, $y=c_3$, $z=c_4$, and $w=c_5$. The equation
$B_3\mathbf c=1/120$ makes $b_5$ and every immediate
subdiagonal entry nonzero.

**Find a four-dimensional space that constrains the stage columns.**
On $\mathbf c,C^2\mathbf1,\mathbf d$ the three rows
$B_1,B_2,B_3$ have the matrix
$$
 \begin{pmatrix}
 1/6&1/12&1/24\\
 1/24&1/60&1/120\\
 1/120&x/120&0
 \end{pmatrix},
 \tag{4}
$$
of determinant $x/345600$. They vanish in the last coordinate as
rows, and all three columns vanish in the first coordinate. Hence
$$
 V\coloneqq\operatorname{span}(\mathbf1,\mathbf c,C^2\mathbf1,\mathbf d)
 \tag{5}
$$
is four-dimensional and complementary to the last coordinate
vector. Define
$$
 \mathbf r^{\mathsf T}\coloneqq B_1-B_0(I-C).
 \tag{6}
$$
Equations (2) give $\mathbf r^{\mathsf T}V=0$ and
$\mathbf r^{\mathsf T}C^3\mathbf1=\mathbf r^{\mathsf T}\mathbf e=0$.
Moreover
$$
 \mathbf r^{\mathsf T}C\mathbf d=B_1C\mathbf d-1/40,\qquad
 \mathbf r^{\mathsf T}\mathbf f=B_0C\mathbf f-1/30.
 \tag{7}
$$
So (3) says $\mathbf f+C\mathbf d$ also lies in its kernel.

To use these inclusions, the row must be nonzero. If its last
entry were zero, it would vanish on all five coordinates by (5).
Then (7) would give $B_1C\mathbf d=1/40$. In that case the row
$B_1(I-C)-2B_2$ vanishes on $V$ and on the last coordinate vector,
by (2) and this value. Its fourth entry is $b_5a_{54}(1-z)$,
so $z=1$. But then the fourth entry of $\mathbf r^{\mathsf T}$
is $b_5a_{54}\ne0$, a contradiction. We have proved
$\ker\mathbf r^{\mathsf T}=V$ and $w\ne1$, since
$r_5=-b_5(1-w)$.

**Determine the first two nonzero clocks.**
The column $\mathbf e$ lies in $V$ and vanishes at rows one and
two. Therefore
$$
 \mathbf e=\mu\mathbf d+\nu(C^2\mathbf1-x\mathbf c),\qquad
 \nu=\frac{1}{10x},\quad \mu=\frac45-\frac{1}{5x},
 \tag{8}
$$
where $B_0$ and $B_0C$ give the two coefficients. The column
$\mathbf e-x\mathbf d$ vanishes through row three, whereas
$B_2$ is supported on those rows. Applying $120B_2$ to (8)
gives $0=\mu-x+(2-5x)\nu=3/10-x$.

For the next clock use the formal integral on $[0,1]$ and put
$$
 Q(t)\coloneqq t^3-\frac65 t^2+\frac3{10}t .
 \tag{9}
$$
It is the unique monic cubic vanishing at zero with
$\int Q=\int tQ=0$. Also $\int t^2Q=1/600$.
If $C^3\mathbf1$ were a combination of the lower clock columns,
the monic cubic vanishing at all clocks would, by these two
moments, be $Q$. But $Q(x)=9/1000\ne0$. Since $C^3\mathbf1\in V$,
the space $V$ therefore consists precisely of clock polynomials
of degree at most three. The polynomial representing
$\mathbf d$ has the first two moments of $t^2/2$ and vanishes
at $0,x$; thus it is
$$
 D(t)\coloneqq t^2/2-5Q(t).
 \tag{10}
$$
Now $B_2\mathbf d=B_2C^2\mathbf1/2$, so $B_2Q(C)\mathbf1=0$.
Put $N_3(t)\coloneqq t(t-x)(t-y)$. Since $B_2$ is supported
on the first three rows, it also gives zero on $N_3$.
The difference $Q-N_3$ is quadratic, so the paid $B_2$
moments give
$$
 \int \tfrac12(1-t)^2 N_3(t)
    =\int \tfrac12(1-t)^2 Q(t)=\frac1{1200}.
 \tag{11}
$$
At $x=3/10$ the left side is $(4-5y)/1200$, giving $y=3/5$.

**Force the last clock to equal one.**
Since $\mathbf f+C\mathbf d\in V$, the column $\mathbf f$
has a quartic representative with leading coefficient $5$.
It vanishes at the first three clocks, now known to be distinct,
so it is $N_3(t)(5t+\eta)$. The moment $B_0\mathbf f=1/24$
and the integrals
$$
 \left(\int N_3,\int tN_3,\int t^2N_3\right)
   =\left(\frac1{25},\frac7{200},\frac{19}{600}\right)
 \tag{12}
$$
give $\eta=-10/3$. Subtracting $5(z-2/3)N_3$ leaves a column
that vanishes on the first four clocks. Since $B_1$ is supported
there,
$$
 \frac1{120}=B_1\mathbf f
   =5(z-2/3)\int(1-t)N_3(t)=\frac{z-2/3}{40},
 \tag{13}
$$
so $z=1$. Finally $B_0C^2\mathbf d=1/10$ and (10) give zero
on $t^2Q$ under the tableau quadrature. Subtract
$N_3(t)(t-1)(t-w)$ from $t^2Q$. This is a quartic with the
same values at all five clocks. Exact quartic quadrature yields
$$
 \frac1{600}=\int N_3(t)(t-1)(t-w)=\frac{-2+3w}{600}.
 \tag{14}
$$
Thus $w=1$, contradicting (6). No distinctness was assumed for
the last two clocks. All divisors used are units whenever $5!$
is a unit.

## Attainment

Use the existing [six-stage tableau over the paid coefficient ring](erk-five-ring-witness/README.md).
It satisfies all the ordinary order-five equations, so it also
satisfies the scalar affine equations. The order-six tall
elementary weight is $1/960$, with cleared residual
$6!/960-1=-1/4$. This is a unit over every allowed nonzero
coefficient ring. The tableau therefore has exact scalar-affine
order five, including in the formal ring setting.
