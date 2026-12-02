# Degree-eight global height with six actual nonlinear-G reverse rows

This gives a new **signed fourteen-site scalar rule and six actual reverse rows**. It keeps the lower six of the [resonant local seven](../dirk14-diffuse-d2-nonlinear-g-seven-resonant-local-seven/README.md), but now uses a globally degree-eight height, a negative dilation, a genuinely affine cofactor, and an exact scalar rule through degree thirteen. The prior local seventh is not a stage of this construction. No seventh on this scalar rule, completed forward restore, high transfer or ordinary Runge–Kutta order is claimed.

## Four exact Jacobi moments by a quartic clock

Use $X=\eta Y$, with $\eta=-1/10$, and take the five actual proper clocks and heights $(Y_i,g_i)$ from the lower six of the predecessor. Their first proper pair is $(1,1/6)$. Put
$$
 H_5(X)=\prod_{i=1}^5(X-\eta Y_i),\qquad
 T_4(\eta Y_i)=6g_i/Y_i,\qquad \deg T_4\le 4 .
$$
Seek a monic degree-seven polynomial
$$
 m=H_5(X)(X^2+uX+v)+C T_4,\qquad F=(X-b)m .
$$
All five normalized physical heights $g(Y)=Ym(\eta Y)/(6C)$ hold identically, and $C=m(\eta)$ since $T_4(\eta)=1$.

Write $\mu(f)=\int_0^1 X(1-X)f(X)\,dX$. The four equations $\mu(FX^j)=0$ for $0\le j\le3$ are four homogeneous linear equations on $(u,v,C,1)$, with entries affine in $b$. The exact determinant over the predecessor's cubic field has degree four. It has a simple real root in $(.50110,.50112)$ by the outward sign and derivative checks. At that root the leading three-by-three square is strictly invertible, so its affine solve pays the fourth equation by the exact determinant identity. The resulting $C$ lies in $(9.93,9.94)\cdot10^{-6}$.

## Signed scalar reconstruction

Let $H_4$ be the hull of the first four proper physical sites, let $x_6=\eta Y_5$ be the sixth row's clock counting the origin first, and set
$$
 W(Z)=\mu_X\!\left(\frac{F(X)-F(Z)}{X-Z}\right),\qquad
 \lambda(X)=1+\frac{s}{\eta}X,\qquad s=-41/50 .
$$
All seven roots of $m$ are simple real and separate from $b$. On that modulus $WH_4$ is a unit. Define
$$
 E=(WH_4)^{-1}\lambda\bmod m,\quad
 \Theta=-m(x_6)/E(x_6),\quad
 \Phi=H_4(m+\Theta E),\quad
 \Omega=X(X-1)(X-b)\Phi .
$$
The inverse is a guarded seven-by-seven solve with degree-six remainder. The nonzero $\Theta$ lies in $(1.89,1.90)\cdot10^{-15}$. In addition to the stipulated $x_6$, the degree-seven factor $m+\Theta E$ has six simple real roots in separate rational brackets. Thus $\Omega$ is the actual monic hull of fourteen distinct physical clocks. For any such clock $x_i$, let $I_i=\int_0^1\Omega(X)/(X-x_i)\,dX$ and $w_i=I_i/\Omega'(x_i)$. These are the unique cardinal weights, so every scalar moment through degree thirteen holds exactly. Every $|w_i|>5\cdot10^{-13}$, all physical gaps exceed $.0083$, and every $|\lambda(x_i)|>.0086$. No claim of positive weights is used.

For each of the eleven proper sites of $\Phi$, one has $m(x_i)\ne0$ and the actual cofactor identity
$$
 I_i m(x_i)=\Theta\lambda(x_i).
$$
Indeed divide $\Phi/(X-x_i)$ by $m$: its quotient has degree at most three and vanishes in the integral against $X(X-1)F$. The remainder has degree at most six. The cardinal rule on the eight simple $F$ roots is exact against $X(1-X)\,dX$ through degree eleven by the same degree-three orthogonality. Its cardinal weight at $z$ is $W(z)/F'(z)$. The factor $X-b$ kills the contribution at $b$ and cancels the matching factor of $F'(z)$ at each $m$ root. Hence
$$
 I_i=-\Theta\sum_{m(z)=0}\frac{\lambda(z)}{m'(z)(z-x_i)}
     =\Theta\frac{\lambda(x_i)}{m(x_i)}.
$$
The last equality is the degree-at-most-six partial-fraction expansion, valid since all seven poles are simple and $x_i$ is not a pole.

For the next scalar moment, divide $\Phi$ by $m$ itself: the quotient is monic of degree four, and the analogous remainder sum is $-\Theta\sum_z\lambda(z)/m'(z)=0$, since the affine $\lambda$ has zero degree-six coefficient in cardinal interpolation. Therefore
$$
 \sum_i w_i x_i^{14}-1/15=-\int_0^1\Omega(X)\,dX
           =\mu(FX^4)\in(2.84,2.86)\cdot10^{-7}.
$$
This is a strict size-fifteen *scalar* failure, not an exact order-fourteen claim.

## Physical rows and remaining conditions

For each of the first six literal lower triangular normalized rows $A_i$, use the raw entry $\eta w_i A_{ij}/w_j$ on its actual donor. This well-defined signed rebinding preserves each scalar and marked row identity with the stated physical change of scale. With the normalized affine factor $1+sY$, replace the prior quartic marked ratio $Q_2$ by
$$
 Q_2-\frac{s[Y^4]Q_2\,(F_6/Y)}{1+sY},
$$
where $F_6$ is the six-clock normalized hull. It preserves the actual five proper values because all are roots of $F_6/Y$; the origin input height is zero. The first two marked and six scalar ratio targets remain unchanged. The replay compares **36 scalar and 18 marked** literal raw outputs, retains the actual lower triangular chronology, and checks the genuine affine factor at every scalar point.

The unused root near $.24117$ is the designated old first-forward anchor. The existing old-bank formulas are instantiated with the physical scale $1-b$ and the reflected location of that anchor; their old dirty root lies in $(1.2590,1.2591)$. The same old 72 component and 200 rooted-profile enclosure checks, ranks and all eligible restore divisors are replayed at the new parameters. This is not execution of the future restores, nor a proof of their old $D_7$ transfer at the new global degree.

Requires Python 3, SymPy and python-flint, the exact resonant local seven, and the three pinned old-bank packets in the executable.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python3 -B replay.py | diff -u expected.txt -
