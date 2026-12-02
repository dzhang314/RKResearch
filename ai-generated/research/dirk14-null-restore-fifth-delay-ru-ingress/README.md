# True independent $r,u$ controls for the fifth-delayed eight-row ingress

This adds **moving physical early rows**, not a moving scalar
root or a new ninth. The exact five-before-repeat construction
has two literal early controls, the separated clocks $r,u$.
Their first five rows are checked symbolically over
$\mathbb Q(r,u)$. Two explicit moves preserve the original
eight-row scalar/marked path without using a scalar fit, a
change of late normalization, or any higher-order output.

## Exact first-five formulas and original tests

Keep the physical reverse chronology $0,1,r,u,z$, first
$g=1/6$ at $1$ and zero elsewhere, and actual first two
height values zero. Set $L=r^2-4ru+u^2$ and
$\lambda=3(r-1)(r-2)$. The true next three proper labels
and live heights on this chart are
\[
 z=-ru(r+u)/L,\qquad h_r=\frac{r^3}{36(r-1)},\qquad
 h_u=-\frac{u^3(2r-u)}{36(r-1)(r-2u)},
\]
\[
 h_z=-\frac{r^3u^3(r+u)^2(2r-u)(5r^2-14ru+5u^2)}
                {36(r-1)L^4}.
\]
Use the indicated exact nonzero denominators, distinct
numerical labels, and live three proper heights. Solve
the first $r$ on scalar powers $0,1,2$, and the next $u$
on powers $0,\ldots,3$ with its actual $\lambda h_u$
cubic defect. The two genuine rows determine affine $P$
and $Q$ by their $Y^4$ defect and $Ah$ ratio. Solve the
$z$ row on powers $0,\ldots,4$ with the known cubic
and quartic actual defects. The exact rational replay
independently checks every one of the **35 original**
scalar power $0,\ldots,4$ and two marked $Ag,Ah$
comparisons on the five physical rows, including the
two surplus comparisons on the literal $z$ row. The
two moving controls are not introduced by extrapolating
the fixed $r=1/2,u=1/5$ square.

## Extension to a physical fifth delayed row and then the repeat

Keep a separated fourth proper $v$. Use the same guarded
physical height quadratic at $v$, the unsquared fifth
contact, and the actual $(Y-1)h$ height quadratic at the
repeat from the
[certified moved scalar/eighth root](../dirk14-null-restore-fifth-delay-moving-scalar/README.md).
The fifth and sixth scalar and marked polynomials used
there are actual interpolants on these newly rebuilt
proper rows, not frozen coefficients from the old $r,u$.
The coefficient map, contrast $M-6M(1)g$, and three
primitive divisions therefore still apply. In particular
the regular smaller monic fifth root still gives the
exact zero self on the genuine distinct seventh row,
before returning to numerical $1$ at physical row eight.

Choose the same two height-radical signs as that root,
and $v=87/100$. The separate cases
\[
             (r,u)=(501/1000,1/5),\qquad
             (r,u)=(1/2,201/1000)
\]
both yield actual eight causal rows. The script derives
each row again from the original inputs and checks all
72 original scalar and marked comparisons by outward
evaluation of the established exact identities. The
pre-repeat labels are numerically distinct with gaps
greater than $1/100$ in these fixtures; the six proper
pooled heights have magnitudes bigger than $10^{-4}$.
Each moving row recipe keeps live radicals, incoming
feature pivots and the actual degree-six pooled-height
representative.

This proves actual local two-control flexibility of the
**late ingress** (all defining strict guards are open),
not a solution of the signed scalar moments while varying
the controls simultaneously. Moving $r,u$ on a common
scalar sheet and paying its higher rows are separate
obligations. The exact
[fixed-root ninth test](../dirk14-null-restore-fifth-delay-moving-ninth/README.md)
is unaffected.

## Replay

SymPy and python-flint. The moving scalar/eighth arithmetic
is manifest-pinned; the exact rational first-five checker
is independent.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
