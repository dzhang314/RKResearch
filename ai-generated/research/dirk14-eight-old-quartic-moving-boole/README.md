# A genuine moving Boole input for the quartic DIRK14 old decoder

This is an exact **old-bank continuation**, with a strictly moving
physical restore and high-receiver geometry. It is not a new scalar
attachment, a later reverse row, or a real order-14 tableau.
The exact rational clock $r=249/1000$ gives two genuine eighth-old
embeddings, both with an eight-old degree-four decoder and two
literal forward restore rows. The symbolic construction has a free
symmetric starting clock $r$, not just a move of the later dirty
clocks in the [fixed quartic inlet](../dirk14-eight-old-quartic-nonpromoting-single/README.md).
The latter clocks by themselves left the projected moments fixed.

## Exact moving first six rows

Write $B=x(x-1)$, $G_2=x^2-x+1/5$, and use the first literal
clock sequence $0,r,1/2,1-r,1,1$ in old forward units,
with $r$ near $1/4$. On the first four rows choose
\[
 h=H(x)=k xG_2(x),\qquad k=r^2/(6G_2(r)).
\]
Thus at the first proper row $h=r^3/6$ is exactly its
true quadratic defect. The first proper row uses the two
literal trapezoid taps. At $1/2$ solve the three scalar
inputs through power two, including the prescribed true
defect $h$. These two actual rows determine the affine
ratios $T_3=(A x^3-x^4/4)/h$ and $R_0=Ah/h$.
At $1-r$ solve the four scalar inputs through power three
with this same $T_3$. Its additional independent $Ah$ read
is an exact identity, not a numerical fit.

To see why, on these donors $h=H$ is literally a cubic
polynomial, so at each of the three proper rows
\[
 Ah/h=k(T_3-1)+\frac{x^3/4-x^2/3+x/10}{G_2}.
\]
The last rational function differs from an affine polynomial
by $-(2x-1)/(60G_2)$. At the three symmetric proper labels
the latter ratio also has affine interpolation: it is odd
about the middle label, whose ratio is zero. The same
clock identity will pay a separate marked read at the
dirty $1$ below.

Fit the actual quadratics $T_4=(A x^4-x^5/5)/h$ and
$R_1=A(xh)/h$ to those three obtained rows. At the dirty
first $1$, use the five scalar columns through power four,
with $h$ temporarily an unknown height. By coefficientwise
rational calculation in $r$, the **original** remaining $Ah$
residual is identically
\[
 -\frac{(10r^2-10r+1)^2}{10r^3(r-1)}
       \left(h-\frac{r^2}{6(10r^2-10r+1)}\right)^2 .
\]
Choose that exact double root. Its independence from the
other mark is checked by the unsquared comparison:
put $P=(x-1)H$ and let $\mathcal{T}$ be the linear
coefficient map from the scalar defects through power four.
Then $\mathcal{T}P(1)=R_1(1)-R_0(1)$ and $JP(1)=0$.
Indeed the first three ratios of $JP/h$ are
$B(x)(x-1)(2x-1)/(10G_2(x))$; they have a degree-two
representative divisible by $x-1$ by the same affine
interpolation above. Thus the dirty $1$ also pays
$A(xh)=h R_1(1)$ with the chosen actual height.

For the clean copy of $1$, use the degree-four cardinal
weights on the five distinct labels and split the $1$ tap
to kill the actual $h$ input. Their monic hull $M$
has $\int_0^1 M=0$ by reflection, giving degree-five
quadrature. As $P=(x-1)h$ on all six physical rows and
$\int P=\int xP=0$, this literal clean row annihilates
$h,xh,x^2h$. The symbolic-field replay checks the actual
six rows, both independent marked conditions, every low
comparison and the clean scalar primitive of $x^5$.

## Moved double null, actual eighth, and original ranks

Let $v=x-1/2$ and $d=\sqrt{1/8-(3/2)(1/2-r)^2}$.
The exact primitives are
\[
 JM=B^2\left(v^2/6+1/48-(1/2-r)^2/4\right),\qquad
 JP=k B^2 v/5 .
\]
Set $a=1/2-d$, $\beta=5d/(3k)$,
$\sigma=M+\beta P$, and $F=J\sigma=B^2(x-a)^2/6$.
The radical and all required divisions are live near
$r=1/4$. The old double-null point $a$ is strictly moving
there as $r$ varies; it is not a change of late normalization.
At the seventh dirty clock $t=-1$ take its true height
$\sigma(t)/(\beta(t-1))$. The one new self is chosen from
the literal $(x-1)h=P$ comparison on the available six
donors, and the six earlier taps are solved on $P_4,h$.
All original low equations then hold.

At eighth, retain the same height curve
$\widehat h=\sigma/(\beta(x-1))$ and fit $F/h$ on the
five original dirty rows by $P_3+\mathbb{R}h$.
The actual new equation has six distinct known linear
factors $x(x-a)(x-r)(x-1/2)(x-1+r)(x-t)$ and one genuine
quadratic, both simple real roots checked at the moved
rational point. At each root use the true
$P_4,h,xh,x^2h$ inverse. The last marked target is
the actual fit for $A(x^2h)/h$ on those same five dirty
rows, not the scalar fit for $F/h$. The true old
decoder $D$ reproduces $P_4$ and kills $hP_2$.
Its two clean physical copy evaluations and primitives
are checked on every coordinate basis vector. The sample
$x^5-\sigma$ is decoded identically, and
$\sigma(x)=\beta(x-1)h$ on all eight old rows.

At both exact eighth embeddings the replay exhausts all
200 original rooted stage profiles through size eight on
the eight old and two exhibited forward rows. It finds
old ranks $F_5,F_6,F_7=2,3,5$ and true polynomial residual
ranks $Z_6,Z_7,\text{shallow }Z_8=1,4,6$. The two forward
rows are truly causal: the first at $a$ has a live free
diagonal because $\sigma(a)=F(a)=0$; the second, here
at old unit $2$, has live scalar restore pivot and a
nonzero preceding tap. The exact old $P_5+hP_1$ feature
rank remains seven, so no higher-degree decoder has been
quietly substituted.

These facts give a regular local moving family around each
guarded exhibited branch: its coefficient functions are
rational or simple radicals, and the necessary old ranks
persist. The rank upper bounds are also structural:
through grade six the lower action laws place the defects
in $hP_2$; through grade seven the last marked fit and
the exact scalar relation $x^5-\sigma$ put them in
$hP_3+\mathbb R h^2$. The decoder kills the first three
of those five modes; adding the two scalar alias degrees
gives at most four grade-seven residuals. The shallow
size-eight residuals lie in $BP_5$ by the literal old
copies. The exact rooted enumerations provide the
corresponding lower witnesses.

## A genuine new projected/scalar control

The actual grade-seven band contains $\sigma,x\sigma,F$,
all three zero at $a$, and an actual fourth direction
nonzero there. Its two primitive feet ratio therefore is
\[
 \rho=\frac{a^5(2a^2-7a+7)}{7a^2-7a+2}.
\]
For the old physical scale $s<0$, solve the true orientation
$G_6(as)/G_6(s)=\rho/a$, where $G_6$ is the monic shifted
$(1,1)$ Jacobi polynomial. Its six positive roots give
the strictly monotone ratio on $s<0$, and replay isolates
the unique root for both $r=1/4$ and $249/1000$.
The moved values are $a\simeq .3253618025746$ and
$s\simeq -.2586560371816$. Thus the actual reflected
sites $1<X_*=1-as<X_b=1-s$ move; their normalized ratio
$(X_*-1)/(X_b-1)=a$ demonstrably changes.

More than the clocks change. For
$\Phi=(X-1)(X-X_*)(X-X_b)$ let
$\Lambda(q)=(1-\rho)\int_1^{X_*}\Phi q-\rho\int_{X_*}^{X_b}\Phi q$,
the true positive functional governing the
[projected high receivers](../dirk14-eight-old-quartic-null-projected-ninth/README.md).
The normalized mean $\Lambda(X)/\Lambda(1)$ is certified
strictly different at the two exact old heads. Thus this
control genuinely changes the high target, unlike moving
the later dirty inputs with the original $a$ fixed.
A scalar rule and further reverse rows still require
separate simultaneous proof.

## Replay

Requires SymPy and python-flint. The old solver helpers and
exact rooted enumeration source are manifest-pinned.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
