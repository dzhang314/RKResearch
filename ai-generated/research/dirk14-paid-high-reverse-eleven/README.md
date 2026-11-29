# Eleven causal reverse rows paying all twelve DIRK14 reads

This is a real guarded reverse prefix, not an order-fourteen
tableau by itself. It pays all six chronological surplus equations
of the [twenty-stage gate theorem](../dirk14-twenty-repeated-pair-gates/README.md).
Both versions of the tenth physical reverse row have distinct
proper clocks and nonzero amplitudes. The eleventh is analytic in
a guarded variable. The [width-21 completion](../dirk14-twenty-one-restored/README.md)
attaches a compatible signed scalar quadrature.

With SymPy and python-flint, run:

    python3 -B reverse.py

An optional first positional argument selects a different research
directory with the [exact DIRK13 reverse opening](../dirk13-eighteen-repeated-pair-real/README.md).
The computation checks identities in three nested quadratic quotient
algebras by exact rational normal form. It then checks the selected real
radical branches, distinctness, amplitudes and all 132 literal reads
for each of two examples. No irreducibility is needed: every inversion
has an explicit recursive norm inverse, whose identity also holds
under the selected real evaluation.

## Exact first high row

Fix $r=7/5,\ z=-3/10,\ w=-1/12$ and the source's negative-root
orientations for its three quadratic quantities $k,v,h_w$.
Its first eight physical reverse rows and nine target reads are
the literal source. As in the gate theorem let $p$ represent
$h+\kappa g$ in degree six, $M=Y L_6$ be its hull and
$Y^j p=Mq_j+r_j$. Put
$$
 n=[Y^6]p,\qquad m=[Y^6]r_1/n,\qquad f=mp-r_1 .
$$
Here $n\ne0$ and $\deg f\le5$. Compute the exact affine quotient
$$
 Q_{\rm a}=
 \frac{f[R-mQ+\kappa(1-m)+\mathcal T f]+(m-Y)Jf}{M}.
$$
Its nonzero-leading-coefficient root $t_1$ gives
$\eta_1=n/(m-t_1)$ and $h_1=p(t_1)+\eta_1 M(t_1)$.
It agrees with the root bracket in the
[first-high packet](../dirk14-twenty-paid-first-high-row/README.md).
Use the same affine reconstruction for $\mu$, so $U_0=1+\mu Y$.
The replay checks the entire equation $V_1=\rho E_1$ coefficientwise
in the original tower. In particular it checks $E_{1,1}=mE_{1,0}$
and $E_{1,2}=m^2E_{1,0}$. Use seven scalar monomials plus $g,h$
as row nine's live tap basis, not the rank-losing nine-low block.
The three high ratios retain their degree-five numerators over $U_0$.

## Exact tenth and eleventh rows

Keep those high targets. Write $E(t,\eta)=v(t)\eta+q(t)$ and
$U_0(t)V(t,\eta)=B^0(t)+\eta\mathcal L(t)$. For row ten
$l(t)=(-mt,m+t,-1,0)$ kills $E_1$ by the exact identities above
and every $E(t,\eta)$ by $q_0=0,q_1=n,q_2=nY+mn$.
Thus the contact fixes $\eta=N(t)/D(t)$, where $N=-lB^0$ and
$D=l\mathcal L$, with guarded $D$. Let $E'=qD+vN$ and
$V'=B^0D+\mathcal LN$. They and $E_1$ lie in $l(t)^\perp$,
where the third coordinate is determined by the others.
The remaining test is precisely the determinant on coordinates
$(0,1,3)$ of $[E_1,E',V']$, with independence of the first two
columns separately guarded.

The exact determinant has degree nine. Dividing coefficientwise
by $Y^2 U_0(Y)(Y-t_1)^2$ leaves a nonzero scalar times the square
of a monic quadratic. Its two guarded real roots appear as
double roots in the original determinant:
$$
 (t_2,h_2)\simeq(-1.223708667635557,\,7.996870670188666),\qquad
 (1.198367162663757,\,0.198359060169874).
$$
No equality is inferred from numerical multiple roots.

For row eleven the condition with that actual $E_2$ is simply
$\det[E_1,E_2,E(t_3,\eta),V(t_3,\eta)]=0$. By multilinearity
it is quadratic in $\eta$. Select either real radical branch
when its leading coefficient and discriminant guards hold, and
verify the three-column rank. The causal quotient theorem then
pays all its reads. For example $t_3=2$ with the minus orientation
gives a guarded row for each $t_2$. The replay independently
assembles all eleven physical rows, with actual nested nonzero
tap pivots, and checks all 132 enclosures. One can move $t_3$
on a guarded interval using the same quadratic.
