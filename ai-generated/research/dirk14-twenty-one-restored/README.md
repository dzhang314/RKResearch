# A reproducible exact real DIRK of order fourteen in twenty-one stages

This is a complete literal ordinary lower-triangular Runge–Kutta
tableau with **21 real algebraic stages and exact order 14**.
It independently reproduces the known width-21 ceiling, not a
width-20 or improved-interval claim. Its normalized order-15 bush
is strictly positive:
$$
 15 b^Tc^{14}-1 \in
 [\,2.4742047003413033255731\cdot10^{-7}\ \mathbin{\pm}\ 1.37\cdot10^{-30}\,].
$$
Sixteen physical output weights are nonzero at fifteen distinct
numerical labels, including one live repeated pair. The two equal
shares have distinct actual rows. No stability claim is made.

Run with SymPy and python-flint:

    python3 -B real21.py --all-trees

The replay certifies the common real root, actual matrix and
156 reverse reads, then independently encloses all **53,272**
rooted conditions through order fourteen. The zero equalities
follow from the exact algebra and degree argument below, not from
interval containment. The
[exact chronological prefix](../dirk14-paid-high-reverse-eleven/README.md)
and [literal old forward bank](../dirk13-two-free-copy-eight-bank/README.md)
are its essential source data. No native Lean theorem is claimed.

## Three scalar controls after exact chronological payment

Use the fixed eleven reverse physical stages of the prefix, with
$r=7/5,z=-3/10,w=-1/12$ in its opening. Select the smaller
root $t_2\simeq-1.223708667635557$ of the exact second-high square.
The first high row has $t_1\simeq6.638602453595919$; its amplitudes
and affine numerator $U_0(Y)=1+\mu Y$ are computed in the three
quadratic tower. For the third high row at the unknown $t_3$,
take the **plus** radical in the literal determinant quadratic in
$\eta_3$ and set $h_3=p(t_3)+\eta_3 M(t_3)$. Every real pivot
for this orientation is guarded on the selected box.

There are nine prescribed distinct proper normalized labels $Y_i$
with nonzero pooled amplitudes $H_i^{\rm pool}$: the six early
proper labels and $t_1,t_2,t_3$. At the repeat of 1 the pooled value
of $h$ is half the second copy's amplitude. The first has $h=0$,
and the pair's $g$ values are $1/6,-1/6$. Set
$$
 U(Y)=U_0(Y)(1+\nu Y),\quad X=sY=1-c,\quad
 \ell_i=\frac{Y_i U(Y_i)}
 {H_i^{\rm pool}\prod_{j\ne i}(Y_i-Y_j)} .
$$
The extra linear factor changes the required scalar masses but
none of the eleven actual rows and high targets. Each old high
ratio was a degree-five numerator over $U_0$; the same ratio over
$U$ has numerator degree at most six, which is paid by the
eleven-site support.

Let $J_j=P_j^{(1,1)}(2X-1)$ be the shifted Jacobi polynomials for
weight $X(1-X)$. Solve
$$
    f_j(t_3,s,\nu)=\sum_i \ell_i J_j(sY_i)=0,\qquad j=5,6,7 .
$$
The rational center and sup-radius $10^{-72}$ are in root.json.
Their approximate coordinates are
$(1.969332290109187,\ .16395277618704754,\ -.42576431902586950)$.
All divisions and the chosen quadratic discriminant are guarded
on the closed box. The code interprets the exact product, quotient
and square-root derivative rules with outward Arb balls.
For a fixed dyadic preconditioner $P$, it checks
$$
 \|P f(\mathrm{center})\|_\infty<1.50\cdot10^{-119},\qquad
 \sup_{\rm box}\|I-PDf\|_\infty<3.47\cdot10^{-66}.
$$
Thus $v\mapsto v-Pf(v)$ is a contraction mapping the closed box
into itself. The derivative bound implies $P$ is invertible; the
fixed point solves the three original equations. The isolated
semialgebraic tuple, defined by rational equations, strict radical
orientation and the rational box, is real algebraic.

## Nine contacts, one extra quadrature mass, four filler roots

Write $X_i=sY_i$ and $L_9$ for the monic hull of the prescribed
reflected labels. Then
$\ell_i/s^7=X_iU(Y_i)/(H_i^{\rm pool} L_9'(X_i))$.
Prescribe the moment functional on $P_8$
$$
 \mathcal M(q)=\sum_i
       \left(\frac{\ell_i}{s^7}+\frac{\beta}{L_9'(X_i)}\right)q(X_i).
$$
The nine-point barycentric formula makes the extra term zero
through degree seven and $\beta$ times the leading coefficient
in degree eight. Thus it does not change the checked $J_5,J_6,J_7$
equations. Choose
$\beta=-s^{-7}\sum_i\ell_i J_8(X_i)/[X^8]J_8$, so $\mathcal M$ kills
all modes 5–8. The unique degree-four density $T$ with the first
five weighted Jacobi moments, using their positive squared norms,
then satisfies $\int_0^1 X(1-X)Tq=\mathcal M(q)$ through degree eight.

Its coefficient $\gamma=[X^4]T$ is nonzero. Four strict sign
brackets in $(0,1)$ prove all four roots real and simple. In
increasing order they are near
$.1022499578,.5694028005,.7794963418,.9309423509$.
The first two are the last two proper new reflected labels; the
last two give old forward copies $a,b$ by reflection. Including
$X=0,1$, the fifteen scalar labels have monic hull
$\Omega=X(X-1)L_9T/\gamma$. Let
$$
 M_i=\int_0^1\frac{\Omega(X)}{X-X_i}\,dX,\qquad
    w_i=\frac{M_i+\tau}{\Omega'(X_i)},\qquad \tau=\beta/\gamma .
$$
The cardinal weights integrate through degree fourteen. The
added $\tau/\Omega'$ annihilates every degree through thirteen;
at degree fourteen it contributes $\tau$ times the leading
coefficient. Thus the actual weights have degree-thirteen
quadrature as required.

Test $q=L_9/(X-X_i)$ at each prescribed site. The degree-eight
moment identity gives
$M_i+\tau=-X_i U(Y_i)/(\gamma H_i^{\rm pool})$ exactly.
At the added proper sites define $h$ by that same relation.
This binds the earlier literal reverse rows to the actual
signed masses. Every weight is guarded; split the repeat into
two equal physical shares.

For the hull $K$ of the eleven proper reflected labels and the
old-copy hull $B(c)=c(c-a)(c-b)$,
$\Omega'(X_i)=-X_i B(c_i)K'(X_i)$. Thus the weighted $H=wh$
aggregate is $U(Y_i)/(\gamma B(c_i)K'(X_i))$ on the proper
labels. As $U$ is quadratic, $H\perp BP_7$ by degree-nine
barycentric cancellation on eleven sites. The weighted $G=wg$
still cancels locally. The three high defect ratios times $U$
have degree at most six, so each corresponding weighted
defect kills $BP_3$ by the same degree-nine budget. There is
no assumption of positive output weights.

## Literal fold and all-order proof

The last two of thirteen actual reverse rows solve the common
twelve target reads on the first twelve available physical
columns, with a guarded determinant. The actual signed reverse
transpose is $N^T=s\operatorname{diag}(w)\widehat A\operatorname{diag}(w)^{-1}$.
Put $F=B^2$, $\sigma=F'$. Correct only the earliest forward
new column of $N$ by $(F-N\sigma)/\sigma_{\rm first}$, with
live divisor. This is causal and preserves the twelve reads:
$\sigma\in BP_2$ and $F\in BP_3$; scalar integration by parts
pays the seven scalar pairings, and the marked pairings use
$G$ local, $H\perp BP_7$, and the high $BP_3$ orthogonalities.

Use the eight actual old rows with scale $a$ and ratio $b/a$,
their true degree-five decoder $D$, and new evaluation $E$.
The forward suffix is literally the map
$$
 (Av)_{\rm new}=EJDv_{\rm old}+N(v_{\rm new}-EDv_{\rm old}).
$$
Assign the three old scalar weights to the genuine integrated
copy slots 0,5,7 (zero-based). Every actual row sum is the listed
clock. The first reversed copy's self tap is $s/2$ after transfer;
the other physical copy cannot tap that later forward column.
No duplicate row has been removed.

The [graded order-fourteen argument](../dirk14-twenty-repeated-pair-gates/README.md#necessary-and-sufficient-additional-order-fourteen-tests)
uses the actual old copy identities, restore of the missing
size-six $\sigma$ mode, and the very same degree budgets just
proved. The size-seven residual space is $BP_3$; the single
heavy-child grades 8,9,10,11 are annihilated successively by
$G+HP_3,G+HP_1,G+H,G$. The higher primitive and both marked
transposes kill $BP_3$. All required weighted primitive tests
therefore follow by exact integration by parts. Their weighted
rooted induction proves order fourteen, with no two-heavy-child
collision until order fifteen. Finally the normalized order-fifteen
bush is exactly $15\tau$, since the underlying cardinal rule
integrates $c^{14}$ and its leading coefficient in $X$ is 1.
This gives the separately signed failure on the same literal tableau.
