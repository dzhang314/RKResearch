# Exact twenty-row repeated-pair fold and the causal gate for order fourteen

**Scope.** This gives a literal 20-stage real ordinary DIRK of exact
order thirteen, with scalar quadrature through degree thirteen. In the
specified family, order fourteen is equivalent to six remaining scalar
equations in three chronological ranks (3+2+1). The example fails
them. No new order-fourteen upper bound or general lower is claimed.

Run the following with SymPy and python-flint in the repository layout:

    python3 -B replay.py --all-trees

An optional first positional argument selects a different research directory
containing the two predecessors. The replay certifies six simple real
roots, all mass, pole, restoration and causal divisors, and a strict mixed
order-fourteen failure. The 20,299 rooted enclosures independently check
the assembly; equality is proved by the exact predecessor and degree
argument, not by intervals containing zero.

## Literal coefficients and degree-thirteen quadrature

Use the [eight-row old bank](../dirk13-two-free-copy-eight-bank/README.md)
with its three genuine integrated copy clocks $0,a,b$, actual degree-five
decoder $D$, and source identities. Put $B(x)=x(x-a)(x-b)$, $F=B^2$ and
$\sigma=F'$. Here $x$ is the actual forward clock. Let $P_k$ denote
polynomials of degree at most $k$ in any affine clock coordinate.

Write $X=1-x=sY$ with nonzero $s$. On the twelve new rows, in reverse
chronology, retain the first eight reverse arithmetic rows of the
[exact width-18 fold](../dirk13-eighteen-repeated-pair-real/README.md):
its first six, its exact fifth proper root $v$, and its analytic sixth
proper quadratic amplitude at $w$. Here $w$ names a single clock,
distinct from the indexed output weights $w_i$. There is a single
repeated label $Y=1$, with equal output weights and opposite
$g$ values $1/6,-1/6$; all other $g$ vanish. The first copy and the
true reverse terminal $Y=0$ have $h=0$.

Let $\ell(X)$ be the monic hull of the six prescribed distinct proper
labels $X_i=sY_i$. Let $h_i^{\rm pool}$ be the early $h_i$ except that
at 1 it is half the second copy's amplitude. For affine $U(Y)=1+\mu Y$,
choose a degree-six density $T$ by
$$
 \int_0^1 X(1-X)T(X)q(X)\,dX
 =\sum_i \frac{X_i U(Y_i)}{h_i^{\rm pool}\ell'(X_i)} q(X_i),
 \qquad q\in P_5 .
$$
The positive Gram determines the first six Jacobi coefficients and
leaves the coefficient of $P_6^{(1,1)}(2X-1)$ free. Six simple real roots
disjoint from the prescribed labels give four added proper new labels
and, by reflection, the two old copies $a,b$. The fourteen distinct
scalar labels, including $X=0,1$, have monic hull
$\Omega=X(X-1)\ell T/\gamma$, $\gamma=[X^6]T\ne0$. Use the fourteen
cardinal-integral weights, exact through degree thirteen. Let
$M_i=\int_0^1\Omega(X)/(X-X_i)\,dX$ be the cofactor integral.
Test $q=\ell/(X-X_i)$ at a prescribed site to obtain its given
$h_i^{\rm pool}=-X_i U(Y_i)/(\gamma M_i)$ exactly. Define each of the
four added $h_i$ by that same formula. Only the three integrated old
physical copy rows (zero-based slots 0,5,7) receive old output weight.

Write $G=wg$ and $H=wh$ for coordinatewise weighting on the new rows.
For the monic hull $K$ of all ten distinct proper new reflected labels,
$\Omega'(X_i)=-X_i B(x_i)K'(X_i)$. Thus the $H$ aggregate at each
proper label is $U(Y_i)/(\gamma B(x_i)K'(X_i))$. Consequently $G$ kills
all scalar polynomials, locally at the repeat, and $H\perp BP_7$
by barycentric leading coefficient: $\sum_i f(X_i)/K'(X_i)=0$ for
$\deg f\le8$, including the factor $U$. All cofactor masses, proper
and old clock separations, $U(Y_i)$, old-bank pole factors and other
displayed divisors are assumed guarded. The weights need not be positive.

The normalized reverse matrix $\widehat A$ is causal and has the
following nine low reads, inherited from the source:
$$
\begin{array}{ll}
\widehat A1=Y,&\widehat A Y=Y^2/2,\\
\widehat A Y^2=Y^3/3+g,&\widehat A Y^3=Y^4/4+3g/2+\lambda h,\\
\widehat A Y^4=Y^5/5+9g/5+hP,&\widehat A Y^5=Y^6/6+2g+hC,\\
\widehat A g=g/2+h,&\widehat A h=hQ,\quad \widehat A(Yh)=hR .
\end{array}
$$
Here $P,Q$ are affine and $C,R$ cubic. The actual literal low entrance
uses the selected nonzero $v$ pivot, the exact square factor for $v$,
and the $w$ quadratic with nonzero slope and discriminant guards.

Form $N^T=s\operatorname{diag}(w)\widehat A\operatorname{diag}(w)^{-1}$,
under the reverse permutation. Correct the first forward new column
of $N$ by $(F-N\sigma)/\sigma_{\rm first}$, where its denominator is
nonzero. This is causal and preserves the nine reads: scalar integration
by parts pays its pairings with the six scalar inputs, since the
corresponding errors kill $\sigma$; the $G,H,YH$ inputs use
$F\in BP_3$, $\sigma\in BP_2$, and the same $H$ budget.
The old live $F,\sigma$ values are zero. With new-clock evaluation $E$,
the full physical map is the old rows and
$$
     (Av)_{\rm new}=EJDv_{\rm old}+NZ(v),\qquad
     Z(v)=v_{\rm new}-EDv_{\rm old}.
$$
Its true row sums are the given clocks. Its elementary profiles
through size seven are pure on all weighted sites by the two old
copy identities, the deleted size-six $\sigma$ mode, and
$N\sigma=F$. Order thirteen follows from the predecessor proof,
using the stronger $H\perp BP_7$ in place of $H\perp BP_6$.

## Necessary and sufficient additional order-fourteen tests

Let $Z_m$ span the actual residuals of size-$m$ elementary vectors.
The literal old-bank rank gives $Z_7=BP_3$ on evaluation. For
$8\le m\le11$ a root has at most one child of size $l\ge7$. Its
residual is in $BP_{m-4}$ plus $P_{m-l-1}NZ_l$ if there is such a
child. The polynomial remainder has degree at most $m-1$ and
vanishes at each of the three old copies by their actual evaluation
and integration identities. This only uses scalar purity of the
smaller sibling primitives, not of the heavy child.

Write $W_j=w(1-x)^j$, $D_j=N^T W_j-W_{j+1}/(j+1)$, and
$L_j(v)=\sum_{\rm all}b_i(1-c_i)^jv_i$. The exact scalar quadrature
and the physical old rows give
$L_j(Av)-L_{j+1}(v)/(j+1)=D_j\cdot Z(v)$ for the needed $j\le6$,
by integration by parts. The extra tests at order fourteen are
$$
  D_6\perp BP_3,\qquad N^T(Y^2 H)\perp BP_3,\qquad
  N^T(Y^3 H)\perp BP_3. \tag{1}
$$
They suffice. In detail:

- $G+HP_3$ kills $Z_8$ by $H\perp BP_7$ on $BP_4$, and by the low
  transpose reads and (1) on $NZ_7$.
- $G+HP_1$ kills $Z_9$: at $NZ_8$ the transpose lies in $G+HP_3$,
  and at $P_1NZ_7$ it uses at most $Y^2H$ before transpose.
- $G+H$ kills $Z_{10}$: the three pieces $NZ_9,P_1NZ_8,P_2NZ_7$
  only use the preceding spaces and (1) after padding and transpose.
- $G$ kills $Z_{11}$: every clock multiple of $G$ is proportional to
  $G$, and its transpose lies in $G+H$ which kills all smaller
  target grades. It also kills the pure $BP_7$ piece.

Thus $D_0,D_1=0$, $D_2\in G$, $D_3\in G+H$, $D_4\in G+HP_1$,
$D_5\in G+HP_3$, and (1) pay every $D_jZ_m$ when $m+j+1\le14$.
For sizes through six the primitive is already pure. The original
weighted induction on $L_j$ now reaches $m+j\le14$; two heavy
children of size seven first require order fifteen. This proves all
ordinary conditions, not just scalar order.

For necessity assume the actual method has order fourteen and
$\lambda,[Y^3]C\ne0$. The $D_6$ test on size seven gives the first
of (1) by the literal $Z_7$ rank. Apply the true $D_3$ test to
$Y^2Az$ for each size-seven input $z$; this is a linear combination
of rooted inputs of size at most ten. Its residual is
$Y^2 NZ(z)$ plus $BP_5$, killed separately by $D_3$. Since $YG=G$
and $N^TG$ already kills $BP_3$, the nonzero $\lambda$ pays the
second of (1). Apply the true $D_5$ test to $Az$ at size eight.
Its polynomial remainder lies in $BP_3$, separately killed.
In the transpose of $G+HC$ the terms of $C$ of degree at most two
are paid by the known reads and the second of (1). Its nonzero
cubic coefficient gives the third test.

## Exact chronological quotient

The three normalized high outputs in (1) vanish at reverse zero,
and at the first copy after subtracting the trapezoidal $(15/7)g$
from the degree-six scalar primitive. In particular their ordinary
ratio by $h$ at the repeated label uses its second copy only.
By the $H$ aggregate formula, orthogonality in (1) is equivalent to
each of these ratios times $U$ being a degree-five polynomial on the
ten proper labels. Indeed the degree-nine interpolant is first
paired with $P_3$ and the top four coefficients vanish successively.

Let $D_*,S_*,T_*$ be the degree-five interpolants of those three
ratios on the first six nonzero-$h$ sites. The highest numerators
for general $U=1+\mu Y$ are, respectively,
$$
 U D_*-\mu[Y^5]D_*\,L_6,\quad
 U S_*-\mu[Y^5]S_*\,L_6,\quad
 U T_*-\mu[Y^5]T_*\,L_6 ,
$$
where $L_6$ is the monic hull of the six early normalized proper
labels. Write $D_{\rm hi}$ for the first numerator and
$K_0,K_1,K_2,K_3$ for the target ratios of $\widehat A(Y^j h)$:
the low $Q,R$, then the other two high numerators divided by $U$.

Set $\kappa=-h_{\rm second}/(g_{\rm second}-g_{\rm first})$.
The early profile $h+\kappa g$ has a degree-six representative $p$
on the seven distinct early labels of hull $M=YL_6$. In particular
$p(1)$ is the actual pooled $h$, $p(0)=0$, and $Yg=g$. Divide
$Y^j p=M q_j+r_j$ with $\deg r_j\le6$, for $0\le j\le3$.
For $f=\sum f_k Y^k$ of degree at most six set
$\mathcal T f=\lambda f_3+P f_4+C f_5+(D_{\rm hi}/U) f_6$;
the required scalar read is $Jf+g\mathcal S f+h\mathcal T f$
with the indicated scalar $g$ coefficients. Define
$$
  \mathcal L_j=U(K_j+\kappa-\mathcal T r_j),\qquad
  B_j^0=(p\mathcal L_j-UJr_j)/M.
$$
The division is exact: on the early prefix, the physical inputs of
$Y^j h+\kappa g$ equal evaluations of $r_j$. At all singletons the
actual paid reads then give zero numerator. At the repeated label,
take the real weighted mean so all $g$ contributions cancel and
$p(1)$ is the proper mean. At zero both terms vanish.

For each appended proper normalized clock $t_i$ in chronological
order $i=1,2,3,4$ define
$$
 \eta_i=\frac{h(t_i)-p(t_i)}{M(t_i)},\quad
 E_i=(t_i^j\eta_i+q_j(t_i))_{j=0}^3,\quad
 V_i=\left(\frac{B_j^0(t_i)+\eta_i\mathcal L_j(t_i)}{U(t_i)}
     \right)_{j=0}^3 .
$$
The twelve-read row exists exactly if
$V_i\in\operatorname{span}(E_1,\ldots,E_i)$.
Indeed the first eight physical columns form an invertible matrix
for the first seven scalar inputs and $g$: seven distinct labels
give the scalar Vandermonde and $g$ separates the pair. Once the
taps on the later columns are assigned, the first eight taps
are therefore uniquely fixed by these input targets. The remaining
four inputs differ from their polynomial representatives by
$M(t_a)E_a$ at each available late column $a$. The remaining target
is exactly $M(t_i)V_i$. Hence this equivalence only divides nonzero
hull values and the fixed determinant. If the four $E_i$ are
independent, the successive rows impose exactly $3,2,1,0$ scalar
surpluses. Since the restore only changes the last physical reverse
row, it cannot repair a failed earlier gate. If the gates pass,
the restore preserves all three high reads: $D_6$, and the higher
transposes in (1), kill $\sigma$; scalar IBP or $H\perp BP_7$
pays the corresponding pairings against $F$.

There is a useful exact simplification of the affine numerator:
write $\mathcal L_j^{[0]},B_j^{[0]}$ for the functions at $\mu=0$ and
let $d_j=([Y^5]D_*)[Y^6]r_j-[Y^5]K_j^{[0]}$. Then
$\mathcal L_j=U\mathcal L_j^{[0]}+\mu L_6d_j$ and
$B_j^0=U B_j^{[0]}+\mu(p/Y)d_j$. Substitution gives
$$
       V_i=V_i^{[0]}+\frac{\mu h(t_i)}{t_i(1+\mu t_i)}\,d .
$$
Thus the first high row can be screened modulo the fixed direction
$d$ by two quadratic-in-$\eta_i$ cross-product equations before
recovering $\mu$ rationally. This avoids phantom small residuals
from numerical coalescence with an early label.

## Fixed rational checkpoint

Take $r=7/5,\ z=-3/10$ and the selected radical branches of the
source, with $w=-1/12$, $s=-7/100$, $U=1$, and Jacobi degree-six
coefficient $-50000$. The increasing roots are approximately
$-.3210940483,.1984680390,.4549643496,.6970216434,.8906827996,1.0551403761$.
Use roots 2,3,4,1 (one-based) for the four subsequent proper reverse
labels and roots 5,6 for the two old proper copies. The literal method
has 15 nonzero weights at 14 labels. The replay checks strict unpaid
quotient minors at reverse rows 9,10,11 (one-based). It chooses
the first $i+1$ of the ordered twelve features for its late row
solves, asserting only the nine lower reads globally. Its actual
order-fourteen tree defect
$$
     98 b^T[c^6\odot A(c^6)]-1
     =-8.96934349588437\ldots\cdot10^{-6}
$$
is strictly negative, proving exact order thirteen. Its scalar
order-fifteen bush also fails strictly, despite scalar order fourteen.
The six genuine high gates remain to be solved on a guarded real box.
