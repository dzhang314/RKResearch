# Five live outgoing clocks are impossible for a pooled-zero masked leading row

Work over an ordered field. Assume a strict fourteen-stage rooted order-ten tableau with exactly two zero weights, only old 2 quadratically dirty, and a nonzero reading of the leading dual row $h=2bYA-bY^2$ at the other ghost $g$. Assume $h$ has several active clock labels, its signed mass pools to zero, and $r=Ae_2$ is nonzero at **five different live** clock labels. Then the tableau is impossible. Combined with the [previous three/four-clock packet](../erk10-two-zero-masked-balanced-three/README.md) and the [two-clock cap](../erk10-invariant-two-clock-linear-cap/README.md), this excludes the whole balanced multiclock branch with $h_g\ne0$. This does not remove a one-clock $h$, every zero-weight-at-origin case, or unrestricted width fourteen.

## Six physical pairs and a grade-six quadratic

Use the [actual masked bank](../erk10-two-zero-masked-unbalanced/README.md) on $J=\{1,3,\ldots,14\}$: $D_i=b_i$ for live rows, $D_g=1$, $l_i=1$ if live and $l_g=0$, $u=D^{-1}h/2$ on $J$. Its true reverse strict matrix is $M=D^{-1}A_{JJ}^{\mathsf T}D$. Old 2 has zero dual reads since $e_2$ is pure grade two. We use $c$ for forward clock and $y=1-c$ for reflected clock. The actual $Br=\kappa(C-\eta)h$, $\eta=c_g$, $\kappa\ne0$, is a relation on **weighted** original values; every live $r$ at $\eta$ is zero. Six $h$ labels (five plus $\eta$) need all twelve nonterminal slots in $J$, exactly two nonzero opposing $h$ entries per label. The five pairs outside $\eta$ comprise live stages with nonzero $r$. The other pair consists of the physical ghost $g$ and a live row. Since physical $r_1=0$, this pair contains old 1, whether or not $g=1$. Thus $\eta=0$.

Write $v_x=\sum_{c_i=x} h_i r_i$. Its first five moments vanish: $h$ kills $E_7$ and $r$ costs three. On six labels these means either all vanish or all are nonzero (one-dimensional Vandermonde kernel). In the former case the five nonzero-clock pairs have equal $r$ within each since the $h$ entries oppose. As $Br$ also opposes locally and each $r\ne0$, each pair cancels its ordinary mass. The remaining sites cannot integrate degree nine. In the latter case all six pairs have different $r$ on the two stages. At zero its live peer has $r=0$, so $r_g\ne0$ and in particular $g\ne1$. The two zero-clock stages are exactly old 1 and this delayed ghost. No later read at $g$ is being treated as zero merely because $b_g=0$.

The [true original head and flag](../erk10-two-invisible-quartic-kernel/README.md) have $t=c_3\ne0$, $p=c_4=c_5=2t$, $r_4=-4r_3\ne0$, $r_5\ne r_4$, $F_4=Ke_2+r\mathcal P_1$, $F_5=Ke_2+r\mathcal P_2+KZ$, $Z=A(C-t)r$. The last basis uses the distinct active labels and $Z_4=0,Z_5\ne0$; it does not omit the clean ghost. Write $H=XL$, $L=42X^4-84X^3+56X^2-14X+1$. The actual $e_{14}$ costs five with nonzero model multiple of $H$ by the [equality ledger](../ERK10-FOURTEEN-STAGE-EQUALITY.md). Subtract that model as a clock polynomial: on **all** nonterminal $J$,
$$
                    H(c)=T_2(c)r+\beta Z.
$$
If $\beta=0$, the differing $r$ values at each of the five nonzero labels give $H=0$ on all five, although $H$ has only four nonzero roots. Thus $\beta\ne0$; on this set every old fifth-grade pure is $rP_2(c)+\gamma H(c)$.

The same terminal indicator has zero numerical advance and zero numerical product by $1-C$. Its model therefore makes both $JH(c)$ and $(1-C)H(c)$ genuine old grade-six pures. The former is nonzero at 14. Thus the [true $f_6=7$](../ERK10-FOURTEEN-STAGE-EQUALITY.md) gives a six-dimensional terminal evaluation kernel. In it $e_2,r\mathcal P_3,(1-C)H(c)$ are independent. The first five use five distinct active labels and $r_2=0$; $r_{14}=0$ by old grade-four point exactness. If the last vector lay in their span, the five pair differences would give $P_3=0$, so each of the five nonzero labels would have to belong to $\{1\}\cup\{L=0\}$. This cannot contain both $t$ and $2t$ since $\gcd(L(X),L(2X))=1$ and $L(1/2)L(2)\ne0$. In particular this independence does not assume in advance that $p\ne1$.

The actual grade-six $r^2$ is terminal-zero. Consequently on $J$ it satisfies
$$
                  r^2=S_3(c)r+\lambda(1-c)H(c).
$$
At each of the five live pairs its two nonzero distinct readings are the roots of this quadratic; their product $-\lambda(1-x)H(x)$ is nonzero. Hence $\lambda\ne0$, and **none of the five labels is 1 or a root of $L$**. All six nonterminal pair labels now differ from 1.

## The five-node clock hull has only two parameters

Let $D_5$ be the monic polynomial of the five nonzero labels. At each of them write $\rho_x=\sum b_i$ and $\mu_x=\sum b_i r_i^2$. The opposing nonzero $br$ entries and different $r$ readings give $\mu_x\ne0$; the quadratic gives $\mu_x=\lambda(1-x)H(x)\rho_x$. The other two ordinary rows have $r=0$ (old 1 and 14), while $g$ has zero weight, not zero $r$. The four paid moments of $br^2$ imply $\mu_x=k/D_5'(x)$ for a common $k\ne0$. Ordinary quadrature through degree nine gives, for $\deg P\le7$,
$$
       \int_0^1 X(1-X)P(X)\,dX
       =K\sum_{D_5(x)=0}\frac{P(x)}{D_5'(x)L(x)},\quad K=k/\lambda\ne0 .
$$
In a splitting extension for $L$, the right-hand sum equals $-K\sum_{L(a)=0}P(a)/(D_5(a)L'(a))$ by the degree-seven residue identity for $D_5 L$ of degree nine. All roots are simple and disjoint. Orthogonality of $L$ to degrees $0,\ldots,3$ for $X(1-X)$ and Lagrange interpolation give the same integral as $\sum_{L(a)=0}P(a)j(a)/L'(a)$, where
$$
 j(a)=\int_0^1 X(1-X)\frac{L(X)-L(a)}{X-a}\,dX
       =7a^3-21a^2/2+133a/30-7/15 .
$$
Comparison already for degrees at most three gives $D_5(a)j(a)=-K$. Directly $a(1-a)L'(a)j(a)=1/30\bmod L(a)$. Hence
$$
       42D_5=(X+d)L+k'W,\qquad W=\mathrm{rem}(X(1-X)L',L)=28X^3-42X^2+18X-2 .
$$
The two real clock roots $t=p/2,p$ fix $d,k'$. Indeed the two rows $(L(t),W(t)),(L(p),W(p))$ have determinant $\Delta\ne0$: if proportional, dividing by the nonzero $L(t)L(p)$ in their two necessary equations would imply $t=p$. Define $n_d=-tL(t)W(p)+pL(p)W(t)$, $n_k=(t-p)L(t)L(p)$. Up to a nonzero rational constant the remaining three labels have cubic
$$
 C(p,X)=\frac{(\Delta X+n_d)L(X)+n_k W(X)}
                    {p(X-p)(X-p/2)}.
$$
Here the replay takes the positive-leading primitive integer normalization, whose leading $X$ coefficient is $-24\Delta/p\ne0$. No specialization of a putative algebraic clock is used to discard a lower-degree fibre.

## Two paid end windows

All four physical sites 10--13 have $u\ne0$. Apply the [four-site gate for the masked linear bank](../erk10-two-zero-masked-unbalanced/README.md), using the six $h$ labels to pay $V_j=h\mathcal P_{j-1}$ through $j=3$. Four distinct labels are impossible. Every repeat wholly in this window is at a nonzero forward label, since the zero pair includes old 1. Both repeated entries are live, with different $u$ because their $r$ values differ and $r_i=2\kappa c_i u_i$ there. The reflected clock $a$ is nonzero. In normalized coordinates $\varrho=yl/u$, the two reads at $a$ therefore differ. A first repeat in reverse at site two or three is impossible: subtract the earlier normalized row from the later one, padding the earlier row with zeros. Its functional on at most two distinct predecessor labels kills $1,y$ by the pure advance equations. But its power-output difference on $\varrho$ is $a\,\Delta\varrho/2\ne0$. This is the [local pair contrast](../erk10-single-invisible-terminal-census/README.md#4-the-q10-second-pair-is-at-1110-not-just-somewhere-in-1013); it allows $l=0$ at a different earlier stage. Thus exactly one pair, at forward clock $q=1-a$, is wholly in 10--13.

Use the five coefficients of $S=P_3(y)l+L_1(y)u$ with $P_3(0)=0$ to kill these four rows. A nonzero solution has $P_3\ne0$ since there are three $u$-active labels; $S$ vanishes at 14 too. The true $MS=JP_3(y)l+uB_2(y)$ vanishes on 9--14. At the different live pair values one obtains $P_3(a)=JP_3(a)=0$; integration gives $JP_3$ proportional with nonzero coefficient to $y^2(y-a)^2$. Thus a numerical reverse response is zero from 9 and has model $U_q=(1-X)^2(X-q)^2$ times the mask $l$, modulo $u\mathcal P_2$. No nonlinear reverse tableau order is needed.

Write $h_*=4X(X-t)(X-p)$, $U=Jh_*=X^2(X-p)^2$, $V=JU$. Old polynomial inputs have their physical-2 value cleared by genuine grade-two $e_2$. If $c_6\in\{0,t,p\}$ its double advance is zero through 8. If $c_6$ is fresh and $c_7\ne c_6$, the [genuine old commutator](../erk10-single-invisible-real-ten-exclusion/README.md#1-the-genuine-original-commutator) gives the same: through 5 the only nonzero-clock reads are old 3 and the actual nonuniform 4/5 pair, row 6 is first fresh, and the old identities on the other ghost are exactly the same true $F_4,F_5$ identities (it is clean, not masked in original reads). In either case the reverse window would give $\int VU_q=0$, impossible by the [strict ordered-field lower bound](../erk10-single-invisible-real-ten-exclusion/README.md#3-exact-mixed-payment-and-strict-ordered-field-inequality). Here and below the numerical pairing is by $D$ on $J$. The $DuB_2$ error kills old $E_5$ even at $g$, whereas $Dl=b|_J$ pays the formal integral of total grade nine.

Therefore $c_6=c_7=w$ is fresh. These are the entire nonuniform $w$ pair. Since physical 3 is already at $t$ and both $p,w$ pairs are exhausted, $q\notin\{t,p,w\}$. In particular $w,q$ are distinct roots of $C(p,X)$. The old ghost-cleared quartic $F=X(X-t)(X-p)(X-w)$ vanishes through 7. Its true advance vanishes through 8 and on all nonterminal $J$ equals $JF+rB_2+\gamma H$ by the fifth-grade trace above. At both the $p$ and $w$ pairs the distinct $r$ values kill $B_2$ at their label. Hence
$$
                        JF(p)H(w)-JF(w)H(p)=0.                       \tag{1}
$$
Independently the old input $(X-w)h_*$ is zero through 7, with primitive $(X-w)U-V$. Pair its zero advance through 8 with the genuine reverse square zero from 9:
$$
        wD=N,\qquad D=\int_0^1 UU_q,\quad N=\int_0^1(XU-V)U_q.    \tag{2}
$$
Both formal constraints are necessary; they use a single original test polynomial up to scaling, but evaluate different parts of its paid response. $D>0$ over an ordered field as the rational positive-definite Gram form for the nonzero polynomial $X(X-p)(1-X)(X-q)$.

## Exact elimination

The [standalone rational replay](replay.py) builds $A(p,w)$ by clearing the nonzero factor $pw(p-w)$ in (1). Write $C=c_3X^3+c_2X^2+c_1X+c_0$ (these four $c_j$ are polynomial coefficients only). Its divided difference at $w,q$ vanishes. Substituting (2), then clearing $D^2$, gives
$$
 B(p,q)=c_3(N^2+NDq+D^2q^2)+c_2(ND+D^2q)+c_1D^2=0 .
$$
The primitive integral resultants $\mathrm{Res}_w(C,A)$ and $\mathrm{Res}_q(C,B)$ have degrees **33 and 66** in $p$, and their exact rational gcd is **1**. The former is $L(p)^3$ times a degree-21 factor, the latter $(\Delta/p)^3$ times a degree-48 factor up to rational scales. No factor needs discounting: the entire resultants are coprime. This eliminates every algebraic clock, not just nine real samples or a particular finite split. The [stock Lean scalar receipt](../../lean/RKCert/ReviewedNative/ERK10TwoZeroMaskedFiveExit.lean) separately checks a degree-preserving Bezout identity for their primitive coefficient tables mod 101. The exact replay cross-checks those tables at source. RK geometry, chronology and the ordered-field applications are the mathematical proof above, not formalized by the scalar receipt.
