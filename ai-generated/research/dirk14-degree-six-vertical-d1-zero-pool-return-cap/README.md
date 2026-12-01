# A zero-mass physical pair cannot return in the diffuse-H vertical-D1 branch

Keep the one-repeat, disjoint degree-six real order-fourteen fold and the actual old kernel/coprimality guards of the [diffuse-$H$ guard recovery](../dirk14-degree-six-vertical-d1-diffuse-h-guards/README.md). Here $G=D_1$ is nonzero pure vertical, $\bar H=\overline{D_2}\ne0$, and the pair at label $y$ has **zero pooled scalar weight**, with both physical weights live. The guard proof supplies true $D_0=0$, the first physical row at the pair, live $h=H/w$ at every distinct exterior singleton, and **different actual $h$ profiles** on the two $y$ rows by the original independent ten-column rank $P_5+hP_2+\mathbb Rg$. The two physical $g=G/w$ values there are equal and nonzero. This is not a proof for the pure-vertical $H$ branch or a width-twenty lower bound.

The pair cannot be immediate by the guard proof. Scale $y$ to $1$. Before the later copy, the actual $\mathcal A g=s g+d h$ fixes the *only* available $y$ tap on every exterior to $\kappa h$, with $\kappa=d/g_1=3/((r-1)(r-3))$ after the first exterior $r$. The first and second exterior heights are those in the [actual two-exterior proof](../dirk14-degree-six-vertical-d1-two-exterior-return-cap/README.md); in particular the actual second exterior $z$ has the original live guard $3z\ne r$. No numerical pooled weight at $y$ is ever used to derive these formulas.

## A return after one or two exteriors is impossible

If a return follows just $r$, its true $X^2$ surplus difference is $(r+1)\Delta g$, by the literal scalar taps on only $1,r$. Since $\Delta g=0$ at the zero-mass pair, that would give $\Delta h=0$, contrary to the already proven difference.

After exactly two exterior clocks $r,z$ compare the outputs at the two actual $y$ rows on $P=(X-r)(X-z)$. At either row every actual $r,z$ donor value vanishes. If $a$ denotes the row's total tap on **its available $y$ copies**, the scalar output is $a P(1)$. The difference of the two true scalar formulas is $\Delta h$ because the clock, normalized $g$ and scalar primitive are the same, while $[X^2]P=1$. The two actual $g$ marks on exactly the same donor histories yield $g_1\Delta a=d\Delta h$. Thus live $\Delta h$ forces
\[
                 \kappa(1-r)(1-z)=1 .
\]
This is $3z=r$, the already excluded original pre-return scalar pole. This proof uses both original rows separately, not an effective ratio at a zero scalar weight.

## Return after three exteriors: force two exact scalar coefficients to vanish

The [three-exterior before-return calculation](../dirk14-degree-six-vertical-d1-three-exterior-return-cap/README.md) uses only the earlier physical first copy. Its actual third exterior $w$ is fixed there with its real polar and zero cases; the prior comparison forces no fourth separated outside label of live height. Neither of those before-return calculations uses the *future* pair mass or a virtual return, so there are at most three exterior clocks before the actual return in this zero-mass case as well.

Use the exact calibrated outside polynomials $V,W=(X-r)(X-z)(X-w),F,U,R$ from that proof. The outside scalar map $K$ is the actual original $h$ coefficient **minus** the removed $y$ tap:
$K(P)=K_H(P)-\kappa P(1)$, also on $P_4$ by the genuine degree-four scalar law. Recall $U=K(W)$ is affine, $JW+V U=WR$, and the exact $E=FR-kU$ has only roots $0,w$, not $1$.

On the two actual $y$ histories, the inputs $W,XW$ vanish at every exterior donor and have the fixed values $W(1),W(1)$ at each $y$ copy. Their true output differences are again \(\Delta h K_H(P)(1)\), since $\Delta g=0$. The original $g$ outputs give $\Delta a=\kappa\Delta h$ as above. Consequently
\[
                             K(W)(1)=K(XW)(1)=0.
\]
These are tests of the literal scalar numerator and its actual pad; no slope in measured height has been assumed.

Put $K_1=K(XW)-XU$, and let $B_\star,M$ be the quadratic marked difference and affine quotient from $b_0+V B_\star=WM$, $b_0=-J^2 V$. With $\rho=[X]R=1/4$ from the monic cubic $W$ and $VU$ of degree at most three, integration by parts in $JW+V U=WR$ gives
\[
         (1+\rho)J^2W=R JW-U JV-[X]U\,b_0.
\]
At each of the three actual exterior rows, the genuine scalar difference $XW-X_iW$ is zero on the outside donors. It gives $K_1=J^2W/V$ there. Substituting the three original quotients proves the following polynomial identity because both sides are quadratic and these three heights are live:
\[
                   (1+\rho)K_1=U(F-R)+[X]U\,B_\star .
\]
If $U$ were identically zero, $JW=WR$ and $W(0)\ne0$ give $R(0)=0$. Differentiating at zero would give $W(0)=W(0)/4$, impossible. Thus the actual affine $U$ is not identically zero. Since $U(1)=K_1(1)=0$, its slope is live and the identity forces $B_\star(1)=0$. The original undivided marked identity $(1-[X]F)B_\star=F^2-kU$ then gives $F(1)=0$ without dividing by the slope. This forces $E(1)=0$, contradicted by the exact before-return collision polynomial. Hence there is no zero-mass return after three exteriors.

Together these exhaust the actual possible zero-mass timings **in the diffuse-$H$ branch**. With nonzero pair mass the previously scoped [all-return ledger](../dirk14-degree-six-vertical-d1-three-exterior-return-cap/README.md) applies because its true live-height and $D_0=0$ guards were recovered. This does not cover purely vertical $H$, extra repeats, $D_1=0$ or any general width-twenty claim.

## Replay

With Python and SymPy:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The finite exact arithmetic checks the actual two-exterior pole equation and the low-degree quotient substitutions; the guard and real chronological arguments are above.
