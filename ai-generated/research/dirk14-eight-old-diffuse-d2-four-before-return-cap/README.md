# Restored diffuse D2 cannot return to origin after exactly four proper clocks

This is an exact order-fourteen exclusion in the real
[restored eight-old/twelve-live-late frame](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md).
Keep its two distinct proper old overlaps, no late row at
the old endpoint $X=1$, all late weights individually live,
and true $D_0=D_1=0$. Take true $H=D_2$ with nonzero pooled
off projection and an off repeat. As in the
[after-three cap](../dirk14-eight-old-diffuse-d2-three-before-return-cap/README.md),
there is exactly one repeat, a live return to the first
reverse origin. Here exactly four distinct nonzero clocks
precede that return. Their order is physical reverse
chronology, not assumed to be increasing in value.
Either old overlap may occur anywhere. Later returns and
repeat-free diffuse cases are separate.

Use $h=H/w$ and the actual weighted reverse matrix.
The restored rank-four theorem and nine supporting off
sites give $W_{8+j}=HP_{3-j}$ for $0\le j\le3$.
Consequently the true scalar and marked reads are

$$
 \widehat A X^j=X^{j+1}/(j+1)+h T_j(X)\ (0\le j\le5),
 \qquad \widehat A(X^j h)=h R_j(X)\ (0\le j\le2),
$$

with $T_0=T_1=0,\ T_2=1,\ \deg T_j\le j-2$ for
$j\ge3$ and $\deg R_j\le j+1$. In particular the first
four proper heights are all live. Otherwise, for a first
zero at the $k$th proper clock, the first $k-1$ actual
marked reads, with $k-1\le3$, kill all earlier proper
taps by Vandermonde on their live heights. Only the
first origin and self remain; $D_0=D_1=0$ then give
the trapezoid, whose true height is $X^3/6\ne0$.
The origin return itself has live height $\chi$
because its pooled defect is live and the first
origin has zero height. These are the only liveness
premises needed on the pre-return rows.

## Origin transfer

Let $u_1,u_2,u_3,v$ be the four proper clocks. Put
$P_4(t)=\prod_{u\in\{u_1,u_2,u_3,v\}}(t-u)$ and
$C=tP_4$. Let $L\in tP_3$ interpolate the five original
heights, and set $\gamma=[t^4]L$. For $p\in P_4$
write $Jp(x)=\int_0^x p(t)\,dt$ and
$K_4(p)(x)=\sum_{j=2}^4 T_j(x)[t^j]p$.
All polynomial degree classes here mean degree at most
the subscript; the monic hull $P_4(t)$ is displayed as a
polynomial. The genuine first mark on the five original
rows gives divisibility

$$
 JL+LF=(k+d\gamma t)C,\qquad
 F=K_4(L)-R_0=f+gt+dt^2.
$$

The quotient is affine by degree and its linear
coefficient is read from degree six.
Reduce the two actual marked inputs to
$L_1=tL-\gamma C$ and $L_2=t L_1-\beta C$,
$\beta=[t^4]L_1$. They equal $Xh$ and $X^2h$ on
all original donors and on either physical origin copy.
Likewise $t^5-C$ represents the scalar fifth-power
input. Thus the actual reads give

$$
 JC(u)=L(u)G(u),\quad
 JL_1(u)=L(u)M_1(u),\quad
 JL_2(u)=L(u)M_2(u)
$$

at the four proper sites, with
$G=K_4(t^5-C)-T_5$, $M_i=R_i-K_4(L_i)$.
Their degree bounds are $3,2,3$. The true return row
acts on $P_4$ as $\chi K_4$ at zero; the same actual
reads give $G(0)=M_1(0)=M_2(0)=0$.

Integration by parts $J(tL)=t JL-J(JL)$, using the
first-mark quotient and the two marked remainders,
gives the polynomial identity

$$
 (1-g)JL_1-d JL_2
  =(t+f)JL-[k+(1-g)\gamma-d\beta] JC .
$$

The coefficient of $J(tC)$ cancels because the
first-mark quotient has slope $d\gamma$.
Divide at the four live $L(u)$: the resulting
polynomial
$(1-g)M_1-dM_2+(t+f)F+[k+(1-g)\gamma-d\beta]G$
has degree at most three and four distinct roots.
Its value at zero is $f^2$. Thus $f=0$ without
dividing by $1-g$ or $d$. Comparing degree one in
$JL+LF$ now yields $k=0$ since $C'(0)\ne0$.

## Nonmonomial case: two quotient ranks

If $d\gamma\ne0$, write $L=\gamma t A$ with monic
$A=t^3+p t^2+q t+s$. Define
$\mathcal E_n(\sum a_i t^i)=\sum a_i t^i/(i+n)$,
$U_0=\mathcal E_2 A$, $U_1=\mathcal E_3 A$ and
$W=\mathcal E_2 U_0$.
The first mark gives $dP_4=U_0+A(g+dt)$.
In particular $s\ne0$, since $P_4(0)\ne0$.

Let $V_0=\mathcal E_2 P_4$. The polynomial
$JC-LG$ is divisible by $C$, of degree at most seven,
and has no linear term since $G(0)=0$. Its quotient
by $C$ is therefore $t(a+bt)$ for some scalars.
Dividing the identity by $t^2$ and reducing modulo
$A$ shows $V_0$ is in the span of $P_4,tP_4$ there.
Similarly $JL_1-LM_1$ is divisible by $C$, of degree
at most six with no linear term, so its quotient is
a multiple of $t$. After dividing by $t^2$ this
shows $tU_1-V_0$ belongs to the span of $P_4$ modulo
$A$. Finally $dV_0=W+gU_0+dtU_1$ and
$dP_4\equiv U_0\bmod A$. Thus both $tU_1$ and $W$
lie in the span of $U_0,tU_0$ modulo $A$.

The two determinants of the three remainder
coefficients, in basis $1,t,t^2$, are exactly

$$
 \begin{aligned}
  \det[U_0,tU_0,tU_1]&=-s(9p^2s-pq^2-18qs)/21600,\\
  \det[U_0,tU_0,W]&=-s(25p^2q+162ps-128q^2)/144000.
 \end{aligned}
$$

No independent-rank assumption is used. Call the
parenthesized expressions $F_*,G_*$. If $p=0$,
$F_*=0$ and $s\ne0$ force $q=0$, with any nonzero
$s$. If $p\ne0$, $q=0$ is impossible by $F_*=0$.
Then
$162p F_*-(9p^2-18q)G_*=-9q(5p^2-16q)^2$
gives $q=5p^2/16$, and $G_*=0$ yields
$s=25p^3/864$. These are all guarded common zeros.
They give respectively $A=t^3+s$ or
$A=(t+p/6)(t+5p/12)^2$.
A nonzero real clock rescaling makes $s=1$ in
the first case or $p=1$ in the second (use the real
cube root of $s$, or $p$). Heights and reverse
rows rescale by the third and first powers as usual,
so the liveness and all true reads are unchanged.

## Original first-three scalar actions rule out both shapes

Let $P_3=P_4/(t-v)$ and $C_4=tP_3$, the hull
of origin and the first three proper donors.
At those three rows the true action of $C_4$ is
zero. Since $d=[t^2](K_4(L)-R_0)=
\gamma[t^2]T_4$ and $C_4$ is monic of degree four,
$\gamma K_4(C_4)=dt^2+\ell$ with $\ell\in P_1$.
Thus, after removing the nonzero clock at each
of these three sites,

$$
 t\mathcal E_2(P_3)+A(dt^2+\ell)\equiv0\pmod{P_3}.
$$

Here $A(v)\ne0$ by the fourth live height.
Put $c=U_0(v)/A(v)$ and
$B=(U_0-cA)/(t-v)\in P_2$. The exact fourth
clock relation gives $g=-dv-c$ and $P_3=A+B/d$.
Using $B\equiv-dA$ and $U_0=c A+(t-v)B$
in the previous congruence shows

$$
         t\mathcal E_2(B)\equiv B((c+dv)t+\ell)
                              \pmod{P_3}.
$$

Clear by $b=A(v)B$; the cubic modulus is a
nonzero multiple $C_* = dA(v)A+b$ of $P_3$.
For $A=t^3+1$ the necessary remainder determinant
of $b,tb,t\mathcal E_2(b)$ modulo $C_*$ is
$9v^2 A(v)/2000$, strictly nonzero under the
already earned guards. For
$A=(t+1/6)(t+5/12)^2$ the exact cubic is

$$
 C_*=\frac{(12t+5)^2(12v+5)^2
       (180dtv+30dt+30dv+5d-9)}{3732480}.
$$

Its leading coefficient is $d A(v)\ne0$ but
it has a multiple root, impossible for the actual
three distinct clocks. This exhausts the nonmonomial
case without dividing by a new candidate pivot.

## Monomial cases

If $d\gamma=0$ then $d=0$: when $\gamma=0$,
$K_4(L)$ is already affine. Thus $JL=-gtL$,
which forces a single monomial $L=\lambda t^m$
with $1\le m\le4$ and $\lambda\ne0$.
For $m\le3$, the original $Xh,X^2h$ reads
and the scalar actions through degree five
give the identical propagation as in the
[after-three proof](../dirk14-eight-old-diffuse-d2-three-before-return-cap/README.md):
a first nonzero later deviation would give two
different diagonal taps. The origin height is
removed by the actual $X B^2$ moment. The
positive integral of $X^{m+1}B^2$ on $[0,1]$
contradicts $H\perp BP_7$ and the original
degree-13 scalar rule, whatever the signed masses.

For $m=4$, the true first marked read on the four
original proper rows is
$R_0=t/5+\lambda T_4$, and the second is
$R_1=t^2/6+\lambda T_5$. These identities follow
by applying the genuine scalar fourth and fifth
actions to the literal marked inputs; their degree
bounds and four distinct live contacts make them
polynomial identities. Thus $T_4$ is affine and
$T_5$ is at most quadratic. By the scalar hull
tests, $J(tP_3)(u)/u^4$ on the first three
clock roots of $P_3$ must be affine, and
$J(tP_4)(u)/u^4$ on all four clock roots of $P_4$
must be at most quadratic. Explicit reduction of
inverse powers on these nonzero sites gives their
respective leading interpolation coefficients

$$
 -e_2(u_1,u_2,u_3)/(6e_3(u_1,u_2,u_3)),\qquad
 -e_3(u_1,u_2,u_3,v)/(6e_4(u_1,u_2,u_3,v)),
$$

where $e_j$ are elementary symmetric sums.
Both must vanish. But
$e_3(u_1,u_2,u_3,v)=u_1u_2u_3+v e_2(u_1,u_2,u_3)$
would then equal $u_1u_2u_3\ne0$. This closes
the final case.

## Replay

Run python3 -B replay.py with SymPy, compare
expected.txt and run sha256sum -c SHA256SUMS.
The exact replay checks every factored quotient
determinant, congruence and monomial hull factor.
The argument above supplies the chronological
and real positivity implications.
