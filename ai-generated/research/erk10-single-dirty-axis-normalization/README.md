# One dirty clock reduces to a literal dirty axis without changing weights

**Scope.** Let a real strict fourteen-stage order-ten tableau have
$f_4=3$, $BF_3=0$, and a single actual dirty clock for $d=Ac-c^2/2$.
Then there are at most two actual dirty stages. If two, they are
physical 2 and 5; an exact rooted, strict triangular change gives
another order-ten tableau with literal $d=d_2 e_2$, the **same actual
weights**, $f_4=3$, and the same true leading adjoint $h$.
This is an existence reduction, not a claim that zero-weight rows
were deleted. In particular it requires no global four-pure-axis
obstruction.

For the real width-fourteen dispatch, at $z\ge4$ the
[visible cubic result](../erk10-global-real-cubic-invisibility/README.md)
gives $BF_3=0$. Rank four has its separate exclusions. The original
multiclock branch at $f_4=3$ is covered by the
[two-multiclock](../erk10-original-two-multiclocks/README.md),
[singleton leading](../erk10-original-multiclock-singleton-h/README.md)
and [four dirty axes](../erk10-original-multiclock-four-axes/README.md)
packets. These are entrance facts only; the proof below uses the
displayed hypotheses without invoking any of their conclusions again.

## The actual head and three clean outgoing labels

The [actual equality](../ERK10-FOURTEEN-STAGE-EQUALITY.md)
has $f_3=2$ and $F_4=F_3+CF_3$ at $f_4=3$ by the
outgoing gain if $F_3$ were invariant. The incoming gain
also forbids invariant $F_4$. If $d,d^2$ were independent,
they would be two same-clock eigenvectors in $F_4$.
An independent cubic $x$ in $F_3$ must lie outside that
plane (else $F_3$ would be invariant). Then $d,d^2,x$
would span $F_4$ and $Cx\in F_4$ would make $F_4$ invariant,
a contradiction. Hence $d=d_2 s$ where $s$ is the literal
indicator of the dirty stages at $\theta=c_2\ne0$.

Let $r=As$. It is not a multiple of $s$: strict nilpotence
would make $As=0$ in that event. Then the space $Ks$ would
be invariant under $A,C$ and the polynomial partial inverse
$C^\dagger$ (invert each nonzero numerical clock and leave
zero unchanged). From $Ac=Cc/2$ modulo $Ks$, one gets
$c=2C^\dagger Ac$ there. Strict nilpotence of the actual
diagonal-times-strict matrix forces $c\in Ks$, contradicting
ordinary quadrature because all dirty weights are zero.
Thus
\[
 F_3=Ks+Kr,\quad F_4=Ks+r\mathcal P_1,\quad
 U=F_4+CF_4=Ks+r\mathcal P_2 .
\]
The literal original
[rank-three head and its fifth contact](../erk10-two-invisible-quartic-kernel/README.md#the-physical-head-forces-a-third-label)
need these dynamics of the uniform indicator, actual strictness
and the absence of a duplicate physical row, not the number
of other ghost weights. They give physical 3 and 4 clean,
$t=c_3\ne0$, $p=c_4=c_5=2t$, $r_3 r_4 A_{54}\ne0$.
For $Z=A(C-t)r$, one has $Z_4=0$, $Z_5\ne0$ even if row 5
itself is dirty. The elementary contact follows also at
a same-clock dirty 5 by the
[literal fifth proof](../ERK10-ZERO-INJECTIVE-INTERNAL-EXCLUSION.md#3-genuine-fifth-contact-and-use-of-the-pure-ghost-direction).

There is a third *clean* outgoing mark beyond $t,p$. Since
all true live sites are clean, the ordinary precision-nine
hull guarantees a clean stage outside $\{0,t,p\}$.
Take the first such clean stage. The genuine grade-three
input $P(c)-P(\theta)s$, $P=X(X-t)(X-p)$, vanishes at
every prior dirty stage and at every prior clean stage.
Its advance there is zero but its nominal value is
$JP(X)=X^2(X-p)^2/4\ne0$. The grade-four error on a clean
row is an affine multiple of $r_i$, so its $r_i$ is nonzero.
Consequently $U$ has dimension four, and the literal
difference of reads at 4 and 5 shows $Z\notin U$:
on those rows any element of $U$ with zero $s$ coefficient
and zero reading at 4 has zero at 5. More explicitly the
$s$ coefficient of a putative relation $Z=as+rQ_2$
vanishes at old2 (both $Z_2,r_2=0$). Thus $F_5=U+KZ$.

## Each actual dirty axis is pure at grade five

The row $h\circ d$ kills $E_5$ by the genuine product
through grade seven. It is supported entirely on one
clock and on ghosts. By
[full-row rigidity](../erk10-full-row-clock-rigidity/README.md),
it cannot be nonzero: the only possible clock eigenline
is $Kh$, which has a nonzero *live* reading at 13.
Thus $h$ vanishes at every actual dirty stage.

For multiclock $h$, this makes the full $V_3=h\mathcal P_2$
vanish there too. For singleton $h$, put $v=hA$ so that
$V_3=\langle h,v,Cv\rangle$. Consider
$g=e_{14}-30b_{14}H(c)\in F_5$, $H=XL_4$.
If $g\in U$, then $U$ vanishes at every true live
by $BF_3=0$ and its clock copies. The terminal model
gives $b_{14}=1/30$ and all true live labels are
Lobatto. The
[singleton projective head](../erk10-singleton-projective-head/README.md)
is impossible there: any added ordinary base from
same-clock shearing is at the genuinely live carrier
clock, and the remaining nonzero ordinary labels include
at least three distinct Lobatto marks, with no doubling.
Therefore $F_5=U+K g$.

The actual row $w=v\circ s$ annihilates $E_4$ because
$v$ kills $E_6$ and $s$ costs grade two. On its one
dirty clock, $w{\bf 1}=wr=0$ imply it kills all
nominal powers, $s$, the clock multiples $r\mathcal P_2$,
and $g$ (constant on its support). Thus $w$ kills
the whole $E_5$ and belongs to $V_3$. It is a
ghost-only eigenrow if nonzero, impossible as above.
So $v$ vanishes at each actual dirty stage as well.
This proves the needed individual $V_3$ vanishing in
both leading-row cases, without identifying a pooled
ghost covector with its literal coordinates.

Hence each dirty $e_i$ belongs to $E_5$ and separately
to $F_5$: its model has origin zero and five vanishing
scalar ordinary moments, forcing zero by the anchored
quartic Gram. Let $D$ be their full actual coordinate
space. $D\cap U=Ks$ since an element of $U$ in $D$
has its $r$ polynomial factor zero at the three
distinct clean outgoing marks. The injection
$D/(D\cap U)\hookrightarrow F_5/U$ shows at most two
dirty physicals. If two, one is 2, the other $j$ is
not 3 or 4, and $F_5=D+r\mathcal P_2$.
If $j>5$, the actual $Z$ reads at 4 and 5 at the
same numerical $p$ would be an identical polynomial
factor times $r$; its zero at 4 forces zero at 5.
Thus $j=5$, and $c_2=c_4=c_5=p$.

## The rooted shear preserves this class, not just its linear tests

Let $T$ be identity except $(Tx)_5=x_4+x_5-x_2$.
It is unit lower triangular, preserves 1 and every
polynomial clock vector, and commutes with the clock.
$Te_5=e_5$ and $Ts=e_2$. Set $A'=TAT^{-1}$,
$b'=bT^{-1}=b$ since $b_5=0$.
The matrix remains strict and has exactly the same
clock vector. The genuine rooted argument is the
[order-preserving 2/4/5 shear](../erk10-two-dirty-fifth-transfer/README.md#genuine-root-preserving-transformation-including-the-grade-four-square),
which here uses the now-established actual $e_5\in F_5$
and no limitation on other ordinary zero weights.

In detail, live weights match every transported rooted
pair $(Tx,P)$ whenever they matched the original $(x,P)$.
Unary advance intertwines. For a product of two
transported numerical inputs, any nonintertwining
part is literally supported on e5. Through total grade
four it vanishes: a factor of grade at most one is a
nominal clock polynomial; the sole remaining split is
$2+2$, where each input is a quadratic polynomial
plus a multiple of $s$, and $T(s^2)=(Ts)^2$.
At total grade at least five the supported error
belongs to the transported pure room by $Te_5=e_5\in TF_5$.
Induction on the actual rooted grammar therefore
transports all normal form pairs through grade nine
with their real model. Through grade four the pairs
intertwine term by term, so $F_4'=TF_4$ and $f_4=3$
is preserved, as is the hidden pure cubic/quartic
condition. Thus $d'=d_2 e_2$ while the weights stay
identical. Also $h'=hT^{-1}=h$: $T$ commutes with
$Y$, and $h_5=0$ at the original dirty coordinate.
So even the singleton/multiclock classification is retained.

DirtyAxisShear.lean checks the three-coordinate polynomial
identity for the genuine $2+2$ case and the elementary
shear inverse. The full rooted transport and actual rank
reductions are given as mathematics, not a Lean main theorem.
