# Original multiclock dirt with a singleton leading adjoint

**Scope.** Take an actual strict real fourteen-stage order-ten tableau
with $f_4=3$, $BF_4=0$, a multiclock quadratic defect $d$, and a
one-clock true leading row $h=2bYA-bY^2$. This chart is impossible
unless **four distinct actual dirty axes are individually in $F_5$**.
The four-axis residual is separate; no step assumes it is excluded.

Use the [width-fourteen equality ledger](../ERK10-FOURTEEN-STAGE-EQUALITY.md)
and [full-row rigidity](../erk10-full-row-clock-rigidity/README.md).
Since $f_3=2$, the actual $F_3=d\mathcal P_1$, $F_4=d\mathcal P_2$
and $U=d\mathcal P_3$ has dimension four in $F_5$; if fewer than four
dirty clocks occurred $F_4$ would be invariant, contradicting its
incoming gain. On all dirty physicals $d_i=G(c_i)$ with $\deg G\le2$
by the actual paid $d^2\in F_4$. All dirty weights are zero.
Write $g=e_{14}-30b_{14}H(c)$ where $H=XL_4$ is the genuine
terminal correction in $F_5$. If $g\in U$, all clean physical
nonterminal sites lie on the five old Lobatto marks, and the true
terminal is at 1. The
[singleton projective head](../erk10-singleton-projective-head/README.md)
requires a nonzero reflected doubling among ordinary tail sites;
its shear cannot introduce an ordinary label away from the genuine
carrier's label at 13. The six true ordinary labels are therefore
Lobatto and cannot satisfy the head. This excludes $g\in U$.

## The original physical peer and the number of dirty clocks

Assume $F_5=U+K g$, and set $v=hA$ (row convention).
Then $V_3=\langle h,v,Cv\rangle$, its only eigenline is $Kh$,
and $v$ kills $E_6$. A same-clock dirty pair would match on
all $E_5$ numerical reads: their $d=G(c)$, $H(c)$ and all
nominal powers agree, and they are both old (terminal is clean).
Their difference row would have to be $h$, impossible since
$h$ is nonzero at **live** physical 13. Thus all actual dirty
clocks are distinct. The same reasoning shows that any repeat
among old clean rows must be a pair at the carrier clock
$\theta=c_{13}$ and its difference row spans $Kh$.

There really is just such a pair. The actual $h\circ d$ kills
$E_5$ by the grade-two product, and is a singleton-clock
eigenrow if nonzero. It cannot be proportional to $h$,
because $d_{13}=0$ and $h_{13}\ne0$. Consequently every
$h$-active row is clean. Its scalar zero total ensures that
at least two old clean stages lie at $\theta$. They are
precisely old 13 and one earlier actual peer $j$ (there
are not two independent same-clock contrasts); moreover
$h_j=-h_{13}\ne0$. No assumption on either ordinary weight
at $j$ or on the pooled weight is made.

Let $D$ count actual dirty stages, so $4\le D\le8$
by the real ordinary support floor of six distinct live
abscissae including true terminal 1. There are exactly
$12-D$ distinct **old clean** marks including the literal
origin's clock 0, allowing an old clean stage at numerical 1
until it is excluded below. If $D=8$, there are at most five
ordinary labels including the terminal, impossible.
If $D=7$, exactly six distinct ordinary labels must occur
and they include both physical endpoint clocks: every possible
clean label must contribute. The grid is Lobatto, which
contradicts the singleton head as above.

For $D\le5$, the five paid moments $v C^k d=0$ ($k\le4$)
on distinct actual dirty labels force $v$ to vanish at
every dirt site, since $d_i\ne0$ there. Thus every dirt
axis lies in $E_5=\operatorname{Ann}(V_3)$; it is
separately pure $F_5$ by its initial zero and five
zero ordinary moments (the anchored quartic Gram).
Five such axes would make $F_5$ the entire coordinate
five-plane and clock-invariant, excluded by its separated
outgoing Hermite gain $f_6\ge8$ against $f_6=7$.
The only unresolved result of this reduction is $D=4$
with all four literal axes in $F_5$.

It remains to exclude $D=6$. Here all six actual dirty
entries of $v$ are nonzero: otherwise the same Vandermonde
test kills all six, impossible for six axes in dimension
five. There are exactly six distinct old clean marks,
including 0, and they are point-exact through grade four.

## The true regular mask and the two finite banks

There can be no old clean clock at 1. Otherwise there are
at most six distinct ordinary marks overall, all must occur
and the grid is Lobatto. Thus seven distinct clean labels
(including terminal) are available. The true pooled ordinary
rule uses either all seven, or six. If six include origin
it is again Lobatto. Otherwise six scored labels, all
except origin, are precisely the six-point right-Radau
precision-nine pencil. Unscored origin is allowed regardless
of the individual weight there if it is the earlier peer
of 13 and its **pool** cancels. No other old mark is
unscored in either surviving case.

Take the unique barycentric covector $k$ on the six
**old clean** distinct marks, using the earlier peer $j$
as literal representative at $\theta$, and 0 at physical
13 and actual terminal. It annihilates $E_4$ by the actual
point-exactness there and the degree-four scalar Vandermonde.
The term-zero annihilator of $E_4$ has dimension five
($\dim E_4=8$, the terminal marker not in $E_4$); its true
basis is
\[
                 h,\ v,\ Cv,\ C^2v,\ k .
\]
Independence comes from the six distinct nonzero dirty
$v$ reads where $h,k$ vanish, then the origin-aligned regular
$k$ and true $h$ opposition. The paid higher terminal-zero
annihilator of $E_3$ similarly has dimension seven and
basis $h,v\mathcal P_3,k\mathcal P_1$. These rows lie there
because $v$ kills $E_6$, $k$ kills $E_4$, and clock
multiplication pays exactly the asserted grades. The two
$k$ rows are independent on genuine clean marks. In
particular the fifth-row recurrence in the six-score port
and the higher sixth/seventh recurrences in the seven-score
port use these exact spaces.

Apply the actual linear reverse carrier shear to the one
later reverse peer $j$, as in the singleton-head proof.
It is strict and clock preserving even if an original
ghost participates. Before normalizing ordinary bases,
take arbitrary nonzero diagonal scales $\Delta_i$,
$\Delta_{13}=b_{13}$, and let $\ell=b/\Delta$,
$u=h/(2\Delta)$. At the earlier physical peer $j$,
the transformed ordinary base is
\[
    \ell'_j=\ell_j-(u_j/u_{13})\ell_{13}
                         =(b_j+b_{13})/\Delta_j .
\]
The transformed $k$ at $j$ is still $k_j/\Delta_j$,
since $k_{13}=0$; likewise $v'_j=v_j/\Delta_j$
since $v_{13}=0$ by strictness. Thus after normalizing
a nonzero base to 1, the true regular column at that
clock is exactly $K_j=k_j/(b_j+b_{13})$, as required.
At every unpaired clean old stage the same ratio is
$k_i/b_i$. At all six dirty slots both ordinary base and
$k$ vanish, and $v_i\ne0$ can be normalized to $R_i=1$.
Their labels are mutually distinct (not asserted
distinct from regular labels). At the physical origin the
score may be zero, but it lies at the very last old position
in reverse; after dropping physical 14 and 13, the genuine
five nonorigin clean states and six dirty moving-active
states all precede it. Hence it is not a candidate for any
of the first seven tested sites.

The exact [six-score masked port](../erk10-visible-six-zero-complete/README.md#the-actual-fifth-grade-reverse-error-room-for-q56)
and [seven-score two-field port](../erk10-visible-five-zero-two-fields/README.md)
only require these linear inputs, actual graded error rooms,
ordinary precision-nine hull, and the stated pairwise
distinction among moving-active masked **slots**. The
proofs of the finite port use between five and six such
slots; here there are six, and the same two possibilities
(another true ordinary mark or a distinct nonzero mask)
exhaust each next tested row. For clarity, the start of
the program is not a specialization of the carrier clock:
after removing the actual starter and $13$, the normalized
bank has the four singleton projective equations. They
force the first two ordinary reflected marks to be $p,2p$;
the next nonzero tested state must be a mask at $2p$
(the determinant excludes a fresh ordinary, and there is
no repeated ordinary mark). Its $R$ is nonzero.
The first three moment laws then force the following site
to be ordinary, with different clock $c$ in normalized
units. All first five regular nonorigin choices are precisely
those enumerated by the corresponding finite scripts.
The six-score $K$ uses the actual unscored origin among
its six old regular marks, just as in its port. The seven-score
$K$ uses the true scored origin. A pooled peer causes no
additional slot and only changes its amplitude to the
actual **pooled cardinal weight**, as proved above.

Both finite ports therefore exclude every $D=6$ candidate.
This is a transfer to independently checkable exact
recurrences, not a native whole-tableau proof and not a
replay of a different score convention.
