# Two actually dirty ghosts force physical 2 and 5, and reduce to a single dirty ghost

Over a characteristic-zero field, in a fourteen-stage rooted order-ten strict tableau suppose **exactly two weights vanish, both corresponding stages have nonzero quadratic defect, and every live quadratic defect is zero**. The second invisible stage must be **physical 5** with $c_2=c_4=c_5=2c_3\ne0$. From any such tableau one can construct a genuine fourteen-stage rooted order-ten tableau with the **same two zero output weights** and **only physical 2 dirty**. This is a reduction, not an exclusion of single-dirty or of fourteen stages.

## Both ghost indicators enter the fifth grade

Use the [preceding result](../erk10-two-dirty-dual-ghosts/README.md). The true $e=e_2+e_g$ costs grade two, $r=Ae$ costs grade three, $F_4=\langle e,r,Cr\rangle$, and the true reverse generator $h=2bYA-bY^2$ vanishes on both ghosts. At least three distinct live clocks support $r$. We prove the whole actual $V_3=\operatorname{Ann}(E_5)$ is live-supported.

If $h$ is active on at least two clocks, $V_2=\langle h,hC\rangle$ by dimension and flag growth. The actual $(Br)^{\mathsf T}\in V_2$ is supported on at least three clocks (it kills $E_6$ by the original grade-three pure test). Hence $h$ has at least three active clocks, and $h,hC,hC^2$ are three independent live rows in $V_3$.

If $h$ is active on only one clock, $V_2=\langle h,(Br)^{\mathsf T}\rangle$ by the same rank and at least three $r$ labels. The next room contains these and $(BCr)^{\mathsf T}$; independence follows because an affine multiple of $Br$ supported on just the one $h$-clock would have to vanish at two or more other live $r$ clocks. These again form a fully live basis of $V_3$. These arguments use ghost vanishing only of $h$ itself at the outset. No order is assigned to a weighted transpose with missing weights.

It follows that $e_2,e_g\in E_5$. Both ghosts are internal, so the formal degree-five model of each indicator is zero at the true origin. All its first five polynomial moments vanish by zero weight and total grade $5+4\le9$. Writing the model as $XQ$, the nonsingular $X$-weighted quartic Gram gives $Q=0$. Thus $G=\langle e_2,e_g\rangle\subset F_5$ genuinely purely. Since $f_5=5$ and $r,Cr,C^2r$ are distinct on at least three live labels,
$$
                          F_5=G+r\mathcal P_{\le2}(c).
$$
In particular the live $r$ count cannot be exactly three: this whole old $F_5$ would be clock-invariant, and its actual separated fifth-degree outgoing gain would give $f_6\ge8$ instead of seven.

## The physical fifth contrast

The [rank-one kernel theorem and head](../erk10-two-invisible-quartic-kernel/README.md) gave clean physical 3 and 4 with $c_3=t$, $c_4=c_5=p=2t\ne0$, $r_3r_4 A_{54}\ne0$. Thus $g\ge5$. Use the actual grade-five pure $Z=A(C-t)r$. It vanishes through old 4 (the only possibly nonzero predecessor input beyond old 2 was old 3, with clock $t$); $Z_5=A_{54}(p-t)r_4\ne0$. If $g>5$, rows 4 and 5 are both live. The displayed $F_5$ shape implies $Z_i=r_i S(c_i)$ on them for a polynomial $S$ of degree at most two. At 4, $r_4\ne0$ forces $S(p)=0$; at 5 this gives zero even if $r_5$ itself vanishes. Contradiction. Thus $g=5$, and its common dirty clock equals $p$.

## Genuine root-preserving transformation, including the grade-four square

Let $T$ be the identity except $(Tx)_5=x_4+x_5-x_2$. It is invertible lower triangular with diagonal one. All three actual rows 2,4,5 have common clock $p$; therefore $T1=1$, $T$ commutes with $C$, fixes **every** polynomial clock vector, and $T(P(c)x)=P(c)Tx$ for every $x$. The old indicator has $e_2=e_5=1$ and $e_4=0$ in coordinate-reading notation. Thus $(Te)_5=0$ and globally $Te$ is still a literal indicator. In particular $T(e^2)=(Te)^2$.

Set $A'=TAT^{-1}$, $b'=bT^{-1}$. Strictness and $A'1=c$ are exact; $b'=b$ since $b_5=0$. In the transported old pair spaces $(Tx,P)$, unary advance by $A'$ is exact. A product error is supported on the fifth axis. For arbitrary pairs of total grade at most four there is no error:
* A factor of grade zero is constant. A factor of grade one is an affine clock polynomial, so it intertwines with every partner via commutation with $C$; this covers grades $1+1,1+2,1+3$ and their reverses.
* In a $2+2$ product each old numerical operand is $P_i(c)+a_i e$ with $\deg P_i\le2$, since $F_2=Ke$. The polynomial-polynomial product is fixed. Both cross terms $P_i(c)e$ intertwine, including all constant, linear and quadratic clock terms. The remaining term is $a_1a_2 e^2$ and intertwines by the indicator-square computation. These are all products of two positive grades totaling at most four.

At every larger grade the supported error is paid by $Te_5=e_5\in TF_5$, with $e_5$ here the coordinate indicator. By induction on the rooted grammar with arbitrary transported pair factors, every new stage pair lies in the corresponding transported old pair space with its exact model, including earlier accumulated pure errors. The new output on any transported pair is $b'Tx=bx$. Thus every ordinary rooted test through order ten is retained, not just the low linear banks. Since clock squares are fixed,
$$
                       d'=Td=d_2\,Te=d_2 e_2 .
$$
Only the quadratic error at old 5 disappeared; its physical output weight remains zero, so the reduction is to one dirty stage among **two zero weights**, not to the previously excluded sole-zero-weight theorem.

The proof also gives $r_5\ne0$ back in the original both-dirty chart. Otherwise the new normalized outgoing vector $r'=Tr$ would satisfy $r'_5=r_4=r'_4$ at the two now-clean stages 4 and 5; the same genuine quartic head requires $c_2(r'_5-r'_4)=3p A'_{54}\ne0$ for two clean repeat members. This last necessary reading does not rely on a purported duplicate of the full rows. The rooted transformations and grade/rank deductions here are written mathematics; the linked first-five numerical identities carry the existing portable arithmetic checks.
