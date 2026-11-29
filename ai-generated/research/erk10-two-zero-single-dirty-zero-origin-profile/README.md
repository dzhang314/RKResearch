# A second, clean internal ghost: exclude the zero-origin cubic profile

Work over a characteristic-zero field in a strict fourteen-stage rooted order-ten tableau with exactly two zero output weights. Assume the only quadratic defect is at old 2, $e=e_2=d/d_2$; put $r=Ae$. Suppose the other ghost $g$ is **internal**, the actual $h=2bYA-bY^2$ vanishes at $g$, and at least **three live numerical $r$-active labels** occur. These are extra hypotheses. The true old ranks and head are given by the [quartic kernel theorem](../erk10-two-invisible-quartic-kernel/README.md). This note proves $g=4$ or 5 and a literal cubic profile $R$ with **$R(0)\ne0$**. The clean-ghost $h_g\ne0$ and zero-weight-origin cases, among others, are not excluded.

Since $e_2$ is pure of grade two, $h_2=0$. Thus $h$ is live-supported; the same [two dual-rank cases](../erk10-two-dirty-fifth-transfer/README.md#both-ghost-indicators-enter-the-fifth-grade) apply here: if $h$ has two or more clocks, $Br\in V_2=h\mathcal P_1$ has at least three, so $V_3=h\mathcal P_2$ is live; if $h$ has one clock, the three independent $h,Br,BCr$ give fully live $V_3$. Consequently both internal individual ghost axes are in $E_5$ and in fact in $F_5$ by the anchored moment argument. With $G$ their two-dimensional coordinate span,
$$
                   F_5=G+r\mathcal P_2(c).
$$
Thus $r$ has at least four active live labels, since otherwise this whole $F_5$ is clock-invariant against the genuine outgoing gain and $f_6=7$. Write $t=c_3$, $p=2t=c_4=c_5$. The true $Z=A(C-t)r$ vanishes through 4 but $Z_5=A_{54}(p-t)r_4\ne0$. If both 4 and 5 were live (including when $g=3$), the $F_5$ shape and $r_4\ne0$ would force $Z_5=0$ too. Hence $g=4$ or 5.

## Actual sixth-degree kernel and cubic factorization

All original $F_5$ vectors are zero at 14, so its genuine degree-five terminal-indicator model, $30b_{14}H$ for $H=XL_4$, gives $b_{14}=1/30$ and $H=rT_2$ on all nonterminal **live** rows, with $\deg T_2\le2$. Here $L_4=42X^4-84X^3+56X^2-14X+1$. The numerical zero advance of $(e_{14},H)$ makes $JH(c)$ a genuine old pure grade-six column up to sign, nonzero at the terminal. The independent six terminal-zero directions $G+r\mathcal P_3$ then fill its kernel in $F_6$, since $f_6=7$. In particular $r^2$, the square of the true old grade-three $r$, shows that $r_i=R(c_i)$ on every active live row, for a single polynomial of degree at most three (on such a row one divides by $r_i\ne0$).

If pooled $br=0$, every one of at least four active labels has uniform nonzero $r$ and cancels its ordinary active mass, costing at least eight live sites among twelve; the remaining four cannot furnish six effective ordinary labels. Thus $br$ is nonzero with its seven vanishing moments, forcing at least eight distinct active live labels. On them $H=T_2 R$, so this is a **polynomial identity**, $\deg R=3$, and $R,T_2$ have complementary simple roots in the five-root set of $H$. A splitting field may be used for the following finite algebraic arguments. At every nonterminal live $r$-dormant row, $H(c_i)=0$ and the old point is exact through degree five.

The ordinary degree-nine rule minus the true $br$ moments gives
$$
  \int_0^1 R(X)P(X)\,dX=\sum_{i\text{ live, }r_i=0} b_iR(c_i)P(c_i),\qquad \deg P\le6.
$$
Every root $a$ of $T_2$ must be represented by at least one physical nonterminal live dormant with $R(a)\ne0$. Indeed all nonzero right-hand masses lie at the two roots of $T_2$ or the true terminal. Apply the cardinal polynomial of $a$ on the six distinct Lobatto nodes (0, the four roots of $L_4$, and 1). Its degree is five. The integral is its nonzero Lobatto weight times $R(a)$ by degree-nine Lobatto exactness; all other right-hand labels vanish. This does not presume absence of additional active or dormant stages with coincident clocks.

## Two interior marks exclude $R(0)=0$

In this case both complementary roots are nonzero interiors. Let $x$ be the first chronological one seen at a live dormant and $z$ the other. Choose the **first** live dormant occurrence of each label, not necessarily their first physical appearance at a possibly active row. Form the old pair with numerical input $U$ and model $(X-x)R$ by taking
$$
 U_0=(C-x)(R(c)-r),\qquad
 U=U_0-(U_0)_2 e_2-(U_0)_g e_g .
$$
Its price is at most **five**, because $R(c)-r$ costs three, the clock multiplication costs one more, and both correction axes truly cost at most five. No grade-four claim is made for the $g$ correction. The true advance $AU$ has grade at most six.

On every live active predecessor $R(c)-r=0$; on a live dormant with $R(c)=0$ the same holds. Remaining nonterminal live support could only be at the two complementary labels, and the factor $C-x$ kills every row at the earlier label. The origin has $R(0)=r_1=0$. Both ghosts have zero input by construction and physical 14 is later than both cuts. Thus $U$ vanishes at **all** predecessors of the chosen $x$ and of the chosen $z$, even if the two fibres have intervening duplicates of either activity type. Strictness gives zero output on both chosen rows. Their sixth-degree pure discrepancies are a common scalar times $JH(c)$: the entire other $F_6$ term $G+r\mathcal P_3$ vanishes at the two live dormants. Therefore a necessary determinant is
$$
         J[(X-x)R](x)\,JH(z)-J[(X-x)R](z)\,JH(x)=0 .
$$
There is no division by either primitive reading.

This determinant is never zero. Rescale $H$ to the monic quintic and $R$ to the monic product of $X$ and the two interior roots other than the ordered distinct pair $(x,z)$. These nonzero calibrations scale both terms identically. The product of the 12 determinants is symmetric in all four interiors, hence rational and integral at 227 and 251 (monic coefficients have only denominators from 42; all primitive denominators are at most six). The [portable Lean gate](../../lean/RKCert/ReviewedNative/ERK10TwoZeroSingleDirtyZeroOriginProfile.lean) checks the full degree-preserving factorizations of $H$ with distinct interior roots $24,51,177,204$ modulo 227 and $15,94,158,237$ modulo 251; it forms both primitives by their explicit coefficient sums and verifies **all 12 ordered choices** in each case. The resulting full products are **180 modulo 227** and **104 modulo 251**. Thus the product and every factor are nonzero in characteristic zero. The four finite theorems have no axioms on Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The link between actual RK stages and this gate is a mathematical argument, not an end-to-end Lean theorem.

The surviving cubic has its three roots among the four nonzero Lobatto interiors; only old zero, the remaining nonzero interior and terminal 1 can support its nonzero dormant $R$-weighted quadrature. This does not settle that one-interior case or any topology outside the initial hypotheses.
