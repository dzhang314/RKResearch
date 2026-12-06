# With fifteen abscissae the terminal donor needs six recipients, and the next two need five

**Theorem.** In the real neutral nineteen-stage late-surplus aligned full-spread, head-one, single-clock-second-adjoint order-twelve chart, suppose there are fifteen distinct original stage abscissae. The donor at the physical forward terminal needs at least **six** distinct recipient abscissae of nonzero pooled transfer. The **first and second compensated interior donors in reverse physical order** each need at least **five**. Together with the [unique-quartet theorem](../erk12-late-surplus-one-adjoint-fifteen-clock-four-pool-uniqueness/README.md), any remaining four-recipient interior donor is unique and is among the last three interior donors in reverse order. No assumption on signs of the transfer weights is used.

## Recover actual fixed transfers before considering candidate coefficient values

Write $0,u,v,w$ for the first four distinct **reflected** fixed scores in reverse physical order, with $u,v,w$ distinct interior Lobatto nodes and reflected zero the forward terminal. The corresponding physical forward coordinates are $1,1-u,1-v,1-w$. At maximal spread each fixed clock has exactly one scored physical stage, with any zero-compensated localized pivot peers earlier in reverse order than its score. Thus transfers into $u,v,w$, grouped by donor, can respectively use only $0$; $0,u$; and $0,u,v$. This is a statement about summed original stage entries, even if the receiving clock has a pivot peer.

The three pooled primitive equations of the [exact exterior theorem](../erk12-late-surplus-one-adjoint-fifteen-clock-exact-exterior/README.md#three-independent-reverse-equations-survive-summation-including-at-exceptional-clocks) hold at fixed as well as nonfixed recipient fibres: the residuals have fibre sum zero. Put $H=u/2$, $y=z/H$ for physical reflected clock $z$, and $a=v/H$. Use the three polynomials $p,F',k$ and primitives $Jp,F,Jk$ from the [compensated-taps formulas](../erk12-late-surplus-one-adjoint-compensated-taps/README.md). Write $B_z$ for the fixed nonzero Lobatto mass at $z$. At each receiving label $z=u,v,w$, solve for the available source coefficients $e_s$:
$$
  \sum_{s\ {\rm earlier}} e_s (p,F',k)(s/H)=(Jp,F,Jk)(z/H).
$$
There are at most three independent columns. Normalization matters: the reverse matrix is the transpose of the original $A$ divided by $H$, so the normalized original forward quadrature weight at $1-z$ from the donor $1-s$ is **$HB_z e_s/B_s$**. (Its full moment at degree $j$ is $(1-s)^{j+1}/(j+1)$.) All respectively three, two and one weights recovered for the terminal donor, donor $1-u$ and donor $1-v$ are nonzero for every one of the sixty ordered triples. In particular we have actual *values*, not only prescribed support.

From that donor's moments through degree five subtract the known atoms, obtaining $m_j$. A sequence supported on at most two further nodes has singular $(m_{i+j})_{0\le i,j\le2}$, by its two-column Vandermonde factorization. All 180 such determinants are nonzero. Thus the three donors need respectively at least six, five and four distinct recipients. It remains to exclude equality four at $1-v$.

## A four-recipient rule at the second interior donor would determine every clean abscissa

The recovered fixed recipient $1-w$ at that donor is mandatory. If there is any further fixed recipient $f$, multiply the remaining quadrature by $x-f$. The order-five moments give the Hankel matrix $(m_{i+j+1}-f m_{i+j})_{0\le i,j\le2}$. It would have rank at most two, since only two of the four original nodes remain after removing the known atom and killing $f$. All 360 choices of a different fixed $f$ give nonzero determinants, including a superset of chronologically possible choices.

Thus suppose only $1-w$ is fixed. The three remaining nodes must be precisely the three exterior clean abscissae: all quartet nodes are clean and every quartet forces five dirty and three exterior clean labels by the [two-clean-prefix theorem](../erk12-late-surplus-one-adjoint-fifteen-clock-two-clean-prefix/README.md). Their monic cubic $G=x^3+g_2x^2+g_1x+g_0$ is determined uniquely by the three equations $\sum_{j=0}^3g_j m_{i+j}=0$ for $i=0,1,2$ ($g_3=1$). Its determinant was checked above. At each root $z$ its residual weight equals
$$
 \omega_z=[m_2+(g_2+z)m_1+(g_1+g_2 z+z^2)m_0]/G'(z)
$$
by cardinal interpolation. There are no unknown tableau coefficient parameters left in this cubic.

On the clean triple the complementary actual grade-five defect $h$ has $zD(z)=(A+Bz)h_z$, with $D$ the fixed interior quintic, since the genuine fixed marker belongs to $F_6=F_5+CF_5$. Every $h_z$ is nonzero. The four-node donor annihilates $h$, whose value at its fixed recipient is zero. The weighted sum $\sum\omega_z zD(z)$ is nonzero in each case (the leading coefficient below), so $B\ne0$. No pole $r=-A/B$ can equal a root of $G$. Its quadratic is
$$
  E(r)=\sum_{G(z)=0}\omega_z zD(z)\prod_{G(y)=0,\,y\ne z}(r-y)=0 .
$$
We may scale $h_z=zD(z)/(z-r)$ for all three clean labels.

## Use the actual stage equations at their *first physical* occurrences

Here the three nodes need not be Gaussian. The [clean-input primitive argument](../erk12-late-surplus-one-adjoint-fifteen-clock-gauss-exclusion/README.md#a-reduced-set-of-actual-stage-equations) uses only a nonzero polynomial $P$ of degree at most two whose value agrees with the quadratic stage defect at every dirty clock, and the rank-one $F_5$ values $h_z$ on the clean triple. For $I_j(z)=\int_0^z x^jP(x)\,dx$ the first, second and third incoming clean moments on a clean stage $z$ are
$$
       I_1(z),\quad I_2(z)+\lambda h_z,\quad I_3(z)+(\mu+\nu z)h_z .
$$
On fixed stages these three corrections vanish. Every dirty source and the physical origin have zero input. No specific dirty clock or individual tableau entry is required.

If precisely two clean abscissae $a,b$ first occur before the first positive fixed stage $Y$, their actual chronological equations imply
$$
 I_1(a)=0,\quad
 h_a[I_2(b)-a I_1(b)]-h_b I_2(a)=0,\quad
 I_3(Y)-(a+b)I_2(Y)+ab I_1(Y)=0 .
$$
For every clean order, pole and positive fixed $Y$ these three equations have nonsingular coefficient matrix on $P$. Fewer than two such clean predecessors was already excluded by the linked prefix theorem.

If all three occur first, in order $a,b,c$, write $V_j$ for the three incoming values displayed above. The actual causal equations are $V_1(a)=V_2(a)=V_3(a)=0$, $V_2(b)=aV_1(b)$, $V_3(b)=a^2V_1(b)$ and $V_3(c)=(a+b)V_2(c)-abV_1(c)$. Their six-by-six matrix on $(P_0,P_1,P_2,\lambda,\mu,\nu)$ is nonsingular in every case. Both alternatives contradict the genuine nonzero $P$.

## Why the finite replay proves the result in characteristic zero

At the split prime $10{,}000{,}019$ the fixed field is unramified on the five roots: the reduction of $D$ has five distinct simple roots and unit leading coefficient. All fixed masses are obtained by exactly integrating cardinal polynomials on $[0,1]$. The normalizing factors, every selected minor for the triangular systems, and the residual Hankel determinants are units at that place. The three unknown clean nodes are integral at any extension of the place because $G$ is monic with integral coefficients. Their reductions are simple and distinct from the fixed grid. All three residual weights are units; the quadratic $E$ has unit leading coefficient, distinct roots, and no shared cubic root. Consequently the candidate poles are also integral, and the stage determinants lose no denominators or conjugates. All resulting residue roots lie in the degree-six extension of the prime field: a cubic splitting type is $1+1+1$, $1+2$ or $3$, and the quadratic splitting extension has degree at most two. The script enumerates these roots rather than assuming a chosen residue embedding.

The 4,320 two-clean and 720 three-clean determinants are all nonzero at this place. Any hypothetical real tableau would give one of the exact profiles above and so a zero at the place, a contradiction. This is a written, exact-arithmetic exclusion for the stated maximal-clock chart, not an unrestricted change to 19–20 or a new native Lean certificate.
