# A sharp decay-exponent obstruction in the separated first-stage pair chart

The [three-fixed-stage construction](../erk-near-order-three-fixed-stages) for five-stage approximate order five uses the clocks $(0,t,9/20,3/5,1)$ with $t\to0$. Its maximum coefficient grows as $1/|t|$ and its normalized order residual decays linearly in $|t|$. Can this exponent be improved by changing the other coefficients while keeping the first pair of stages coalescent?

**Theorem.** Consider a sequence of real five-stage explicit tableaux, with
$$
 \delta\coloneqq\max_{|T|\le5}|T!\,\mathbf b^\mathsf T\!\boldsymbol\Phi_T(A)-1|
 \longrightarrow0,\qquad c_2=t\longrightarrow0,\quad t\ne0 .
$$
Suppose $c_3,c_4,c_5$ have finite, nonzero, pairwise distinct limits. Suppose also that the quantities
$$
 ta_{i2},\quad a_{i1}+a_{i2}\quad(3\le i\le5),\qquad
 tb_2,\quad b_1+b_2
$$
and the remaining entries $a_{ij}$ with $j\ge3$, $b_i$ with $i\ge3$ stay bounded. Then
$$
 c_5\longrightarrow1,\qquad \liminf\frac{\delta}{|t|}>0 .
 \tag{1}
$$
The largest absolute coefficient is $\Theta(1/|t|)$, so the decay exponent cannot exceed one in this chart.

The hypotheses permit arbitrary perturbations, including nonanalytic parameter variation, of the first-pair construction. They are not assumptions about every possible sequence of nearly fifth-order tableaux. In particular they do not exclude larger exponents obtained by coalescing later stages, divergent abscissae, multiple collisions, or faster growth of the regularized coordinates.

## Proof

We write the three later abscissae as $\mathbf c_*=(x,y,z)^\mathsf T$ (before taking limits), the final $3\times3$ strictly lower triangular block as $E$, its entries as
$$
 E\coloneqq\begin{pmatrix}0&0&0\\ a&0&0\\ d&f&0\end{pmatrix},
$$
the three later output weights as $\mathbf w^\mathsf T=(w_1,w_2,w_3)$, and set
$$
 \mathbf k\coloneqq t(a_{32},a_{42},a_{52})^\mathsf T,\qquad
 \ell\coloneqq tb_2,\qquad
 \mathbf q_*\coloneqq2(\mathbf k+E\mathbf c_*)-\mathbf c_*^{\odot2}.
 \tag{2}
$$
The full vector $2A\mathbf c-\mathbf c^{\odot2}$ is $(0,-t^2,\mathbf q_*^\mathsf T)^\mathsf T$. Its order-condition consequences include, writing $C_*=\operatorname{diag}(\mathbf c_*)$,
$$
 \begin{aligned}
 \mathbf w^\mathsf T C_*^j\mathbf q_*&=\ell t^{j+1}+O(\delta), & j&=0,1,2,\\
 \mathbf w^\mathsf T(E\mathbf q_*-t\mathbf k)&=O(\delta),\\
 \mathbf w^\mathsf T(E^2\mathbf q_*-tE\mathbf k)&=O(\delta).
 \end{aligned}
 \tag{3}
$$
The constants in the remainders are fixed: for each line the left-hand side minus its displayed correction is a fixed linear combination of two elementary weights of order at most five whose exact-flow difference is zero. For example the last line is $2\mathbf b^\mathsf T\! A^3\mathbf c-\mathbf b^\mathsf T\! A^2\mathbf c^{\odot2}=O(\delta)$.

**First goal: characterize the possible limits of the bounded coordinates.** Take a convergent subsequence of them. Until the last part of the proof, letters now denote their limits. The tall order-five condition gives
$$
 w_3 f a k_1=1/120.
 \tag{4}
$$
Here $k_1$ denotes the first component of $\mathbf k$. In particular every factor in (4) is nonzero. The last line of (3), at the limit, forces $(\mathbf q_*)_1=0$. The preceding line then forces $(\mathbf q_*)_2=0$, and the $j=0$ line forces $(\mathbf q_*)_3=0$. Thus
$$
 \mathbf k=\tfrac12\mathbf c_*^{\odot2}-E\mathbf c_* .
 \tag{5}
$$

Because $t\to0$ and $ta_{i2}$ and $tb_2$ stay bounded, the orders three through five bush conditions and the four indicated taller tree conditions give exactly
$$
 \begin{aligned}
 \mathbf w^\mathsf T\mathbf c_*^{\odot j}&=1/(j+1) &&(j=2,3,4),\\
 \mathbf w^\mathsf T E\mathbf c_*^{\odot2}&=1/12,&
 \mathbf w^\mathsf T C_*E\mathbf c_*^{\odot2}&=1/15,\\
 \mathbf w^\mathsf T E\mathbf c_*^{\odot3}&=1/20,&
 \mathbf w^\mathsf T E^2\mathbf c_*^{\odot2}&=1/60 .
 \end{aligned}
 \tag{6}
$$
All these equations come from taking limits; no assumption about the rate of $\delta$ has been used.

Set $P\coloneqq w_2 a x^2$ and $R\coloneqq w_3 f y^2$. By the three lower-left support patterns in (6),
$$
 P=\frac{1/15-z/12}{y-z},\qquad
 R=\frac{1/20-x/12}{y-x},\qquad
 a R x^2/y^2=1/60 .
 \tag{7}
$$
Thus $w_2=60PR/y^2$. On the other hand the three bush conditions, by interpolating on the distinct clocks, give
$$
 w_2=\frac{1/5-(x+z)/4+xz/3}{y^2(y-x)(y-z)}.
$$
Subtracting $60PR/y^2$ from this expression gives $x(z-1)/(12y^2(x-y)(y-z))$. It follows that $z=1$. This holds on any convergent subsequence of the bounded parameters, establishing the first conclusion of (1).

At this limit the same interpolation formulas and the second-order condition yield
$$
 w_1=\frac{5y-3}{60x^2(x-y)(x-1)},\qquad
 \ell=\frac16-\frac1{12x}-\frac1{12y}+\frac1{20xy}.
 \tag{8}
$$
Using (5) and (6) we also have
$$
 \mathbf w^\mathsf T E\mathbf k
 =\tfrac12\mathbf w^\mathsf T E\mathbf c_*^{\odot2}
   -\mathbf w^\mathsf T E^2\mathbf c_*
 =1/24-1/(60x).
 \tag{9}
$$

**Second goal: rule out residual smaller than the pair separation.** If the second assertion of (1) fails, pass to a subsequence on which $\delta=o(|t|)$ and the regularized coordinates converge. Equations (3) divided by $t$ imply that the three products $w_i(\mathbf q_*)_i/t$ converge, by the Vandermonde moment system on the three moving distinct clocks. The limiting first product is
$$
 \lim\frac{w_1(\mathbf q_*)_1}{t}
 =\frac{\ell y}{(x-y)(x-1)} .
 \tag{10}
$$
Here the letters on the right denote the limits described above, while the left consists of the original moving quantities. The last equation of (3) also gives boundedness of $(\mathbf q_*)_1/t$ itself: the coefficient of that component in $\mathbf w^\mathsf T E^2$ tends to $w_3 f a\ne0$.

If the limiting $w_1=0$, formula (8) gives $y=3/5$, hence $\ell=1/36$. The right-hand side of (10) is nonzero, while its left-hand side must tend to zero. Contradiction.

Otherwise divide (10) by the limiting $w_1$. Formula (8) and the last identity of (6) now imply
$$
 \lim\frac{\mathbf w^\mathsf T E^2\mathbf q_*}{t}
 =\frac{\ell y}{5y-3}.
$$
By (3) this must equal (9). Their difference, however, is
$$
 \frac{\ell y}{5y-3}-\left(\frac1{24}-\frac1{60x}\right)
 =\frac{1-y}{24(5y-3)}\ne0 ,
$$
since the three limiting nonzero clocks are distinct and $z=1$. This contradiction proves (1), without assuming differentiability of the parameter path.

Finally (5) gives $k_1=x^2/2\ne0$ on every limit, so $a_{32}=k_1/t$ grows like $1/|t|$; all coefficients are at most of this size by the bounded regularization assumptions. This proves the assertion about the coefficient exponent. $\square$

## Replay and scope

The exact symbolic replay checks the moment comparisons, the clock constraint, the zero/nonzero $w_1$ branches and the nonzero obstruction in the final formula. It constructs four rational limiting choices of the later clocks, including a zero limiting first-tail weight and a negative clock, and evaluates all 17 order conditions at two nonzero parameter values per choice (136 exact rational checks).

    python -B first_pair.py

The proof is valid for arbitrary real paths in the stated chart and does not depend on inspecting those examples. It complements the positive constructions in other charts and does not claim a universal exponent theorem or a new exact stage-count bound. No Lean formalization is claimed.
