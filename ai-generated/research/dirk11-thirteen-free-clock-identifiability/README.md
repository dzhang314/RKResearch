# Every free dirty clock gives a distinct one-step method

Fix the ordered [D360 free-clock family](../dirk11-thirteen-free-dirty-clock/)
over its exact clock field $L$, with one choice of its real embedding if
desired. Two members with distinct admissible parameters $T$ are distinct
as **actual one-step maps** on one fixed polynomial ODE, not merely as
ordered tableaux. On the scalar autonomous linear test their stability
functions can coincide: the only possible other parameter is
$$T^\sharp=y+\frac{y^2}{3(T-y)}.$$
The two partners have exactly the same *whole* scalar stability function
when both are admissible. A single nonlinear order-twelve tree separates
them. The arguments below concern this specific family.

## An affine rooted observable

Use the physical-coordinate notation of the [rank-two formula](../dirk11-thirteen-free-dirty-clock/).
The vectors $\mathbf e,\mathbf q$ are the dirty stage unit and the normalized
five-ghost vector with $q_y=1$; $\gamma=c_5$. The tied matrix satisfies
$$A_1\mathbf e=\gamma\lambda(1)\mathbf q+\tfrac{\gamma}{2}\mathbf e.$$
This is its dirty column: the ghost entries are proportional to
$\mathbf q$ by definition; the weighted taps and origin tap vanish
and the dirty self-tap is $\gamma/2$. By $\mathbf e\in D_3,\mathbf q\in D_4$,
flag action and output silence,
$$
 \mathbf b^{\mathsf T}A_1^j\mathbf e=0\quad(0\le j\le7),
 \qquad
 \mathbf b^{\mathsf T}A_1^j\mathbf q=0\quad(0\le j\le6).
$$
Put $Q=\mathbf b^{\mathsf T}A_1^7\mathbf q$.
It is nonzero in $L$: at the regular 331 place its residue is **11**.
In particular $\mathbf b^{\mathsf T}A_1^8\mathbf e=\gamma\lambda(1)Q$.
For the order-four bush with three leaves, followed by eight unary
grafts, the raw order-twelve output is
$$B(T)=\mathbf b^{\mathsf T}A_T^8\mathbf c_T^3.$$
Expand
$A_T^8-A_1^8=\sum_{j=0}^7 A_1^j(A_T-A_1)A_T^{7-j}$.
Left multiplication by $\mathbf b^{\mathsf T}$ kills all terms with
$j<7$ and the grade-three column also at $j=7$. The surviving term
on $\mathbf c_T^3$ is
$\gamma^4Q[(d(T)-d(1))y^3+(\lambda(T)-\lambda(1))T^3]$.
The change of input to $A_1^8$ is just
$\gamma^3(T^3-1)\mathbf e$. Thus
$$\begin{aligned}
 B(T)-B(1)
 &=\gamma^4Q\big[d(T)y^3+\lambda(T)T^3-d(1)y^3-\lambda(1)\big]\\
 &=-\frac{\gamma^4Qy^3}{6}(T-1).
\end{aligned}$$
The second equality uses
$d(T)y^3+\lambda(T)T^3=y^4/3-y^3T/6$.
The nonzero slope $M=-\gamma^4 Q y^3/6$ is a unit over $L$;
it is also a unit at **all ten split primes**, see [the receipt](receipt.txt).
Consequently $B(T)$ recovers $T$ even after an arbitrary base change
of any of these coefficient rings, including to rings with zero divisors.

There is no need to appeal to abstract independence of elementary
differentials. From zero initial conditions use the same autonomous
polynomial test for every parameter:
$$u'=1,\quad v_0'=u^3,\quad v_j'=v_{j-1}\quad(1\le j\le8).$$
At step size $s$, the stage derivatives of $v_j$ are exactly
$s^{j+3}A_T^j\mathbf c_T^3$. Hence the numerical last component is
**exactly** $s^{12}B(T)$. In particular taking $s=1$ distinguishes
every two parameters. The exact last component is $6s^{12}/12!$,
so the test is solved exactly at its last component for the unique
parameter $T_*=1+(6/12!-B(1))/M\in L$. It is regular because
$T_*\equiv215\pmod{331}$ whereas $y\equiv109$ there. This is a
tailored coefficient, not an upgrade beyond exact ordinary order eleven.
At every real place the same proof gives pairwise distinct one-step maps
for every admissible real parameter.

## Precisely which scalar linear stability functions coincide?

Let the step variable here be $z$, set $\xi=\gamma z$, and let
$\mathbf v_T=(I-zA_T)^{-1}\mathbf1$ as a formal power series.
Write $D_T=(\mathbf v_T)_d-1,\ Y_T=(\mathbf v_T)_y-1$; the origin
component is $1$. The two early rows give
$$
 D_T=\frac{\xi T}{1-\xi T/2},\qquad
 Y_T=\xi[y+d(T)Y_T+\lambda(T)D_T].
$$
Since $d(T)=T^\sharp/2$ and
$d(T)y+\lambda(T)T=y^2/2$, elimination gives, with $S=T+T^\sharp$,
$$
 Y_T=\frac{\xi y[1-\xi(S-y)/2]}
             {1-\xi S/2+\xi^2(yS-2y^2/3)/4}.
$$
Indeed $TT^\sharp=yS-2y^2/3$. In particular $Y_T$ is the same
for the two parameters interchanging $T$ and $T^\sharp$.

Put $P_j=\mathbf b^{\mathsf T}(I-zA_1)^{-1}\mathbf j$ for
$\mathbf j=\mathbf e,\mathbf q$. The dirty-column identity and
$\mathbf b^{\mathsf T}\mathbf e=0$ give
$(1-\xi/2)P_e=\xi\lambda(1)P_q$. The resolvent difference yields
$$
 R_T-R_1=z^2\gamma\left\{
 P_q[(d(T)-d(1))Y_T+(\lambda(T)-\lambda(1))D_T]
 +\tfrac{T-1}{2}P_e(D_T+2)\right\},
$$
where $R_T=1+z\mathbf b^{\mathsf T}\mathbf v_T$. Now
$D_T-D_1=(T-1)\xi(D_T+2)/[2(1-\xi/2)]$;
substitute this and the $y$ row at $T$ and at 1 to obtain
$$R_T-R_1=z(1-\xi d(1))P_q(Y_T-Y_1).$$
This proves equality of the full stability functions for every
admissible partner pair. No numerical coincidence of finitely many
Taylor coefficients is needed.

Conversely, $P_q=Qz^7+O(z^8)$. In $Y_T$ the coefficients of
$\xi,\xi^2,\xi^3$ are $y,y^2/2,y^3/6$. Its coefficient of
$\xi^4$ is
$$d(T)y^3/6+\lambda(T)T^3/4
  =-\frac{y^3}{24}\left(T-y+\frac{y^2}{3(T-y)}\right).$$
Writing $F(T)=T-y+y^2/[3(T-y)]$, we get the exact formula
$$[z^{12}]R_T=[z^{12}]R_1+\tfrac M4\,[F(T)-F(1)].$$
For admissible $T,U$ over a field, $F(T)=F(U)$ iff $T=U$ or
$(T-y)(U-y)=y^2/3$. Since $M\ne0$ in characteristic zero,
no other full scalar stability equalities are possible. This last
classification by roots is stated for fields (a general ring may
have zero divisors). The excluded value 0 is not reinstated when a
regular parameter has $T^\sharp=0$.

## The degree-360 local coefficient ring at 9049

For every one of the [twelve unramified orientations](../dirk11-thirteen-unramified-all-powers/),
$Q$, the affine slope $M$, and the two regularity factors $T_*,T_*-y$
have nonzero norm in the degree-360 residue extension of $\mathbb F_{9049}$.
The [exponent-one replay](audit_9049.mjs) reconstructs each tied
matrix directly, evaluates the seventh-power read and normalized
special parameter, and reports the four [residue norms](residue-9049.txt).
Thus $M$ is already a unit in each integral completion and after every
unital base change. Distinct regular parameters give distinct actual
one-step maps on the displayed polynomial test at all positive exponents,
and $T_*$ is admissible at all exponents in each orientation. No
higher power was lifted or tested here. This result concerns algebras
receiving those local coefficients, not the prime field $\mathbb F_{9049}$.

## Coefficient-field degree

The entries of an ordered real specialization at $\theta$ generate
**exactly** $\sigma(L)(\theta)$ over $\mathbb Q$, for the chosen
embedding $\sigma$. The forward inclusion follows from the formula.
Conversely, the physical row sums recover $z_0=1-c_9$ (not the
step variable), the three old cubic roots $(1-c_{12})/z_0$,
$(1-c_{11})/z_0$, $(1-c_{10})/z_0$, the Radau element $x=c_4/c_5$
with $(10x-6)^2=6$, and $\theta=c_2/c_5$.
By the [clock-field proof](../dirk11-thirteen-k3-clock-field/),
$L$ is the compositum over $\mathbb Q(z_0)$ of the old cubic
splitting field and the Radau quadratic. Thus $\theta$ in $\sigma(L)$
gives coefficient degree exactly 4320, and taking an algebraic
parameter outside this field does not lower the degree. This does
not exclude smaller fields for *other* order-eleven tableaux.

## Replay

    python3 -B audit.py
    node audit_9049.mjs

The [script](audit.py) uses only Python's standard library. It verifies
the clock extraction, both columns' invisible ranges, all ten nonzero
slopes and the affine and rational stability formulas against several
distinct parameters. For four partner pairs per prime it independently
compares all scalar stability coefficients through degree 26: both
rational functions have numerator and denominator degrees at most 13
and constant denominator 1, so cross-multiplication proves their
equality in the test field. The characteristic-zero claims use the
symbolic proofs above; nonzero finite residues are used only to certify
nonvanishing on the established exact branch.
