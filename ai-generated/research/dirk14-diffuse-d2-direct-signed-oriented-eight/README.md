# Direct signed eight with exact nonpolar old Jacobi orientation

This is a **second direct real eight-row prefix**, sharing the exact normalized first six but with genuinely different seventh/eighth clocks and a distinct scalar attachment. In addition to all 80 original signed scalar and marked row comparisons it pays the actual old projected primitive orientation, which failed on the [previous fixed direct eight](../dirk14-diffuse-d2-direct-signed-paid-eight/README.md). It does not construct a projected ninth, complete the forward restores or establish ordinary order fourteen.

## One exact scalar crossing, with the literal rows already paid

Keep the first six normalized rows and set the genuine seventh clock $\tau=63/10$. Its actual zero-self height is $Je(\tau)/U_e(\tau)$ at the live primitive divisor, and its third mark fixes the affine factor $1+sY$ as in the direct construction. Here $s\in(-.84156,-.84153)$. The actual eighth normalized clock $y$ now moves near $2.205123706$. For every such $y$ use the real simple root $g_8$ of the original three-column marked determinant, not a new silent stage or an undivided spurious pivot. Then use the degree-six dilation equation and positive Jacobi Gram solve of the direct eight. This gives seven established proper physical clocks, and a degree-five $T$ whose five real distinct roots complete the scalar hull. Use the first root as the final reverse anchor $a$ and the third as the second measured old weighted clock $b$.

Write $B_3=(X-1)(X-b)(X-a)$, $F=B_3^2$ and $I_F(t)=\int_1^t F$. Let $J_j$ be monic for $X(1-X)\,dX$ and put $L(t)=-(1-t)J_6(t)/7$. The new equation is the genuine old Jacobi orientation
$$
       L(b) I_F(a)-L(a) I_F(b)=0 .
$$
The degree-six monic polynomial for density $X^2$ is $-\big[(1-X)J_6\big]'/7$: integrating its derivative against $X^2P_5$ moves the derivative to $X^2P_5$ and leaves $J_6$ paired with $X(1-X)P_5$. Thus $L$ is its primitive from $1$, not an independently fitted quantity.

The arithmetic chooses a rational interval of radius $10^{-61}$ for $y$. At its two endpoints the genuine old equation has strict opposite signs. Four common simple real root tubes for the eighth height, the dilation, $a$ and $b$ are verified on the entire interval, using their defining quadratic, degree-six polynomial and positive Gram polynomial. These branches are continuous by uniqueness in their tubes, so the old equation has an actual real zero. The other three scalar roots have the same guarded real-simple brackets. There is no reliance on uniqueness of the final orientation zero or on a numerical optimization.

The physical data satisfy
$$
 \eta\approx .14597944,\quad g_8\approx-1.71874914,\quad
 a\approx .06858845,\quad b\approx .59085040 .
$$
All fourteen physical gaps are $>.011$, all individual $|w_i|>10^{-8}$, and all old, marking, Gram and physical affine pivots used by the construction are live. The strict next scalar failure lies in $(1.832,1.834)\cdot10^{-9}$.

## Why this is the old projected primitive, with live high ranks

The actual affine cardinal law makes $wg/\lambda$ proportional to $1/(B_2\Phi')$ on the proper sites, with $B_2=(X-1)(X-b)$ and $\Phi$ the proper hull including $a$. Before $a$, the ordinary paired line $p\in XP_5$ is characterized by $\int p B_3P_4=0$: the ten-site leading-cardinal sums give this condition, and the five original $B_3P_4$ evaluations are independent on those ten proper sites. Hence the paired numerator $(X-a)(X-b)p/X$ lies in $\langle J_5,J_6,J_7\rangle$ and vanishes at $a,b$. The true $(J_5,J_6)$ two-evaluation determinant is live, in $(7.68,7.69)\cdot10^{-8}$, so the paired polynomial is monic of degree six after scaling. Also $J_6(b)\in(-3.89,-3.88)\cdot10^{-5}$; the scalar orientation is not degeneracy at a pure Jacobi old clock. On all twelve reverse positions there is no analogous paired vector: its possible numerator $(X-b)p/X$ would be proportional to $J_6$, incompatible with that guard.

The orientation equation means that $J_6^{(X^2)}$ belongs to $(B_3P_4)'+\mathbb R F$: subtract the common multiple of $F$ and take the primitive from $1$, whose three roots make it divisible by $B_3$. The five derivative tests are independent, and the extra $F$ is independent because its integral between $1$ and $b$ is a strictly nonzero real square integral. Under the positive $X^2$ pairing the kernel of the derivative tests on $P_5$ is one-dimensional (the complementary Jacobi cannot lie in their image since $L(b)\ne0$). The nonzero polynomial $Jp/X^2$ from the paired line is in that kernel, by integration by parts. Orthogonality to the extra $F$ therefore follows from the paid orientation. The replay separately computes this exact degree-six $p$ and checks $\int(Jp)F=0$. The tests with $F'$ and $XF'$ then follow from the earlier moments $\int pB_3P_4=0$ by integration by parts. These are the old primitive tests on the actual scalar profile, not yet the literal later matrix outputs.

## Physical comparisons

The replay rebinds the eight normalized rows to the actual signed weights and physical dilation and checks all **56 scalar and 24 marked** comparisons. In particular the eighth has live self and literal seventh tap. Its released sixth-degree output is checked via the original $F_6$ action, not a fitted earlier target. The canonical old geometry separately passes its 72 component and 200 rooted-profile comparisons, rank checks and every eligible restore divisor, with the actual old dirty root in $(1.5895,1.5897)$. A projected ninth, the physical forward restores and full ordinary higher trees remain separate.

Requires Python 3, SymPy and python-flint. The replay pins the exact direct signed eight and uses its actual lower-six data and canonical old helpers.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python3 -B replay.py | diff -u expected.txt -
