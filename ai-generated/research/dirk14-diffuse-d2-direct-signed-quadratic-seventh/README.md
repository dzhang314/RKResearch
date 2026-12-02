# A genuine quadratic cofactor and a moving seventh self

A quadratic cofactor in the direct signed six-donor chart cannot retain the affine separated **zero-self** echo under the stated live guards. Its quadratic coefficient instead pays the square of a true new seventh self. The packet constructs a nonzero-self literal seventh over the original cubic real field, with all seventy original scalar and marked comparisons and a genuinely quadratic cofactor. No attached scalar rule, eighth, forward restore, or ordinary order follows.

## The actual degree-five mixed defect

Use the literal interpolation hypotheses, primitive $J$, first-six hull $F_6=YL_5$, and $r_j,e,\rho,p=Je,c,\ell,\kappa,U_e$ of the [quadratic echo level](../dirk14-diffuse-d2-direct-signed-double-echo-level/README.md). Here the actual scalar correction ratios through $Y^4$ have degree at most two, as verified for the original six. Write $\lambda(Y)=1+sY+qY^2$. Continue the fifth scalar ratio and third marked ratio by taking the remainder of their $\lambda$ multiples modulo the monic $L_5$, and then dividing by $\lambda$. All the other ratios stay unchanged. This preserves the five proper donor values at live $\lambda$ and makes every continued numerator of degree at most four. Since $e$ has degree at most four, $U_e$ is unchanged.

At a separated receiver of height $z$, let $A_j=z(Q_{j,\lambda}-P_\lambda(r_j))-Jr_j$, $E=A_1-\rho A_0=zU_e-p$, and $B=A_2-\rho A_1$. Put $u_2=[Y^2]U_e$. The exact mixed equation is now
$$
\lambda\{\kappa B-(Y-\ell(0))E+c A_0\}
=-zq u_2 L_5 .
$$
For the ratio part, both sides agree at the five actual proper donors by the original marked primitive identity. The difference is a polynomial of degree at most five, and its sole potentially nonzero degree-five contribution is $-q[Y^2]U_e$. It is therefore exactly the indicated multiple of $L_5$. The primitive part cancels identically. This derives the additional term from the original data, rather than presuming that the affine transfer still holds.

## Pick the physical self first

Let $d$ be the seventh's actual diagonal in the normalized chronology, after eliminating the original scalar six-square. The original mark equations are $A_j=d\Delta_j$, where $\Delta_j=zY^j-r_j$. In particular $E=d\Delta_e$ and $B=YE$ with $\Delta_e=\Delta_1-\rho\Delta_0$. The polynomial identity $E=c\Delta_0+\ell(Y)\Delta_e$ then shows
$$
d^2\Delta_e\lambda=-zq u_2 L_5 .
$$
Consequently zero self forces $q=0$ at live $z u_2 L_5$. Conversely, at $Y=\tau$ choose $d$ and solve the two genuine equations explicitly:
$$
z=\frac{p-d e}{U_e-d(Y-\rho)},\qquad
q=-\frac{d^2\Delta_e(1+sY)}{z u_2 L_5+d^2\Delta_e Y^2}.
$$
Evaluation here is always at $\tau$. The second formula is affine in $s$, and the last required comparison $B=YE$, multiplied by $\lambda$, is affine in $(s,q)$. Solve its original affine coefficient in $s$. At $d=0$ this coefficient is live on the previous level guard $D(\tau)\ne0$: using the undivided affine identity, at $E=0$ the derivative of $\lambda B$ in $s$ is $-cYF_6 D/(U_e(c-\kappa\rho^2))$. At nearby $d$ the divisors remain live by continuity. At a chosen value one can check those guards directly. Once $B=YE$, the displayed mixed equation and $E=d\Delta_e$ give $c(A_0-d\Delta_0)=0$, and then both remaining original marks follow. There is no division by $d$ or by $\kappa$.

This adds a genuine local control of the seventh self. The quadratic coefficient is of order $d^2$ and nonzero for nonzero small $d$ at $\Delta_e(1+s\tau)\ne0$. It is not an independent linear perturbation of the affine cofactor. The exact positive example uses $\tau=4$ and $d=1/1000$, solves the affine equation in the original cubic field, then obtains the other six taps from the actual scalar square. The degree-six raw action is checked by decomposing $Y^6=(Y^6-F_6)+F_6$, with actual self contribution $dF_6(\tau)$. The signed raw test weights are locally chosen nonzero numbers, not global quadrature masses.

If a later signed scalar rule uses $h=g/\lambda$ and the same cardinal law, the five natural input numerators $\lambda,\lambda Y,\lambda Y^2,1,Y^4$ still form a basis of $P_4$ at $s(s^2-2q)\ne0$. The determinant reduces to that of the degree-one through degree-three $3\times3$ coefficient block. Thus the high input basis $h,hY^4$ survives the perturbation; the affine alternate $gY^3$ cannot be reused as a $P_4$ input when $q\ne0$.

## Replay

Run `PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py` with SymPy and Python FLINT 0.9.0 and compare with `expected.txt`. The replay pins the original six-donor level, proves the exact mixed defect and affine limit, and checks **49 scalar and 21 marked comparisons** on the actual seven raw rows. Global signed moments and later rows are separate problems.
