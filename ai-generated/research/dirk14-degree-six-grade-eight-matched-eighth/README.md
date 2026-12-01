# Seventeen literal matched-old-kernel eighth reverse rows

For the fixed [changed real old bank](../dirk14-degree-six-disjoint-origin-jacobi-old-root/README.md) and fixed [six-row grade-eight head](../dirk14-degree-six-independent-grade-eight-head/README.md), the seven allowed [matched sevenths](../dirk14-degree-six-grade-eight-seventh-old-kernel/README.md) have exactly **17** separated and disjoint matched eighth continuations. Each has nonzero actual self and seventh tap, pays the full original low profile, and retains both old polynomial relations. This is an exact *local* enumeration, without scalar quadrature, actual weighted restoration, a ninth row, or a DIRK order claim.

## Why the calibrated low laws are necessary in an actual completion

In the [degree-six $10+10$ fold](../dirk14-degree-six-single-branch-fold/README.md), suppose actual order fourteen, all ten new weights live, distinct new labels disjoint from the five old copies, $D_0=D_1=0$, and the first six normalized reverse rows are the designated physical head at some real scale $\eta\ne0$. Put $H=D_2$ and $U=D_5-H T_5$. The true grade bounds give $H\in W_{11}$ and $D_5\in W_8$. Clock padding sends $W_m$ into $W_{m-1}$ for $m\ge8$ because the literal clock remainder is in $BP_2\subset Z_8$. Therefore $H P_3$ and $U$ lie in $W_8$. They are independent by the first four proper rows with live $H$, zero $U$, and the sixth row with live $U$. The true upper bound $\dim W_8\le5$ shows $W_8=H P_3+\mathbb R U$.

All the relevant scalar defects and low marked outputs are consequently forced by their restrictions to the first six literal rows. In detail, $D_3,D_4\in W_8$; similarly $N^\top(X^jH)\in W_8$ for $j=0,1,2$, by clock padding and the literal unary remainder in $Z_8$. Subtract the claimed polynomial combination of $H,U$ from each. The first four live proper rows determine its $H P_3$ component, and the sixth determines its $U$ component. This yields globally the nine original low laws of the six-row head, with no assumption that the eventual scalar cofactor numerator polynomials are coprime. Heights below are normalized to the original local scale, so the same polynomial coefficients apply. Both old relations are necessary by the matched-seventh proof.

## Eliminate heights through the two true old relations

On each exact preceding real branch, write $p_i(y)$ for the old polynomial at $X=\eta y$, and let $q_i(y),\alpha_i$ be its actual calibrated cubic and scalar. The original kernel identities at a new physical clock $y$ require
\[
                        p_i(y)+q_i(y)h+\alpha_i u=0.
\]
Their Cramer numerators and denominator are
\[
 D=q_1\alpha_2-q_2\alpha_1,\qquad
 H_n=-p_1\alpha_2+p_2\alpha_1,\qquad
 U_n=q_2p_1-q_1p_2 .
\]
Here $D,H_n,U_n$ have degrees at most $3,6,9$. The original equations imply $D h=H_n$ even at a zero pivot. On each exact branch the outward Euclidean last remainder for $D,H_n$ is live. Thus no zero pivot is admissible, rather than being discarded by division. Set $h=H_n/D$ and $u=U_n/D$.

Keep the first-six mark interpolants $L_j$ and their original coefficient columns $A,B,C$ from the separated seventh. Denote the actual seventh discrepancy by $\delta_j=x_7^j h_7-L_j(x_7)$. The actual new self $d$ and seventh tap $c$ occur linearly in all three original mark equations, after using the six scalar cardinals for the first six taps:
\[
 \frac{E_j}{D}+c\delta_j+d\,\frac{G_j}{D}=0,\qquad
 E_j=A_j H_n+B_j U_n+C_j D,\quad G_j=y^j H_n-L_j D .
\]
This uses the true twice-padded mark with the same $\mu U$ as before. The equality requires the determinant with columns $\delta,G,E$ to vanish.

## Exact chronology factors before the real census

Let $\Lambda_6$ be the monic hull of the first six normalized clocks. At any first-six clock $y_i$, the actual kernel identities imply $H_n=D h_i$ and $U_n=D u_i$, including when $D(y_i)=0$. Therefore $G_j(y_i)=0$ by original input interpolation, and $E_j(y_i)=0$ by the actual earlier marked equations, viewed on the six available donor coordinates. Both columns are divisible by $\Lambda_6$.

At the already matched actual seventh, $E_j(x_7)=0$ as its actual added self is zero. Also $(G/\Lambda_6)(x_7)=(D(x_7)/\Lambda_6(x_7))\delta$. Subtract this constant multiple of $\delta$ from $G/\Lambda_6$; the determinant is unchanged and the new column vanishes at $x_7$. Thus the determinant divides by $\Lambda_6^2(y-x_7)^2$. In divided columns, the two degrees are at most one and two, respectively, so the resulting exact test is a cubic. No divided factor can vanish on a separated candidate.

The seven cubics have exact real root counts $3,1,1,3,3,3,3$, in the order of the matched-seventh table. The replay bounds all roots by outward Sturm signs, refines the original seven dilations to width below $10^{-48}$ and the new cubic intervals below $10^{-22}$, and verifies that **all 17** roots leave disjointness, two live heights and an actual two-by-two mark pivot. Hence both actual taps are defined, and the original third mark holds by the unscaled determinant and that pivot. Both the self and the new actual seventh tap are nonzero on every branch. Later clocks are not assumed ordered numerically, only physically causal and distinct.

The program explicitly reconstructs both new physical rows and independently reevaluates their six scalar and three marked reads. These equalities follow exactly from the cardinals, Cramer identities and divided cubic; outward containment is a cross-check, not the sole reason for equality. It also computes the genuine read $\mathcal A U$ at these rows. In every branch it is nonzero at the eighth and differs there from $d_6 U_8$. Since $\mathcal A U$ vanishes at the first four live proper $h$ sites and equals $d_6 U_6$ at the sixth, this certifies a true higher profile independent of $hP_3+\mathbb R U$. Its eventual global polynomial cofactor is not yet established.

## Replay

With Python, SymPy and python-flint:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

All upstream exact and outward operands are reconstructed from the matched-seventh source. Neither the separately published optional eighth high-zero fixture nor any numerical root solver is used.
