# The earlier terminal mate and the sink have nonzero pooled weight

Let a strict SDIRK tableau over a characteristic-zero field have ordinary order at least nine, width at most thirteen, exact active depth seven, ordinary cubic pure rank two, first incoming singleton at height three, and signed first-pair parameter $\beta'=0$. Let $s$ be its terminal stage and $j$ its unique earlier terminal-clock mate. We prove that the **sum of the actual individual weights**, $\rho=b_j+b_s$, is nonzero. Thus the [terminal profile gauge](../sdirk-nine-seven-edge-third-terminal-profile-gauge/README.md) has a representative with $\widetilde b_j=0$ and $\widetilde b_s=\rho\ne0$. This is a normalization, not an assertion that the original $b_j$ vanishes.

In the notation of the [unique-match proof](../sdirk-nine-seven-edge-third-signed-zero-unique-sink-match/README.md), $l=I-h$, $I=7q$, $G=F_3-L_3(h)$, and
$$
 d'=R_2^\mathsf T-L_2(l)b=\frac{b_s}{2}(e_s-e_j),\qquad
 b\odot G=\alpha d'+\eta N^\mathsf T d'.
$$
The [full transposed-coupling exclusion](../sdirk-nine-seven-edge-third-late-sink-zero-coupling-excluded/README.md) proves $\eta\ne0$ for *each* possible position of $j$. The signed cubic recursion
$$
 4N^\mathsf T d'=3R_3^\mathsf T-(l-4)R_2^\mathsf T+2l b
$$
is evaluated componentwise, without dividing by $l$. At the sink $G_s=\alpha/2$ since $(N^\mathsf Td')_s=0$ and $b_s\ne0$, and at its mate $G_j=G_s$ by the true profile equality. Since $L_2(0)=-1/2$, taking the $j$ readings gives
$$
 R_{2,j}=-\rho/2,\qquad (\alpha+\eta)\rho=(3\eta/2)R_{3,j}.
$$
Indeed $b_j\alpha/2=-\alpha b_s/2+\eta(3R_{3,j}+4R_{2,j})/4$. Thus a matching fifth has $\rho\ne0$ because its $R_2$ entry is individually live; a matching fourth has $\rho\ne0$ because its $R_3$ entry is individually live and $\eta\ne0$. The respective individual support facts are the [actual fifth pair](../sdirk-nine-seven-edge-third-zero-beta-dirty-fifth-excluded/README.md) and the [fourth calibration](../sdirk-nine-seven-edge-third-source-only-second-pair-curve/README.md). The only remaining candidate for a zero pool is a second-stage match.

## The two original zero readings at a matching second

Label the true seconds $I,y$ and put $c=3q$, $K=\mathbb Q(q,u)$, $u,v=1\pm\sqrt2$. By the [distinct-old-sites theorem](../sdirk-nine-seven-edge-third-signed-zero-collided-second-excluded/README.md), $u,v,I,y,c$ are pairwise distinct. If $\rho=0$, the two displayed equations force $R_{2,j}=R_{3,j}=0$. Let $E$ and $S=DZ^2-YZ+\tau$ be the actual fourth and fifth nodals, and $B$ the affine fourth calibration of $SR_2/R_3$. In particular, at this **second** both $\delta_I=S(I)R_{2,j}-B(I)R_{3,j}$ and $E(I)R_{3,j}$ vanish. No $E(I)$, $S(I)$ or $B(I)$ is divided. These equations are genuinely independent as physical readings; the subsequent test does not presume independence of their coefficient rows.

Use the [scaled five-individual-row formulas](../sdirk-nine-seven-edge-third-signed-zero-unique-sink-match/README.md#shared-physical-rows). The scaled $\delta_I=d_0+d_1\tau$ is affine in the free fifth constant, and the scaled fourth reading $A_I(E)$ is linear in the three coefficients $e$ of the true nonzero monic $E$. Clear the genuine first equation by homogeneous substitution: for $X(\tau)=X_0+\tau X_1$, replace $X$ by $\widehat X=d_1X_0-d_0X_1$. At every allowed point $\widehat S=d_1S$ and $\widehat B=d_1B$. If $d_0=d_1=0$ these identities still hold; a zero slope with nonzero constant already makes the original equation inconsistent. The other four old signed rows are homogeneous in $S,B$ after this substitution. With $l=I-h$ they come directly from the paid identity
$$
 4G R_2=\eta\{[2l-(l-4)L_2(l)]R_2+3L_2(l)R_3\}
$$
multiplied by their original $E(h)S(h)$ and the old calibration scales. Hence the four rows $N_*$ annihilate the true vector $(e,\eta e)$, and the three-coefficient row $W=A_I$ annihilates $e$.

For every one of the three affine coordinate choices $k$, form a four-by-four matrix with block columns $W_k n_i-W_i n_k$, $i\ne k$, in each of the two three-column blocks $n$ of $N_*$. If $W_k\ne0$, this matrix annihilates the decomposable vector $(e_i,\eta e_i)_{i\ne k}$ in block order, and the two surviving coefficients cannot both vanish. If $W_k=0$, the columns of each block are proportional, so rank is at most two; this includes $W=0$. Therefore the four-row determinant and the four three-row cofactor Segre equations vanish for **all three** coordinate choices, not just the first admissible one.

## Original division and finite certificates

Over the original $K[y]$ the fifteen degrees are $(30,46,46,40,48)$ for each of the three choices. The factor $(y-c)^{11}$ divides every polynomial exactly to the power used, as verified coefficientwise; only $y\ne c$ is required to remove it. The first remaining determinant has degree nineteen. All fifteen original quotient coefficient lists are integral and reduce to the direct finite-field lists at the four pinned places $(p,q,u)=(233,85,86),(1009,277,440),(65537,3669,4081),(786433,744278,156437)$. The first leading coefficient is a unit there, and an explicitly specified combination of the other fourteen quotients is coprime to the first, with complete Bézout coefficients. A genuine $y$ would be algebraic over $K$, and integral at every extension of the selected valuation by the first degree-nineteen equation. Its reduction would satisfy both reduced polynomials, a contradiction. The proof neither assumes $y\bmod p$ avoids $c$ nor reduces a separately divided $\tau$ or fourth coefficient.

This excludes $\rho=0$ in each physical placement. In particular, in the normalized gauge at a matching fifth, $\alpha=-\eta$ and $\widetilde N_{s j}=-1$: $R_{3,j}=0$ by height, and the $j$ cubic recursion gives $2\widetilde b_s\widetilde N_{s j}=3R_{3,j}-2\rho=-2\rho$. At any nonmatching stage with $b_i=0$, $d'_i=0$ gives $R_{2,i}=0$; then $\eta\ne0$ in the transposed equation forces $(N^\mathsf T d')_i=0$, and the literal cubic forces $R_{3,i}=0$. None of these facts excludes a nonzero-pool tableau, other signs of $\eta$, or a different depth or width.

With python-flint 0.9, `python3 -Bu certify.py` reconstructs all exact quotients and all coefficients at four places. `python3 -Bu direct.py` instead solves the five original mass equations at fifty physical parameter samples per place, calibrates the fifth linear dependence at $-2,3$, and reconstructs the fifteen original determinant polynomials with a spare point and both within-pair orders. `python3 -Bu kernel.py` regenerates the finite arithmetic Lean source, and `python3 -Bu stock.py LEAN EMPTY_DIR` checks the receipts and a clean public import. The physical theorem is written, not a fully native `HasOrder` result.
