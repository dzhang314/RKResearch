# A true second cannot match the third singleton when the signed parameter is zero

Take a characteristic-zero strict SDIRK tableau of ordinary order at least nine, width at most thirteen, exact active depth seven, ordinary cubic pure rank two, incoming singleton at height three, and **zero signed first-pair parameter**. Neither shifted abscissa at incoming height two equals the singleton's shift $c=3q$. This excludes an actual collision previously left in the [finite second-pair theorem](../sdirk-nine-seven-edge-third-source-only-signed-zero-finite-pairs/README.md). It does not exclude any separated pair, another signed parameter, or the full width.

Suppose one of the two seconds equals $c$. The other, $y$, is the element $\mu_4(ZG(Z)(Z-c))/\mu_4(G(Z)(Z-c))$ of $\mathbb Q(q)$, where $G=(Z-u)(Z-v)$ and $u,v=1\pm\sqrt2$. The denominator has already been proved a unit. The four **distinct** old labels are $H=(u,v,c,y)$, with two different continuous-stage readings at $c$: $F_{3,\mathrm{second}}=0$ and $F_{3,\mathrm{singleton}}\ne0$. Both label orders of the second pair give this same computation. Work in the ordered-donor field $K=\mathbb Q(q,u)$. The places $(p,q,u)=(233,85,86),(1009,277,440)$ send $y$ to 188,836 respectively. All four interpolation gaps and all reflected shifts $l=7q-h$ for $h\in H$ are units there.

## Four honest pooled rows, with the singleton correction retained

Use the [true source-only prefix](../sdirk-nine-seven-edge-third-source-only-second-pair-curve/README.md): $E=Z^2+CZ+\pi$ is the fourth nodal, $S=DZ^2-YZ+\tau$ the fifth nodal, $B$ the affine interpolation of $SR_2/R_3$ at the two fourths, and $\Psi(P)=\mu_2(SP)-\mu_3(BP)$. The signed cubic identity at zero signed parameter is $4l\,S R_2(F_3-L_3(h))=\eta\,l[ (2l-(l-4)L_2(l)) S R_2+3L_2(l) S R_3]$ at each actual row, with no cancellation of $l,S$ or an individual weight.

For a distinct label $h$ let $e_h$ be its cardinal polynomial of degree three on $H$. The quantities
$$
 A_h=\mu_3(Ee_h),\qquad d_h=\Psi(e_h),\qquad
 W_h=B(h)A_h+E(h)d_h
$$
are the true sums of $E(h)R_3$, $S R_2-BR_3$ and $E(h)S(h)R_2$ at that label. $E$ kills the fourths, the difference vanishes there, and the source is silent for these reads. In particular this uses **no equality** between the two readings at $c$. Define $A_*=\mu_3(EL_3)$ and $W_*=B(c)A_*+E(c)\Psi(L_3)$. Since $F_3$ vanishes on all four nonsource stages of heights one and two, the contribution involving $F_3$ to the $c$-pool is $A_*$ or $W_*$, respectively. Multiplication by $F_{3,\mathrm{singleton}}$ has already distinguished that stage. No division by this possibly unbounded individual value occurs in the pooled equations.

For $L=L_2(l)$ set $V_h=(2l-(l-4)L)W_h+3L S(h)A_h$. Multiplying the original two cubic identities at $c$ by the **same** $E(c)$ and summing (one identity at any other $h$) gives the four scalar rows
$$
 4l\bigl(-L_3(h)W_h+\mathbf1_{h=c}W_*\bigr)-\eta\,lV_h=0 .
$$
Include the full first clock mark over all seven early nonsource sites, computed before old multipliers as in the free-head tensor. Its reduction rule remains valid with $U(c)=w=0$; the full scalar residual on the old sites now evaluates its argument modulo their monic four-label nodal. All these equations are separately homogeneous after projectivizing $\eta,\tau,[1:\pi:C]$. The resulting five-row system is used as a five-by-**three** matrix $M(\eta,\tau)$ annihilating the actual projective fourth vector. No five-row rank-five or affine determinant assumption is made.

## The entire projective kernel fails the signed quartic restriction

All ten $3\times3$ minors are homogeneous of bidegree $(3,3)$ after padding, in the two line coordinates $\eta,\tau$. Normalize all three projective factors by coordinates of least valuation in a prolongation of either designated place. The original tensors have integral coefficients by direct reduction of every element of $K$. Their reduced projective factors still solve these equations even when the original $\eta,\tau,E$ are initially unbounded.

On $\eta=\infty$ the ten leading forms in affine $\tau$ have gcd one; the same holds on $\tau=\infty$ in affine $\eta$. At the simultaneous infinite pair a $(3,3)$ coefficient is a unit. At finite parameters, the common gcd of pairwise $\tau$-resultants has squarefree degree twelve, factoring in degrees $(6,6)$ at 233 and $(1,5,6)$ at 1009. Every possible reduction lies in this support by the finite common-root implication. On each **full** residue component, the ten minors in $\tau$ have a common linear gcd. Its unique root makes $M$ rank exactly two; the only projective $E$ has nonzero constant projective coordinate, so $\tau,\pi,C$ are all integral and fixed at the same tuple. This is a residue census rather than an upper count on characteristic-zero methods.

Under the zero signed parameter, $H'd'=0$ while $d'$ is nonzero at the actual sink. On the old rows where $l\ne0$, the restriction of the four-dimensional signed quartic pure space has dimension at most three. Apply this to its four columns $4Md',4lMd', R_4-L_4(l)b,-L_4(h)b$, with $M=N^\mathsf T$. The last column uses $F_4=0$ on the old rows. The true identities there are $R_2=L_2(l)b$ and $4Md'=3R_3-(l-4)R_2+2lb$. Multiply each row by $E(h)S(h)L_2(l)$, and **sum** the two rows at $c$. Multiplication and summation preserve the rank bound even if individual outputs vanish or the multipliers are zero. The four resulting rows are
$$
 \bigl(V_h,\ lV_h,\ L_2(l)E(h)S(h)\mu_4(e_h)-L_4(l)W_h,\ -L_4(h)W_h\bigr).
$$
Their four-by-four determinant must vanish. In fact it is a unit on every one of the twelve joint residue degrees at each place. This is a polynomial test; neither $E(h)$, $S(h)$ nor an individual $b_i$ was divided. It contradicts the necessary original identity. This is a genuine characteristic-zero collision exclusion using a full same-place projective fibre, not a rational-root scan. The two distinct labels of the first pair may be permuted by relabeling their actual stages.

## Reproducing the checks

With python-flint 0.9 use `python3 -Bu certify.py` for the exact $K$ tensor, both full projective boundary gcds and all joint components. `python3 -Bu direct.py` projects first onto $\tau$ instead, matches each $\eta$ field at the recovered joint root, and solves five separate individual moment equations for $ER_3$, $S R_2-BR_3$ and $R_4$. For each lift it reconstructs the original unpooled rows with three different values of $m=1/F_{3,\mathrm{singleton}}$, then sums two rows and obtains the same determinant. The corresponding cardinal denominators in this independent literal check are each verified units. `python3 -Bu kernel.py` and `python3 -Bu stock.py LEAN EMPTY_DIR` validate five finite-field Bézout receipts. The projective transfer and RK restrictions are written proofs, not an end-to-end native HasOrder statement.
