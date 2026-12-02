# Nonzero signed parameter also forbids a second clock at the third singleton

Over a characteristic-zero field suppose a strict SDIRK tableau of ordinary order at least nine has width at most thirteen, exact active dependency depth seven, ordinary cubic pure rank two and its incoming singleton at height three. **Neither true second shift equals the singleton's shift $c=3q$ when the signed first-pair parameter is nonzero.** The [zero signed parameter](../sdirk-nine-seven-edge-third-signed-zero-collided-second-excluded/README.md) was proved separately; together the two results force **five distinct** nonsource shifts through height three in this particular chart. This does not close the other finitely many second pairs, any other rank/depth/location, or the real 13–14 stage question.

Assume a second coincides with the singleton. Its companion $y=\mu_4(ZG(Z)(Z-c))/\mu_4(G(Z)(Z-c))$ lies in the diagonal field, where $G=(Z-u)(Z-v)$ and $u,v=1\pm\sqrt2$. The [finite-pairs proof](../sdirk-nine-seven-edge-third-source-only-signed-zero-finite-pairs/README.md) paid the denominator. The four distinct old labels are $H=(u,v,c,y)$ but the original five nonsource stages there remain distinct. Let $m=1/F_{3,\mathrm{singleton}}\ne0$; the second at $c$ has $F_3=0$. No two individual weights have been identified and $m$ is not initially assumed integral. All remaining scalar coefficients lie in the degree-16 ordered-donor field $K=\mathbb Q(q,u)$.

## Build enough true equations to test every projective residue

Write $E(Z)=Z^2+CZ+\pi$ for the fourth nodal, $S(Z)=DZ^2-YZ+\tau$ for the fifth nodal, $B$ the fifth affine calibration, $\delta=SR_2-BR_3$, and $\Psi(f)=\mu_2(Sf)-\mu_3(Bf)$. The [original signed transports](../sdirk-nine-seven-edge-third-source-only-second-pair-curve/README.md) provide a common cubic identity on the seven nonsource true stages of heights at most four, and, for nonzero signed first parameter $\kappa=\beta'$, a quartic matrix on them of rank at most four. We need polynomial coefficients in the three finite parameters $\tau,(\pi,C),\kappa$, **without dividing by either a fourth/fifth gap or a signed fit pivot.**

At a physical old label use its degree-three cardinal $e_h$. Let $A_h=\mu_3(Ee_h)$, $d_h=\Psi(e_h)$, $W_h=B(h)A_h+E(h)d_h$; these are the sums of $E R_3,\delta,ESR_2$ as appropriate. For the $c$ singleton alone those same three quantities are $m$ times the expressions $A_*,d_*,W_*$ obtained by using $L_3$ in place of $e_h$. Its $R_4$ is $m\mu_4(L_3)=m\mu_7(1)$. Multiplying that singleton by $F_3=1/m$ therefore contributes $A_*$ or $W_*$ to a pooled cubic column involving $F_3$. Define, for either the pooled or starred quantities at shift $h$,
$$
 l=7q-h,\quad L=L_2(l),\quad
 V=[2l-(l-4)L]W+3L S(h) A,\quad
 J=4lW+\kappa((l-4)W-3S(h)A).
$$
The four pooled cubic rows are $(V_h,l V_h,-L_3(h)J_h+\mathbf1_{h=c}J_*)$. Add the full first and second clock marks of the original cubic row, with no old cardinal multipliers in the full sums. The physical first two signed coefficients multiply the first two columns and the last column has coefficient one. Thus all 20 three-row determinants of this six-by-three matrix vanish, including at a rank loss of its first two columns. The eliminated signed coefficients need not remain finite at a valuation.

The four pooled quartic rows are
$$
 (V_h,l V_h,l^2 V_h,\ (2L+\kappa)\,2lE(h)S(h)\mu_4(e_h)-L_4(l)J_h,\ -L_4(h)J_h).
$$
Also include the genuine individual singleton quartic row divided by its common physical **nonzero $m$**: its expressions use $L_3$ instead of $e_h$. $F_4=0$ at all these old rows. Finally include the unscaled sum of all seven original quartic rows and its full first clock mark. Thus the seven-by-five matrix has all 21 five-row determinants zero. These are true signed-rank consequences, not products of signed stage vectors.

Here is why the new marks can be computed without any hidden missing moment. On the seven early sites put $U=\prod_{h\in H}(Z-h)$. For any polynomial $f$, the true sums against $R_3,\ R_3F_3,\ R_3F_4,\ R_4$ are respectively
$$
 \mu_3(f\bmod UE),\quad \mu_3(L_3(f\bmod (Z-c)E)),\quad
 \mu_3(L_4(f\bmod E)),\quad \mu_4(f\bmod U).
$$
The support nodals annihilate the indicated inputs even under cross-height repeated clocks; the remainders have degrees at most $5,2,1,3$. Sums against $\delta,\delta F_3$ are $\Psi(f\bmod U),\Psi(L_3)f(c)$. These support identities and the monic remainders evaluate each actual clock-marked column, including the last quartic column with $F_4-L_4(h)$ at the two fourths. They do not assume a realization at any modular point.

## Pay the original degree drop before normalizing at infinity

Compactify to $\mathbb P^1_T\times\mathbb P^2_E\times\mathbb P^1_\kappa$. Each scalar matrix entry is affine in $\tau$; only the final cubic or two final quartic columns involve $\kappa$, there affinely. The first five cubic rows have degree at most one in $(\pi,C)$ and the last at most two; the first six quartic rows have degree at most one and the last at most two. These are checked in the original $K[\pi,C]$ ring (446 nonzero scalar terms). Each cubic minor therefore has degree bounds $(3,e,1)$ with $e=3$ or 4; the nominal quartic bounds are $(5,e,2)$ with $e=5$ or 6.

The coefficient of $\tau^5$ in each **original** quartic minor is zero, not just after reduction. The 7-by-5 matrix of the $\tau$ coefficients has exact rank four at all 84 original $K$ samples $(\pi,C)=(i,j)$ for $i,j\ge0,\ i+j\le6$ and $\kappa=0,1,2$. Its 21 minors have total $(\pi,C)$-degree at most six and $\kappa$-degree at most two. The triangular grid determines every polynomial of total degree at most six: restrict to $C=0$, divide the zero polynomial there by $C$, and iterate on $C=1,\ldots,6$. The three distinct $\kappa$ values likewise determine a quadratic. Thus all 21 $\tau^5$ terms vanish identically. Homogenize the true original quartics at degree **four** in $T$. This is not discarding a putative infinite reduction of an affine solution: the correctly homogenized actual degree-four forms themselves hold there after projective normalization. We use the conservative full $e=5,6$ grades, without any extra $E_0$ cancellation. The optional `heads.py` also checks the adjacent-mark top-$E$ two-row identities but is not a premise.

## A projective carrier covering every lift, including all three infinities

Use independently the two simple coefficient-field places $(p,q,u)=(1009,277,440),(786433,744278,156437)$. The original coefficient field is fixed, not selected according to the unknown tableau. All its used denominators are verified by full coefficient reduction. Prolong either valuation to the whole coefficient extension, adjoining the two fourth roots if necessary. Normalize each of $T,E,\kappa$ by an entry of least valuation. Homogeneous reductions remain nonzero in their respective projective factors. They must satisfy all 41 reduced minors.

Multiply the homogenized minors by every complementary monomial of target multidegree $(7,7,3)$. The resulting 4,398-by-1,152 matrix has exact rank 1,114. Every true projective evaluation at this degree annihilates its rows and is a **nonzero** functional (choose a nonzero coordinate of each projective tuple). Pick 38 monomials of degree $(6,6,2)$ such that their products by $h=T_0 E_0 K_0$ form a basis of this target quotient; row reduction explicitly finds them. If $h$ vanished at any true projective solution its entire evaluation functional would be zero, which is impossible. Thus all original affine $\tau,\pi,C,\kappa$ are **integral in every prolongation**. No lack of residue solutions at infinity was guessed from an affine eigensolver.

Replace each of the three factors in $h$ successively by $T_1$, by $E_1$ or $E_2$, and by $K_1$. Express these four products on the same 38 monomials in the target quotient. After the basis change by the $h$ products, every actual evaluation is a common eigenvector, with eigenvalues $\tau,\pi,C,\kappa$. The separating matrix $Z=M_\tau+3M_\pi+5M_C+7M_\kappa$ has squarefree characteristic and minimal polynomial of degree 38. A cyclic functional reconstructs polynomials for the four original coordinate matrices and each identity is checked as a full matrix, not just on one vector. Hence each true projective point must lie among the joint directions in degrees $(1,1,1,11,24)$ at 1009, and $(1,37)$ at 786433. It is unnecessary to infer that every carrier eigenvector represents a tableau or even a point of the original projective intersection.

## Restore the individual singleton and use only two actual fifths

The two original cubic rows at the pooled label $c$ and the $c$ singleton retain information lost by the 20 minors. With $\theta=\lambda_0+(7q-c)\lambda_1$, they read
$$
 \theta V_c-L_3(c)J_c+J_*=0,\qquad
 m\theta V_*+(1-mL_3(c))J_*=0 .
$$
Eliminating $\theta$ gives the **undivided** relation
$$
 J_*V_c=m\{L_3(c)(J_*V_c-J_cV_*)+J_*V_*\}.
$$
Both sides' displayed scalar coefficients are units on all 38 degrees at **each** proof place. This now fixes $m$ as the actual finite nonzero quotient in that same residue field. The proof does not require either original $\lambda_0$ or $\lambda_1$ to be integral.

The old $E,S$ values, fourth discriminant, $D$ and the two fourth $S$ values are units. Recover the old $R_3,R_2$ from the pooled $A_h/E(h)$ and $W_h/(E(h)S(h))$. In a feature containing $F_3$, the singleton contributes $A_*/E(c)$ or $W_*/(E(c)S(c))$ for the first power, and the second-power $R_2F_3^2$ contribution is the latter divided by $m$. The two actual fourth $R_3$ and $R_3F_3$ are determined by their remaining zeroth and first clock moments. Their two $R_3$ readings have unit quadratic norm. On those fourths $\delta=0$, so $R_2=BR_3/S$. No true ordinary output $b_i$ is divided.

Subtract all seven nonsource early contributions to the true $R_2$ Gram on $(1,h,F_3)$ from its model matrix $\mu_2$ on $(1,Z,L_3)$. The residual is supported solely on the two physical fifth rows, including if some individual weight is zero; hence its determinant must vanish. On every joint component it is a unit, computed over the whole monic fourth algebra and checked from actual strict prefixes in both fourth orders independently. This contradicts the tableau. The complete places do not rely on the exploratory prime 233, where one mass relation loses both coefficients.

## Reproduction

With python-flint 0.9, `python3 -Bu carrier.py` reconstructs the original two-variable row coefficients, 84 exact leading ranks, both full finite projective matrices and all joint coordinate operators (about 20 s). `python3 -Bu fibres.py` checks both degree-38 supports and every mass, spectral and Gram guard. `python3 -Bu direct.py` solves five **individual** old readings, reconstructs the literal eight-row strict prefix, compares all six cubic and seven quartic signed rows with whole-site marks, and takes the independent seven-feature Gram in both fourth orders. `python3 -Bu kernel.py` and `python3 -Bu stock.py LEAN EMPTY_DIR` check the finite field and dimension receipts, not an end-to-end native HasOrder statement.
