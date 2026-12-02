# Exactly one earlier stage has the signed-zero sink's abscissa, and their rooted profiles agree through grade six

Take a strict SDIRK tableau over any characteristic-zero field of ordinary order at least nine, width at most thirteen, true active dependency depth seven, ordinary cubic pure rank two, incoming singleton at height three, and signed first-pair parameter $\beta'=0$. **Exactly one earlier stage has the terminal shifted abscissa $I=7q$.** It is at height two, four or five. If its actual row is $j$, then
$$
 d'=\frac{b_{\rm sink}}2(e_{\rm sink}-e_j).
$$
Consequently every actual ordinary rooted feature of grade at most six takes the same value at $j$ and the sink. In particular $F_m$ agrees for $m\le6$. These equalities do not identify the actual row vectors, their individual weights or their grade-seven profiles. No earlier individual output is assumed live; we do not exclude a single match or the unrestricted width-thirteen method.

The [preceding sink proof](../sdirk-nine-seven-edge-third-signed-zero-sink-matches/README.md) proves that one or two earlier rows match, that each of heights $2,4,5$ supplies at most one, and that the true signed equation
$$
4G R_2=\eta\{[2l-(l-4)L_2(l)]R_2+3L_2(l)R_3\},\qquad l=I-h,\quad G=F_3-L_3(h),
$$
holds at each stage. Our goal is to remove the three possible double matches without losing a zero slope or a singular matrix. Work over the degree-sixteen ordered-donor field $K=\mathbb Q(q,u)$, $u,v=1\pm\sqrt2$, with $c=3q$. The original scalar field may be any extension.

## Shared physical rows

Use the [two-free-second calibration](../sdirk-nine-seven-edge-third-source-only-second-pair-curve/README.md) with the five **distinct** old shifts $h=u,v,x,y,c$, $U(Z)=(Z-u)(Z-v)(Z-x)(Z-y)$, $U_c=U(c)=w F_{3,c}\ne0$. Distinctness at $c$ is the [signed-zero original collision exclusion](../sdirk-nine-seven-edge-third-signed-zero-collided-second-excluded/README.md), not a genericity assumption. Write $S=DZ^2-YZ+\tau$ for the fifth nodal ($D\ne0$), $E$ for the monic fourth nodal, $B$ for the true affine fourth calibration of $S R_2/R_3$, and $\psi(P)=\mu_2(SP)-\mu_3(BP)$. For $h$ one of the first four, put $V=U/(Z-h)$ and
$$
 A=U_c\mu_3(EV)-w\mu_3(EL_3)V(c),\qquad
 d=U_c\psi(V)-w\psi(L_3)V(c).
$$
These equal the physical $E(h)R_3$ and $\delta=S(h)R_2-B(h)R_3$, respectively, multiplied by $U_cV(h)$. Thus $W=B(h)A+E(h)d$ reads the corresponding scaled $E(h)S(h)R_2$. At the singleton use $A=\mu_3(EL_3)$, $d=\psi(L_3)$, with common physical scale $F_{3,c}$. For $\mathcal V=[2l-(l-4)L_2(l)]W+3L_2(l)S(h)A$, each of the first four rows is the equation $-4L_3(h) W-\eta\mathcal V=0$; at $c$ it is $4[U_c-wL_3(c)]W-\eta w\mathcal V=0$. The latter is just a further factor $w$ times the literal singleton equation, not the reading of a zero $F_3$ at that stage.

All rows are linear in the coefficients of $E$. Multiplying $E$ by a scalar multiplies $A,W,\mathcal V$, not $d$, by that scalar. They are also affine in $\tau$ and $\eta$ separately, since $B$ is affine in $\tau$. None requires separating a fourth or fifth from any old clock to divide $E(h)$ or $S(h)$.

## The three univariate screens

For a matrix of four columns, a nonzero decomposable null vector $(a,b,c,d)$ has $ad-bc=0$. Thus every four-row determinant vanishes, and for any three rows their signed three-column cofactors $(a,b,c,d)$ satisfy this same identity. If those three rows have rank three, their cofactor line is the true null line; if their rank is smaller, all cofactors vanish. This necessary test never inverts a row pivot.

* **Heights four and five.** No second equals $I$, by the triple veto. Put $E=(Z-I)(Z-r)$, $S=D(Z-I)(Z-f)$, $B=b_*(Z-I)$. The extra factor of $B$ comes from the individually nonzero $R_3$ on the matching fourth. Since $S(I)=0$, the original $B(I)=0$ fixes the sum $s=x+y\in K$ by its affine unit slope, as in the preceding proof. Thus $y=s-x$ and $f=Y/D-I\in K$. On the five old rows $h-I\ne0$. After removing this single paid factor, $W=b_*A+(h-r)d$ and $S(h)$ in $\mathcal V$ is replaced by $D(h-f)$. The five rows act on $(1,r,\eta,r\eta)$ over $K[x]$. We take all five four-row determinants and all ten decomposability tests. In $K[x]$ they have the exact common divisor $[(x-c)(s-x-c)]^3$. It cannot vanish physically.
* **Heights two and four.** Set $x=I$ and $E=(Z-I)(Z-r)$. The true second's $A_I(r)$ must be zero because $E(I)=0$. Write this linear form as $a+d_0 r$ using its original values at $r=0,1$. Replace $E$ by $\widehat E=(Z-I)(d_0 Z+a)$. At every physical point $\widehat E=d_0 E$, *including* $a=d_0=0$; if $d_0=0$ but $a\ne0$ the original equation already fails. The four old rows $u,v,y,c$ therefore act on the nonzero product vector $(1,\tau,\eta,\tau\eta)$ after this substitution (the matrix may be identically zero on a singular fiber). Use its determinant and the four cofactor tests. Each is divisible by $(y-c)^7$ in $K[y]$; $y=c$ was genuinely ruled out.
* **Heights two and five.** Again $x=I$, now $\tau=I(Y-DI)$. The true second has $S(I)=0$ and hence $W_I(E)=0$, independently of any vanishing $E(I)$ or $R_2$. In the coefficient basis $(1,Z,Z^2)$ write this row as $W\cdot e=0$. The other four rows give $N\cdot(e,\eta e)=0$. For each of the three coordinate choices $k$, replace each pair of three-column blocks $n$ by the two columns $W_k n_j-W_j n_k$ ($j\ne k$). When $W_k\ne0$ the four resulting columns annihilate the genuine product of the two remaining projective coefficients with $(1,\eta)$; these two coefficients cannot both vanish. When $W_k=0$, each column pair is proportional as a column vector, and the resulting matrix has rank at most two. Thus its determinant and all three-row cofactor tests still vanish, including $W=0$. We keep all fifteen tests in $K[y]$ and each is divisible by the physically forbidden $(y-c)^7$.

These descriptions cover either ordering within each first, second, fourth or fifth pair. No unearned relation between raw $b$ and the higher $R_j$ was used.

## Transfer, including projective and arithmetic guards

The primary replay constructs every listed polynomial over $K$, verifies its actual degree and the exact division by the stated common factor before applying a place. The divided first determinants have degrees $13,13,19$. At each of $(p,q,u)=(233,85,86),(1009,277,440),(65537,3669,4081),(786433,744278,156437)$ all their leading coefficients are units, every original quotient coefficient is integral, and reduction coefficient by coefficient agrees with a separate modular construction. In each case the first divided determinant and the sum of the other divided tests have gcd one, with an explicit Bézout identity.

For an actual solution its free variable ($x$ or $y$) is algebraic over $K$ by the nonzero univariate determinant. It satisfies all **original divided** equations because the removed factors are nonzero on the tableau. For any extension of a designated valuation to this algebraic field, the unit leading coefficient and the integral coefficients make the variable integral. Its single finite reduction would therefore be a common root of the two coprime reduced equations. This argument uses no assumption that a legitimate root reduces away from $c$ or that every other polynomial in the family preserves its degree. Nor does it bound or reduce the secondary physical coordinates $r,\tau,\eta,e$ separately: each zero pivot and rank loss was already included in the original necessary univariate equations. This excludes all three double matches over characteristic zero.

Finally $d'$ is supported at the two remaining matching-clock stages, has $d'_{\rm sink}=b_{\rm sink}/2\ne0$, and has zero sum. This gives the asserted difference exactly, without dividing by $b_j$. Pairing it against any grade-at-most-six ordinary rooted feature is paid by order nine as in the preceding proof, so the two literal feature values coincide.

## Replay

`python3 -Bu certify.py` constructs the original $K$-polynomials, checks every divided coefficient at four split places, and verifies all twelve complete Bézout pairs (python-flint 0.9). `python3 -Bu direct.py` uses actual five-coordinate systems for $E R_3$ and $\delta$ rather than the cardinal formulas, with independent Volterra primitive integration. At two places it interpolates every necessary polynomial from individual mass solves, checks an unused sample, the reversed pair assignment and all divided Bézout inputs. The latter uses only samples with invertible marked mass calibration; it is a control, not the original proof. `python3 -Bu kernel.py` regenerates the portable finite arithmetic statements; `python3 -Bu stock.py LEAN EMPTY_DIR` checks the statements and their public imports. The physical theorem is a written/exact-arithmetic result.
