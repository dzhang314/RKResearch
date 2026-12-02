# The signed cubic comparison column cannot vanish

Let a strict SDIRK tableau over a characteristic-zero field have ordinary order at least nine, width at most thirteen, exact active dependency depth seven, ordinary cubic pure rank two and its incoming singleton at height three. Suppose its signed first-pair parameter $\kappa=\beta'$ is nonzero. Write $N=A/\gamma-\mathrm{Id}$, $h=N\mathbf 1$, $I=7q=1/\gamma-2$, $l=I-h$ and $R_i=b^\mathsf TN^i$. The usual normalized scalar models are $L_i$. The actual signed vector
$$
 V_i=3\big[L_2(l_i)R_{3,i}-L_3(l_i)R_{2,i}\big]
$$
**is nonzero.** This is not yet independence of $V,lV$; a nonzero vector concentrated on one abscissa is a separate case. No restriction on individual output weights or on signs is assumed. The prior [parameter-zero closure](../sdirk-nine-seven-edge-third-signed-zero-excluded/README.md) can supply the hypothesis $\kappa\ne0$ on this chart. No other rank, singleton position, or active depth is treated here.

Our aim is to show that an identically zero column fixes not only the fifth and fourth abscissae but also both free second abscissae. The first two facts come from genuine higher-row weights, **not** from the original output weights. The second pair requires the signed discrepancy itself at the physically live sink. Once all these sites are fixed, the original ordinary square at the two fifth stages gives a contradiction.

## If $V=0$, three pairs become fixed

The [old signed cubic identities](../sdirk-nine-seven-edge-second-slack-fifth-singleton-excluded/README.md#the-unknown-b-can-be-eliminated-without-dividing-by-it) give, writing $L=L_2(l)$ and $d'=R_2^\mathsf T-Lb$,
$$
 2l(2L+\kappa)b=[4l+\kappa(l-4)]R_2-3\kappa R_3,
 \qquad
 2l(2L+\kappa)d'=\kappa V .
$$
Transposes are suppressed in the coordinate identities. The second follows from the first and $2l-(l-4)L_2(l)=-3L_3(l)$. At the two individually live reverse first donors, let the different reflected shifts be $a,b_*$; they are nonzero, and $\kappa=1+2a-a^2=1+2b_*-b_*^2$. Thus $2L_2(l)+\kappa=(l-a)(l-b_*)$. If $V=0$, the signed discrepancy is supported on the three labels $0,a,b_*$. It annihilates the ordinary degree-two scalar probes, so its total on **each** label is zero by the three-point Vandermonde. On the sink $d'_{\rm sink}=b_{\rm sink}/2\ne0$, hence some earlier stage has $l=0$, i.e. $h=I$. We have not inferred that its individual original weight is nonzero.

The [source-only third-singleton theorem](../sdirk-nine-seven-edge-third-zero-beta-dirty-fifth-excluded/README.md) supplies five pairwise distinct old nonsource shifts $u,v,x,y,c$, $u,v=1\pm\sqrt2$, $c=3q$, using the [regular old-clock collision exclusion](../sdirk-nine-seven-edge-third-signed-regular-collided-second-excluded/README.md). It also gives nonzero individual $R_2$ at the two fifth stages, nonzero individual $R_3$ at the two fourths, and the fifth nodal $S(Z)=DZ^2-YZ+\tau$ with $D\ne0$; $D,Y$ are the specified affine functions of $s=x+y$. At a fifth, $R_3=0$, so $V=0$ gives $L_3(l)=0$. The two reflected fifth shifts are different, hence they are the two roots other than a missing root $z$ of
$$
 C(Z)=6L_3(Z)=Z^3-6Z^2+3Z+4 .
$$
Their forward sum and product are $m=2I-6+z$, $t=I^2-I(6-z)+z^2-6z+3$. Thus $Y(s)=mD(s)$ and $\tau=D t$. The slope is a nonzero element of the original marked field (checked below), fixing $s$.

Use the [true fourth interpolation](../sdirk-nine-seven-edge-third-source-only-second-pair-curve/README.md): the polynomial $B(Z)$ is affine and $\delta_i=S(h_i)R_{2,i}-B(h_i)R_{3,i}$ vanishes at both fourths. Since $6D L_3(l)=S(h)(l-z)$ holds identically, the whole comparison column satisfies
$$
 2D V=K(h)R_3-(l-z)\delta,\qquad
 K(h)=6D L_2(I-h)-(I-h-z)B(h).
$$
This polynomial equality involves no division at a fifth or at any old site. On the two fourths $\delta$ is zero and both individual $R_3$ are nonzero. Thus both different fourth shifts are roots of $K$. The leading coefficient of this quadratic and $K(I)$ are nonzero in the marked field. Consequently its monic normalization gives **the entire fourth pair**, and neither fourth can be the earlier terminal-clock mate.

The two sixths have nonzero reflected shifts $a,b_*$; neither fifth has reflected shift zero since $C(0)=4$. The source, first pair and third singleton have forward shifts $0,u,v,3q$, none equal to $7q$: $q$ has degree eight over $\mathbb Q$ whereas the first pair has degree two. The earlier mate proved above must therefore be one second, **without needing an earlier signed-zero mate theorem**. The other second is $s-I$. We retain both orders and do not equate any original weights.

## Original-field square at the two genuine fifths

Use the [ordered head field](../sdirk-nine-seven-edge-third-source-only-signed-zero-finite-pairs/README.md) $K_0=\mathbb Q(q,u)$ of degree sixteen. The cubic $C$ has no rational root (test the integer divisors of 4), so it is irreducible over $\mathbb Q$ and over $K_0$: a root in $K_0$ would give a degree-three subfield of a degree-sixteen field, and any reduction of a cubic into positive-degree factors over a field has a linear factor. Hence the field $K_0(z)$ of degree 48 covers **every** choice of a missing fifth root. No purported solution over a particular real embedding is restricted to a different root by this construction.

The original reconstruction in `sym.py` operates over $K_0[z]/C$. After fixing $s$ as above it reconstructs $K,E=K/\mathrm{lc}(K)$ and $S$ and checks their genuine nonzero and separation guards. On the five old sites define $F_3=(0,0,0,0,U(c)/w)$, where $U$ is the four-old-site nodal and $w=\mu_4(U)/\mu_7(1)$. Use the [five old individual cardinals](../sdirk-nine-seven-edge-third-source-only-second-pair-curve/README.md) to obtain $R_3$ from $E R_3$ and $R_2$ from $\delta+B R_3$. The old nodal denominators and all needed $E,S$ values are checked in the original field, rather than inferred from diagram depth. In the **entire** monic fourth quadratic algebra subtract the five old contributions to both $R_3$ and $R_3F_3$ on the tests $1,h$. These determine the two fourth readings separately. At a fourth, $R_2=BR_3/S$. The inverses of the fourth gap, both fourth $R_3$ readings and $S$ are all checked in the full quadratic algebra, hence on both roots even if it splits. The trace returns the sum of the two physical contributions.

For the three features $v=(1,h,F_3)$ with scalar profiles $\bar v=(1,Z,L_3)$ form the matrix
$$
 M_{ij}=\mu_2(\bar v_i\bar v_j)
       -\sum_{\text{seven old and fourth}} R_{2,k}v_{i,k}v_{j,k}.
$$
These are actual ordinary rooted products of total grade at most $2+3+3=8$, allowed by order nine. The ordinary source-only defect makes the source $R_2$ zero; higher than the fifths $R_2=0$ by height. The two remaining physical fifths can contribute at most two rank-one matrices, so $\det M=0$ is necessary. But the computed determinant is **nonzero in $K_0(z)$**.

For transparency the original coordinates also reduce coefficient by coefficient at $(p,q,u,z)=(233,85,86,189)$ and $(65537,3669,4081,46397)$. At each place the degree-sixteen primitive element for $K_0$ and the missing-root cubic have simple prescribed residues; Hensel lifting embeds the abstract fields and every physical extension admits a valuation prolongation. The elementary equation for $s$ has unit slope (and integral coefficients), the scaled fourth quadratic has unit leading coefficient, and all denominators in each original trace calculation are units there, verified by a complete second calculation in the two-dimensional residue algebra. The forced second sums are $14,7006$ respectively; the fourth quadratic at $I$ is $174,52534$; the two reductions of the actual Gram determinant are **69 and 53314**. No exhaustive search through split-prime samples, nor a residue exclusion at an arbitrarily chosen second coordinate, is being substituted for original-field arithmetic.

`python3 -Bu sym.py` (python-flint 0.9) runs the original degree-48 trace, integral coefficient comparisons and both residue controls. `python3 -Bu direct.py` instead recalibrates by Volterra primitives, literal seven-site mass interpolation and **individual** fifth residual weights and cubic-weighted readings in all eight second, fourth and fifth pair assignments at each prime. Its scaled fifth square exactly reproduces both determinant residues. `python3 -Bu kernel.py` regenerates the small finite arithmetic receipts; `python3 -Bu stock.py LEAN EMPTY_DIR` checks their independent public imports. The general RK implication and the original-field trace are written/exact computations, not yet an end-to-end native `HasOrder` theorem.
