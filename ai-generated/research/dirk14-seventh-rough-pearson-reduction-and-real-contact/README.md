# The seventh terminal rough stage: a single integration identity and a certified real contact

At the two previously certified six-rough scalar geometries the two seventh-site compatibility polynomials have no common root. Simply searching their determinants for a sign change misses the new example here: the seventh diagonal coefficient enters **squared**. We derive a one-equation test that is necessary and sufficient away from an explicit rank degeneracy. Varying the [matched-compensator scalar family](../dirk14-six-before-measured-matched-compensator-order-thirteen/README.md) gives a certified real root. All five original projected identities hold there, but the seventh abscissa is not one of the available compensators. Consequently this packet does not construct a twenty-stage method of order fourteen.

## 1. What the seventh-stage test asks

Use the reverse coordinate $x=(1-c)/d$, the earlier measured abscissa $v=(1-m)/d$, the sixth rough abscissa $u$ in reverse coordinates, and its pole $r$. Write $M$ for the sixth-site moment functional of the six-rough construction; its individual scalar moments are $N_j$. For an admissible candidate seventh clock $t$ off the virtual quartic, let $M_t$ be the seventh-site moment functional obtained by the cardinal recurrence. Thus $M_t((X-t)p)=M(p)$ for $p$ divisible by $X$ in the degrees used below. Put $R=X-r$, $\Lambda(p)=M(Rp)$ and $\Lambda_t(p)=M_t(Rp)$. Each use of the shift identity below has the required vanishing at the origin.

The five original seventh-site equations seek constants $l,\beta,L$ with
$$
 \Lambda_t(q)=l\Lambda_t(q')+\beta\Lambda(q')+Lq(v)
 \tag{1}
$$
for $\deg q\le7$, $q(0)=q'(0)=q'(v)=0$. Indeed the five independent primitives of $X^{j+1}(X-v)$, $0\le j\le4$, form a basis. The first two output coefficients in (1) are written in the basis with affine multiplier $l+\beta(X-t)$, so $l$ is its value at the proposed new site. The amplitude at $v$ is unrestricted. Let $h=X^2(X-v)^2$. On $h\mathcal P_3$, $q(v)=0$ as well, and (1) reduces to four scalar identities without $L$. Those four suffice: $h\mathcal P_3$ is the kernel of the single evaluation at $v$ in the five-dimensional space, and $v\ne0$, so the remaining identity determines $L$.

## 2. The two old identities determine the new clock

The actual sixth-stage compatibility and the actual measured-stage compatibility give two quadratics $S,T$ and a measured coefficient $a_v$ such that
$$
 M(Rq)=M(Sq'),\qquad
 q(v)=a_v q'(v)+M(Tq') \quad(q\in X^2\mathcal P_4).
 \tag{2}
$$
These are discrete integration-by-parts identities, not new order hypotheses. To see (2) directly, use the preceding moments $M^{(5)}_j=N_{j+1}-uN_j$ for $j\ge1$. If the sixth four-column coefficients are $A,B,C,r-u$, substitute this recurrence in the sixth scalar equation and multiply by $j+1$: the first identity on $q=X^{j+1}$ has $S=A+B(X-u)+CX(X-u)$. Likewise if the clean coefficients are $a_v,B_v,C_v,D_v$ on $v^j,N_j,M^{(5)}_j,M^{(5)}_{j+1}$, then $T=B_v+C_v(X-u)+D_vX(X-u)$. Here $1\le j\le5$, precisely the required degrees.

Assume $T(r)\ne0$ and the following quadratic has nonzero leading coefficient $k$. Define $t_0$ by its second root:
$$
 S-\frac{S(r)}{T(r)}T=k(X-r)(X-t_0). \tag{3}
$$
Both $q$ and $q'$ vanish at $v$ on $h\mathcal P_2$, so (2) and (3) yield
$$
 \Lambda(q)=k\Lambda((X-t_0)q')\qquad(q\in h\mathcal P_2). \tag{4}
$$

Suppose (1) holds for a regular $t$. Apply it to $(X-t)q$ for $q\in h\mathcal P_2$, then to $q$ itself to eliminate $\Lambda_t(q)$. The product rule and (4) give
$$
 0=l^2\Lambda_t(q')+
 [l(1+\beta)+k(1-\beta)t_0-\beta t]\Lambda(q')
 +[\beta-k(1-\beta)]\Lambda(Xq'). \tag{5}
$$
Here regular means that the three functionals in (5) are independent on $h\mathcal P_2$; their ordinary $3\times3$ determinant is computed on $h,hX,hX^2$. It follows that $l=0$, $\beta=k/(1+k)$ and $t=t_0$. No positivity is used. If $k=-1$, the regular case is impossible.

Conversely, suppose $k(1+k)\ne0$, $t_0$ is admissible, and set $l=0$, $\beta=k/(1+k)$. Equation (4) and the product rule give (1) on $(X-t_0)h\mathcal P_2$. The remaining independent equation on $h\mathcal P_3$ is just
$$
 \Lambda_{t_0}(h)-\frac{k}{1+k}\Lambda(h')=0. \tag{6}
$$
Thus (6) suffices without requiring the rank condition; the rank condition is needed only for the converse direction that forces the new diagonal to vanish. This explains the double contact of the unreduced determinants and supplies a direct way to find the clock. No assertion is made about singular $t$ in general.

## 3. Exact real solution and the remaining stage-budget obstruction

Impose (6) alongside the predecessor's seventeen equations, allowing $a$ to vary. A joint eighteen-variable real contraction of radius $10^{-140}$ has determinant approximately $-4.2113771\cdot10^{-25}$, and yields
$$
 (a,b)\simeq(0.000711332477125273,\ 0.0632356360981626),
 \quad t_0\simeq1.107251871179,\quad 1-dt_0\simeq0.3643726711088 .
$$
The regularity determinant in (5) is about $-0.00412605539831$. The recovered slope $\beta\simeq0.1983666512869$ and measured amplitude $L\simeq-1.709779419978$ satisfy all five equations; the first three projected rows are independent. Beyond (5), this site is the only possible seventh site even among the rank-exceptional candidates **for these scalar and terminal data**: the two original minors have respectively degrees at most four and five, their known common factor is $X-t_0$, and the two quotient polynomials have a nonzero padded resultant, about $3.77108\cdot10^{-58}$.

Reconstructing the six-rough twenty-stage tableau at this point gives an ordinary order-thirteen DIRK, independently checked on all 20,299 original trees with outward error below $6.12\cdot10^{-99}$. Its residual in $\mathbf b^\top C^6A\mathbf c^{\odot6}-1/98$ is approximately $1.30291633\cdot10^{-7}$. The two still-available compensating stages are at $0.2427373958080$ and $0.7938664704006$. The forced seventh site is more than $0.12$ away from either; the monic compensator cubic there is $-0.01312318644$ to the shown precision. It cannot be inserted as an existing compensator. This is a real, nonaliased solution of the projected seventh-stage problem, not of the full order-fourteen realization.

Run `python -B ninegate.py` for the real root, identities and coefficients. Run `python -B replay.py` for the cofactor resultant, fully reconstructed physical tableau and original-tree verification. The predecessor is pinned and its files are verified before import; the replay supplies the new certified parameter and its isolated real root brackets to the unchanged physical construction. Python 3 and python-flint 0.9.0 suffice. This is a mathematical proof and outward exact-arithmetic replay, not a Lean-native result.
