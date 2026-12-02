# A height-four stage cannot be the signed-zero sink's earlier mate

Consider a strict SDIRK tableau over a characteristic-zero field, of ordinary order at least nine, width at most thirteen, exact active depth seven, ordinary cubic pure rank two, incoming singleton at height three, and signed first-pair parameter $\beta'=0$. **Neither height-four stage can match the terminal shift.** This is a statement about the physical stages, without assuming that their output weights are nonzero, exhibit any symmetry, or coincide. This packet treats only the fourth placement; the [height-two](../sdirk-nine-seven-edge-third-second-sink-match-excluded/README.md) and [height-five](../sdirk-nine-seven-edge-third-fifth-sink-match-excluded/README.md) exits are independent.

The aim is to constrain the two unknown second clocks using the genuine six equations on three still free parameters: the other fourth shift, the fifth constant, and the signed coupling. A small determinantal projection puts their sum into an integral extension for each proof place. A separate product-leading test then puts their product into the **same** integral extension. We retain the three projective boundaries before testing the true physical quartic.

## Original coefficients and physical equations

Write $I=7q$, $c=3q$, $u,v=1\pm\sqrt2$, $K=\mathbb Q(q,u)$ of degree sixteen. Put $s=x+y$, $p=xy$ for the actual height-two shifts $x,y$. The five old shifts $u,v,x,y,c$ are pairwise distinct by the [original signed-zero old-clock exclusion](../sdirk-nine-seven-edge-third-signed-zero-collided-second-excluded/README.md). Assume a height-four match. The monic fourth nodal must be $E=(Z-I)(Z-r)$. Keep $r$ free, including special coefficients; the fifth nodal $S=DZ^2-YZ+\tau$ has genuinely free $\tau$. The [old head](../sdirk-nine-seven-edge-third-signed-zero-unique-sink-match/README.md#shared-physical-rows) supplies $D,Y$ and the affine calibration $B$ from the original moments. No division by $S$, $E$, $D$ or a physical output weight is needed in the new equations.

Use exactly the [old five unclipped cubic equations and the whole first mark](../sdirk-nine-seven-edge-third-fifth-sink-match-excluded/README.md#six-symmetric-physical-rows-including-the-resolved-collision), only now evaluate their original nodals at the free $r,\tau$ just specified, **not** with the height-five-root specialization. On the first five sites put $h=h_i$, $l=I-h$, $U=(Z-u)(Z-v)(Z-x)(Z-y)$, $g_i=U(c)[U/(Z-h)](h)$ at its four roots and $g_c=U(c)$. Use the original signed identity
$$
 4(F_3-L_3(h))R_2
 =\eta\{[2l-(l-4)L_2(l)]R_2+3L_2(l)R_3\}
$$
multiplied by $g_i E(h)S(h)$. Here $N=A/\gamma-\mathrm{Id}$, $R_k=b^\mathsf TN^k$, $F_k=N^k\mathbf1$, and $L_k$ is the corresponding scalar model. The old cardinal equations give $g_iE R_{3,i}$ and $g_i(SR_{2,i}-BR_{3,i})$, whence $g_i E S R_{2,i}$ without a mass pivot. Add the whole seventh-site summed mark with multiplier $h l S$ as in the [original six-equation construction](../sdirk-nine-seven-edge-third-source-only-second-pair-curve/README.md). This mark sums over all seven nonsource sites through height four; it does not treat the last two as additional old cardinal rows. The unique mate theorem gives a **finite** scalar $\eta$ in the original coefficient field; it need not initially be integral at a proof place.

The resulting six equations are trilinear in $(r,\tau,\eta)$. Resolve false old-clock collisions before reduction. Let $T_h$ be the eight coefficients of the corresponding old equation in these three parameters, and $\phi=(x-c)(y-c)=c^2-cs+p$. Divide $T_u,T_v$ by the physically nonzero $\phi$. For the two seconds set $V_x=U/(Z-x)$ and use
$$
 \frac{T_x+V_x(c)T_c}{x-c}=A+xB_0,\qquad
 \frac{T_y+V_y(c)T_c}{y-c}=A+yB_0.
$$
The four lines at $u,v,x,y$ are the original cardinal rows before these operations. In $K[s,p][X]/(X^2-sX+p)$ set $x=X$, $y=s-X$. All eight first-row divisions at each of $u,v$ are exact. At $x$, multiply the numerator by $y-c$, then divide both coefficients exactly by $\phi$ in $K[s,p]$; the conjugate verifies the $y$ formula. The true $x\ne y$ makes $A,B_0$ separate equations. This constructs polynomial, not rational, sections valid at a collided reduction. The row order is $T_u/\phi,T_v/\phi,A,B_0,T_c,$ whole mark. The eight columns are $r^i\tau^j\eta^k$ in lexicographic $(i,j,k)\in\{0,1\}^3$ order.

## A trilinear projection with degree paid in the original field

For any four source rows $J$ let $f=(f_i)_{i\in J}$ be the four trilinear forms. On variables $(x_0,y_0,z_0)=(r,\tau,\eta)$ and independent capital letters, form the determinant of evaluation rows
$$
 f(x_0,y_0,z_0),\quad f(X,y_0,z_0),\quad f(X,Y,z_0),\quad f(X,Y,Z).
$$
Subtract consecutive original rows and factor their formal differences $X-x_0,Y-y_0,Z-z_0$. Subtract $x_0$ times the first derivative row from the original first row. The resulting determinant has rows $f(0,y_0,z_0)$, $\partial_1 f(y_0,z_0)$, $\partial_2 f(X,z_0)$, $\partial_3 f(X,Y)$. These are identities of polynomials; we divide by no value of an unknown parameter. At a common finite physical point the original evaluation determinant is the zero polynomial in the new capitals. The three factored linear polynomials remain nonzero polynomials in those capitals, so the divided determinant is identically zero there.

Expand in the six unbarred powers $y_0^a z_0^b$ with $0\le a\le1,0\le b\le2$ and six barred powers $X^kY^d$ with $0\le k\le2,0\le d\le1$. The fixed integer monomial templates for all seventy four-column minors confirm this support. If $D_J$ is this six-by-six coefficient matrix, $H_J=\det D_J$ must vanish: the vector of unbarred powers has entry one. This is a necessity only, independent of any smoothness, simple common roots, or expected pencil rank. Addition of a scalar multiple of one chosen source form to another leaves each coefficient of $D_J$ unchanged by determinant multilinearity.

Each coefficient of $D_J$ is a sum of products of four row entries, one from each chosen form, and the coefficient of $y_0^a z_0^bX^kY^d$ has exactly $a+d+1$ entries with fifth exponent $j=1$, the extra one from $\partial_2$. Thus each product in $H_J$ uses each of four rows six times and uses twelve entries with $j=1$. The original maxima (total $(s,p)$ degree, $p$ degree) for $j=0$ and $j=1$ are respectively

|row|$j=0$|$j=1$|
|---|---:|---:|
|$T_u/\phi,T_v/\phi,T_c,$ whole mark|$(2,1)$|$(1,1)$|
|$A$|$(4,3)$|$(3,3)$|
|$B_0$|$(4,2)$|$(3,2)$|

Additionally at $(s,p)=(t,\zeta t)$ the leading $t^{4-j}$ coefficients of $A+\zeta B_0$ are **all zero in $K[\zeta]$**, checked for all eight entries. In $J=0123$ both source rows are available, so replacing $A$ by that sum lowers its $t$ bound by one. This does not lower its separate $p$-degree bound.

Put $F=H_{0145}$ and $G=H_{0123}$. The total and $p$ degree bounds of $F$ are $6(2+2+2+2)-12=36$ and $24$. For $G$ they are $6(2+2+3+4)-12=54$ and $42$. Thus
$$
 \deg_s\operatorname{Res}_p(F,G)\le
 42\cdot36+24\cdot54-24\cdot42=1800.
$$
Indeed setting $p=sz$ in the Sylvester resultant introduces the factor $s^{24\cdot42}$ and the transformed coefficients have degrees at most $36,54$. The exact $p$-degrees assumed in that scaling identity are attained at both proof places below, hence in $K[s,p]$. The polynomial identity covers $s=0$.

## Cover every reduction, not only a split sample

At each simple place $(p_{\rm res},q,u)=(233,85,86),(65537,3669,4081)$ all 300 original coefficient entries with their monomial labels are integral, and direct reduction agrees with an independent rebuilding of the six rows. These are the two [ordered donor-field places](../sdirk-nine-seven-edge-third-source-only-signed-zero-finite-pairs/README.md) on the same abstract $K$. They do not require selecting a real embedding or requiring the full tableau to split. The displayed resultant attains degree **1800** at both places, with its factors retaining their exact $p$-degrees 24 and 42. The original leading coefficient in $s$ is a unit. A true finite common point gives an original resultant root (including a fibre where one polynomial vanishes identically), so its $s$ is algebraic and integral at every extension of either place.

For a fixed integral $s$, the $p$-leading polynomials of $F$ and $H_{0134}$ have degrees $12,18$ in $s$ in the residue field and are coprime with explicit Bézout coefficients. Their original $p$-degree bounds $24,30$ are both attained. Therefore at least one original equation in the genuine finite product $p$ has a unit leading coefficient and integral lower coefficients at the same extended place. It forces $p$ to be algebraic and integral there as well. This argument excludes any lost product at infinity without assuming a generically finite family after reduction.

Now reduce all fifteen $H_J$. In the residue field, take the resultant of $F$ with $G$ and with two specified linear combinations of the other gates (the combinations are in `original.py`). Their respective $s$-degrees are $1800,1584,1800$; their joint gcd is squarefree of degree 120 at both places. Its factor degrees are $1,2,3,114$ at 233 and $1,2,4,5,8,22,78$ at 65537. These 120 degrees describe the residue cover, not the number of original admissible sums. Over every full factor field the affine $p$-gcd of all fifteen gates is linear. We obtained integrality of $p$ **before** using that fact.

At the resulting joint $(s,p)$, normalize each of the three homogeneous pairs for $r,\tau,\eta$ independently by an entry of least valuation. Their reductions and their two-factor Segre products are nonzero. Regard the six equations as a projective $\eta$ pencil $M$ on $w=(1,\tau,r,r\tau)$, padded homogeneously when either pair goes to infinity. The fifteen four-row determinants vanish. Each triple has a signed four-cofactor vector $v$; $v_0v_3-v_1v_2=0$ since a nonzero cofactor vector spans the true Segre line, and a zero vector gives the same necessary condition. The fifteen degree-four and twenty degree-six binary forms have a linear affine gcd and at least one nonzero full leading coefficient at each fibre. Thus the reduction of $\eta$ cannot be infinite. At its only finite value, $M$ has rank three and its unique null line has $w_0\ne0$. Both remaining pairs then have nonzero affine coordinate, which proves $r,\tau$ integral at this very place. This covers all directions, including zero or coincident original coefficients; we have not assumed an invertible individual tap.

## Genuine quartic contradiction

Use the [four-column signed quartic test](../sdirk-nine-seven-edge-third-second-sink-match-excluded/README.md#two-actual-physical-tests-on-the-regular-directions). The nonzero signed discrepancy $d'$ is supported on the earlier terminal mate and the sink, neither among the old five rows. The physical signed pure quartic space has dimension four; its restriction to those five rows therefore has dimension at most three. In particular the four true columns $H_3,lH_3,H_4,b\odot(F_4-L_4(h))$ must have rank at most three there, $H_i=R_i^\mathsf T-L_i(l)b$. The old $F_4=0$ and $R_2=L_2(l)b$ express the cleared rows entirely via $g_iE R_{3,i}$, $g_i E S R_{2,i}$ and $g_iR_{4,i}$, with no $b_i,L_2(l),E,S$ division. In `quartic.py` the second rows are obtained as $T_0+xT_1,T_0+yT_1$. The original $x\ne y$ lets us use $T_0,T_1$, which are polynomials in $s,p,r,\tau$ in the original coefficient ring. Consequently the five four-row determinants on $u,v,c,T_0,T_1$ must all vanish. At the complete joint $(s,p,r,\tau,\eta)$ reconstructed in every field above, **all five are nonzero**. Even one selected full place would contradict the original tableau; both give that contradiction separately.

With python-flint 0.9, run `python3 -Bu original.py` (original divided coefficients, degree guards, two complete projections), `python3 -Bu fibres.py` (all joint projective directions and true quartic minors), `python3 -Bu direct.py` (60 individual seven-site calibrations per place; a distinct 24-square coefficient multiplier; the opposite fifth-parameter pencil; and individual five-site quartics under both actual second orders in the splitting fields, through absolute degree 156), and `python3 -Bu kernel.py` (regenerate the finite certificates). `python3 -Bu stock.py LEAN EMPTY_DIR` compiles the 73 finite checks in a separate public consumer. These finite calculations supplement the written RK and valuation proofs, not an end-to-end native theorem from `HasOrder`.
