# A surviving four-recipient donor has algebraic clean clocks and finitely many quadratic-defect shapes

**Theorem.** On the real maximal-fifteen-clock neutral aligned late-surplus, head-one, single-clock-second-adjoint nineteen-stage ERK12 chart, assume an interior donor attains only four recipient abscissae. Across all such tableaux there are at most **67,740 candidate unordered triples** of exterior clean abscissae. In particular, all three are algebraic over the fixed Lobatto field. After choosing such a triple, its chronology and its projective grade-five defect values, the quadratic polynomial $P$ of the forward stage defect on the five dirty abscissae is fixed **up to one overall scalar**. There are only finitely many such projective shapes in total. The count is an upper bound on candidates, not a count of methods; neither the amplitude nor the remaining unknown dirty abscissae are proved finite here.

By the [dirty-half and chronology result](../erk12-late-surplus-one-adjoint-fifteen-clock-quartet-dirty-half/README.md) only the first two positive fixed donors can be the quartet, and all three exterior clean points appear before the second donor. Let $A,B$ be these first two different interior abscissae. The quartet's sole fixed recipient $f$ can be zero if the donor is $t=A$, or $0,A$ if $t=B$. The two-fixed case requires $t=B$ and fixed pair $0,A$.

## Nonzero one-parameter eliminants, allowing constant affine marker factors

In the one-fixed case let the monic cubic $G_l$ on the three unknown clean roots have quadratic coefficient $l$. The two degree-five polynomial moments make $G_l=G_0+lG_1$ with monic cubic $G_0$ and monic quadratic $G_1$: the two-by-two determinant of the moment equations for the coefficients of $1,X$ is a unit, as verified from the formulas in the [middle-quartet proof](../erk12-late-surplus-one-adjoint-fifteen-clock-middle-quartet-exclusion/README.md). Let $u_1,u_2,u_3$ be the roots in a chosen order, $F(X)=XD(X)$ for the fixed marker. For the projective affine factor $L(X)=c+eX$, represent the three values of the actual complementary grade-five pure up to common scalar by
$$
   H_i=F(u_i)\prod_{j\ne i}L(u_j).
$$
At true candidates $L(u_j)\ne0$ for all three. The projective point $[c:e]=[1:0]$ is retained, not discarded as a pole at infinity.

Let $w_i$ be the four-node cardinal integral weight at $u_i$. After multiplying by the common nonzero denominator $\Delta=\prod_i(u_i-f)\prod_{i<j}(u_i-u_j)$, put $E=\Delta\sum_iw_iH_i$. This is polynomial in the ordered roots of total degree at most 13 and homogeneous of degree two in $(c,e)$. Indeed $\Delta w_i$ has degree at most five: after cancelling the cardinal denominator, three node factors remain, and its integral numerator contributes degree at most two in the other two roots. $H_i$ contributes at most eight.

The [original stage equations](../erk12-late-surplus-one-adjoint-fifteen-clock-first-two-quartets-excluded/README.md#use-the-actual-stage-equations-at-their-first-physical-occurrences) supply two determinant polynomials, according as two clean labels or all three occur before $A$. Substitute the $H_i$ for the pure values. For the two-early chronological order the determinant $C_2$ has degree at most 19 in the three roots and is homogeneous of degree two in $(c,e)$. Its rows have root degrees at most four, thirteen and two. For three early labels $C_3$ has degree at most 44 in the roots and is homogeneous of degree six in $(c,e)$: the three amplitude columns have degree at most six each, the three correction columns at most nine, eight and nine. These bounds allow all permutations; they use just the explicit degree-two amplitude primitive matrices.

For $j=2,3$, take the homogeneous resultant of $E$ and $C_j$ in the projective factor coordinates $(c,e)$, then multiply over the six orderings of the three roots. This product is symmetric, hence a polynomial in the coefficients of the monic $G_l$, which are affine in $l$. A symmetric polynomial of root degree $d$ has expression of weighted degree at most $d$ in elementary symmetric functions, hence ordinary degree at most $d$ after this substitution. The two resulting univariates have degrees at most
$$
 6(2\cdot13+2\cdot19)=384,\qquad
 6(6\cdot13+2\cdot44)=996.
$$
An actual compatible chronology forces the corresponding product to vanish. For each of the 45 one-fixed choices the checker exhibits **one** specialization $l=-1$ or $0$ at the good fixed-field place where both products are nonzero. Indeed all three roots are simple and avoid the fixed nodes; after dehomogenization $E$ has retained degree two so has no root at infinity, and at both its roots every chronological permutation has an invertible original matrix. This is not interpolation or inference about typical numerical behavior: one nonzero reduction proves nonidentity of the characteristic-zero eliminant. Actual $l$ need not itself have good reduction at this place. Nor are potential bad specializations of $l$ omitted: the polynomial resultant is *necessary even at them*. For a genuine triple, $E$ cannot be identically zero as a homogeneous form: taking $L$ to vanish at $u_i$ leaves just its nonzero $i$th summand. Thus each triple has at most two admissible projective affine directions, including any constant one.

For two fixed recipients, the two used exterior roots are the known quadratic pair and only the third clean abscissa $z$ varies. Their true annihilation determines $L$ up to scale by the [fixed-pair formula](../erk12-late-surplus-one-adjoint-fifteen-clock-middle-fixed-pair/README.md). Clear the sole moving denominator by taking the two fixed clean values multiplied by $L(z)$ and the third equal to $F(z)$. The two- and three-early determinant degrees in $z$ are bounded by the same 19 and 44. The product over six orders is nonzero at the explicit $z=2$ probe in all twenty configurations, hence is nonidentically zero. This gives at most $6(19+44)=378$ possibilities. The count above is $5\cdot996+40(384+996)+20\cdot378$: a quartet at the first donor necessarily has all three clean labels before it. This deliberate overcount needs no assumption that different configurations give different triples.

## The first two actual clean stages determine the amplitude direction

Write $u,v$ for the first two distinct clean abscissae in physical order and $h_u,h_v$ for their nonzero complementary defect values. Both occur before $A$. For $I_j(z)=\int_0^z x^jP(x)\,dx$ the actual first two chronological rows give
$$
 I_1(u)=0,\qquad h_u[I_2(v)-u I_1(v)]-h_v I_2(u)=0 .
$$
These are linear functionals on the three coefficients of $P$. The determinant of $I_1(u),I_2(u),I_2(v)-uI_1(v)$ equals
$$
 -u^6 v^2(u-v)^2(3u-4v)/1440 .
$$
Here $I_1(u),I_2(u)$ are independent since $u\ne0$. At $v=3u/4$ the third row is $-135u I_1(u)/128 + 297 I_2(u)/256$. Thus loss of rank in the two actual equations requires **both** $v=3u/4$ and $h_v/h_u=297/256$.

For one fixed recipient put $s=3/4$. If two clean nodes are $u,su$, then $u$ satisfies
$$
 [G_0(su)G_1(u)-G_0(u)G_1(su)]/u=0 .
$$
The division is exact as a polynomial identity and $u\ne0$. Its leading coefficient is $s^3-s^2\ne0$. The degree-four reduction is separable with nonzero constant; for all four conjugates in each of the 45 configurations $G_1(u)$ is a unit. Recover $l=-G_0(u)/G_1(u)$ and the third root $z=-l-u-v$. All three are distinct and outside the fixed grid. For $q=297/256$, normalize $h_u=1,h_v=q$. Then $L(u)=F(u)$ and $L(v)=F(v)/q$ fix the entire affine factor. The necessary relation is
$$
 L(z)(w_u+q w_v)+w_zF(z)=0 .
$$
The checker finds it **nonzero in all 180 conjugate cases**. This also tests a putative zero denominator $L(z)$ without dividing by it. The monic-normalizable quartic and all reconstructed denominators retain units, so any actual rank loss would be seen.

For two fixed recipients the two known quadratic clean roots never have ratio $s$ in either order. If the unknown third clean label is part of that ratio, the ordered pair is $(y,sy)$ or $(y/s,y)$ with $y$ one of the two known roots. The fixed-pair affine factor already determines the ratio, and $qL(v)F(u)-L(u)F(v)$ is nonzero in all 80 choices. The common-place tests include both orders/conjugates rather than assuming real root sorting.

The two actual amplitude equations are therefore independent. Since $P$ is nonzero, their common nullspace is its unique projective line. All arguments are for the stated quartet charts; there is no conclusion about arbitrary nineteen-stage methods or native Lean verification.
