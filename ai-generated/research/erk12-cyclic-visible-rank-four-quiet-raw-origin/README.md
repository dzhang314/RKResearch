# The quiet raw origin is impossible at visible length four

**Scope.** Let a real original strictly explicit eighteen-stage tableau have ordinary rooted-tree order twelve and genuine pure sextic rank six. Assume the non-eigen, clock-noninvariant cyclic visible-stable case with measured head length four, and \(b_1=\ell_1=0\) at the original physical origin. There is no quartic-rank or total zero-weight hypothesis. This is a written exclusion with rational replay.

## 1. The dormant physical clocks are Legendre roots

The [length-four geometry](../erk12-cyclic-visible-rank-four-common-head/README.md) gives a nonzero polynomial \(R\) of degree at most three, the distinct dormant living clock hull \(D\) of degree \(d\in\{3,4\}\), and exact ordinary orthogonality

$$
 \int_0^1 R(X)D(X)f(X)\,dX=0\quad(\deg f\le8-d).
 \tag{1}
$$

At its actual first nonorigin dormant living stage, of nonzero clock \(x\), it also gives the two exact forward marks

$$
 \int_0^x XR(X)\,dX=\int_0^x X^2R(X)\,dX=0 .
 \tag{2}
$$

The actual origin axis \(\mathbf e_1\) lies in \(E_6\), since the entire genuine sixth annihilator is a polynomial band weighted by \(\boldsymbol\ell\) and \(\ell_1=0\). Its ordinary weight is zero, all its weighted moment probes vanish, and it has origin read one. Thus the [actual raw-origin Legendre model](../erk12-eighteen-native-legendre-six-model/ERK12WidthEighteenLegendreSixModel.lean) gives \(\mathbf e_1-L_6(\mathbf c)\in F_6\), where \(L_6\) is shifted Legendre normalized by \(L_6(0)=1\). At every genuine dormant living stage the head vanishes and the site is outside the pure core, hence all of \(F_6\) vanishes there. The origin axis is zero there too, since the origin is raw, not dormant living. Therefore every root of \(D\) is a root of \(L_6\), including \(x\). As the dormant clocks are distinct original coordinates and distinct numbers, \(D\) divides \(L_6\).

If \(d=3\), (1) and positivity imply \(RD=\lambda L_6\) with \(\lambda\ne0\), as in the length-four geometry. In particular \(R\) is a nonzero multiple of a monic cubic root hull of \(L_6\). The independent [120 cubic-hull exact checks](../erk12-cyclic-visible-rank-three-quiet-raw-origin/check.py) give \(\int_0^x XR\ne0\) for every such hull and every Legendre root \(x\), contradicting (2).

## 2. Four dormant clocks leave a quadratic factor

Suppose \(d=4\). Divide \(RD\) by \(L_6\), with quotient \(H\) of degree at most one and remainder \(G\) of degree at most five:

$$
 RD=H L_6+G .
 \tag{3}
$$

The polynomial \(H L_6\) is orthogonal through degree four since \(L_6\) is orthogonal through degree five. By (1), the same is true of \(RD\), and therefore of \(G\). The space of polynomials of degree at most five with this orthogonality is the line of the degree-five shifted Legendre polynomial \(L_5\): after matching its leading coefficient, the difference has degree at most four, so its square must have zero integral. This also handles a degree drop of \(G\) below five, when it must be zero.

The [exact rational replay](check.py) verifies that \(L_5,L_6\) are coprime, along with their respective orthogonality degrees. There is a root \(a\) of \(D\) that is a root of \(L_6\), indeed all four are. At that root (3) gives \(G(a)=0\), whereas \(L_5(a)\ne0\). Thus \(G=0\). Since the six real roots of \(L_6\) are distinct, cancelling the monic hull \(D\) from (3) shows that \(R(X)\) is the complementary monic two-root hull \(V(X)\) times a nonzero affine polynomial, after absorbing the leading coefficient of \(L_6\) into it:

$$
 R(X)=(\alpha+\beta X)V(X).
 \tag{4}
$$

This includes a constant affine factor and makes no assumption that \(R\) itself has exactly two roots.

Equations (2) now give a homogeneous linear system on \((\alpha,\beta)\). With \(M_k=\int_0^x X^k V(X)\,dX\), its determinant is

$$
 M_1M_3-M_2^2 .
 \tag{5}
$$

The same exact replay independently checks the six shifted Legendre root brackets and encloses (5) for every pair of Legendre roots as the factors of \(V\) and every Legendre root as \(x\). All 90 enclosures avoid zero, including all 60 cases where \(x\) is outside the pair, as it must be for an actual dormant clock. Every enclosure has absolute distance from zero greater than \(10^{-17}\). Thus the homogeneous system forces \(\alpha=\beta=0\), contrary to \(R\ne0\). This finishes the quiet raw origin, and leaves the quiet living case separate.
