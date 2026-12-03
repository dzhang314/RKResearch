# A moving degree-nine DIRK fold: two real twenty-stage methods of exact order eleven

With the [fourteen-stage old bank](../dirk14-fourteen-old-degree-nine-seven-measured/README.md) and six new stages, we obtain, for each old embedding, a genuinely lower-triangular real tableau of **exact order eleven** with thirteen nonzero output weights. This strengthens [the order-ten baseline for this family](../dirk14-degree-nine-twenty-exact-order-ten/README.md). It does not improve the unrestricted DIRK11 or DIRK14 stage bounds.

The point of moving the six new clocks is to solve two equations simultaneously: the actual fourth reverse row must act correctly on the quadratic surplus, and the first elementary weight that failed at order eleven in the frozen construction must be repaired. One remaining forward correction then suffices for every other order-eleven condition. No claim at order twelve is made: a specified tree of that order fails on both tableaux.

## Two variable clocks pay the fourth row and the failed elementary weight

Use reflected clocks \(X=1-c\), old measured-site hull \(B\), and the degree-six interpolant \(R\) of the old measured primitive defects in \(Ac^6-c^7/7\), as in the [original physical row construction](../dirk14-degree-nine-six-new-raw-and-restores/README.md). With the six reverse clocks \(0,a,b,d,e,f\), take \(a=7/20\) and leave \(b,d\) free. Set
\[
 P_4(X)\coloneqq X(X-a)(X-b)(X-d),\qquad P(X)\coloneqq P_4(X)(X-e)(X-f). \tag{1}
\]
The two linear equations \(\int_0^1 BP=0,\ \int_0^1 RP=0\) determine the sum and product of \(e,f\) on the nonsingular branch. Choose the ordered real roots \(e<f\). The thirteen-site cardinal rule has exact scalar degree at least thirteen, and \(\int RP=0\) is the consistency condition for the seven prescribed scalar moments on the six entries of \(k_6\). This uses the actual old primitive defect, not an adjustable surrogate.

For a new site \(x_i\), set
\[
 I_i\coloneqq\int_0^1\frac{BP}{X-x_i},\quad
 J_i\coloneqq\int_0^1\frac{RP}{X-x_i},\quad
 \alpha\coloneqq a^2 I_a/6,\quad h_i\coloneqq\alpha x_i/I_i. \tag{2}
\]
Integrals here have variable \(X\). Let \(w_i\) be the true cardinal weight. The second reverse defect is \(D_{2,i}=w_i h_i\). For \(M\) the literal reverse transpose of the new lower block, the normalized lower triangular matrix \(T\) is given by \(T_{ij}=M_{ij}w_j/w_i\). As in the preceding construction, the first three rows give the actual affine targets \(L_2,L_3\) for \(Th=hL_2\) and for the normalized cubic surplus \(hL_3\). The fourth row is uniquely determined by its four true polynomial moments. Its remaining condition is \((Th)_d=h_d L_2(d)\).

The second equation is the true failure of the earlier order-ten construction:
\[
 D_2^\mathsf T\Gamma_6
   =-\alpha\sum_{i=1}^6\frac{x_iJ_i}{I_iP'(x_i)}=0,\qquad
 \Gamma_6=Z(A\mathbf c^{\odot6}). \tag{3}
\]
Here \(Z(v)=v_n-D(v_o)(c_n)\) in matching new coordinates, with \(D\) the actual degree-nine old decoder. The ratio sum follows from the six cardinal weights of the signed density \(-R\) and annihilation of \(BP_2\) by \(D_2\); see the [derivation from the original tree](../dirk14-degree-nine-twenty-exact-order-ten/README.md#strict-size-eleven-failure-and-the-original-next-gate).

For both embeddings a zero of these two **unscaled** residuals has
\[
 b\in(.789,.791),\quad d\in(.231,.233),\quad e\in(.830,.832),\quad f\in(.945,.947).
\]
The replay computes the true fourth row by cardinal interpolation, rather than using only a cleared cubic. It takes five midpoint Newton refinements from \((.78993911,.23209989)\) and uses interval automatic differentiation on a box of radius \(10^{-45}\). With \(C\) the inverse midpoint Jacobian, the center displacement for \(x\mapsto x-CF(x)\) is strictly less than one hundredth of that radius and \(\|I-CF'(x)\|_\infty<10^{-15}\) throughout the box. Contraction on the closed box gives a true simultaneous zero for each original old embedding.

The old moment pivot lies in \((-4.11,-4.07)10^{-14}\); the last quadratic discriminant exceeds .013. All \(|I_i|>5\cdot10^{-9}\), all \(|P'(x_i)|>.001\), all thirteen numeric sites are separated by more than .025, and all thirteen individual weights have magnitude greater than .015. The original five-column pivot on \(1,X,X^2,X^3,h\) has absolute determinant greater than .00025. The last two reverse rows solve these five actual input columns as in the previous fixture, taking the last normalized self tap to be \(f/2\). The result enforces all thirty true reverse comparisons, including \(D_0=D_1=0\), \(D_3=whL_3\), and \(MD_2=whL_2\).

## The last order-eleven direction and the choice of \(k_9\)

On the original old stages the size-seven defect space is \(F_7=F_6+\mathbb R\mathbf d_o\), where the extra direction is the actual vector
\[
 \mathbf d\coloneqq
 \mathbf c^{\odot3}\odot(A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3).
 \tag{4}
\]
The new entries of \(\mathbf d\) are zero by the actual scalar primitive on \(c^2\). The ninth coefficient of \(q=D(\mathbf d_o)\) has magnitude greater than one. Consequently the single remaining comparison \(D_2^\mathsf T Z(A\mathbf d)=0\) depends on \(k_9\) through exactly \(q_9D_2^\mathsf T k_9\). All its other terms are explicitly determined by the physical old bank, \(M\), and \(k_6,k_7,k_8\). In particular, in reverse new coordinates they are obtained by applying \(D_2^\mathsf T\) to
\[
 (J_c q)(1-X)-M^\mathsf T q(1-X)-D(A_o\mathbf d_o)(1-X)
               +\sum_{k=6}^{8}q_k k_k .
\]
Take \(k_6,k_7,k_8\) as in the [baseline reconstruction](../dirk14-degree-nine-six-new-raw-and-restores/README.md#last-two-literal-rows-and-proven-scope), with the unused last \(k_8\) entry zero. Prescribe \(D_2^\mathsf T k_9\) to cancel the displayed contribution, in addition to the four original scalar comparisons on \(k_9\). On the first five physical reverse sites these five rows are the already invertible \(1,X,X^2,X^3,h\) matrix with columns scaled by nonzero weights. Thus this solve is compatible with all twenty-two original scalar restores. We set the unused last \(k_9\) entry to zero.

## Why these two extra comparisons already give all of order eleven

On every coordinate supporting an output weight, a root child of size at most six contributes its exact scalar multiple of a clock power: both old measured and new rows have the required primitive action. Thus a tree through order eleven either reduces directly to scalar quadrature or has exactly one root child of size \(n\ge7\), with siblings contributing at most \(j=10-n\) powers of the clock. As in the [integration-by-parts transfer](../dirk14-degree-nine-six-new-graded-transfer/README.md), after expanding into \(X\)-powers it is enough to prove \(D_j^\mathsf T Z(v)=0\) for \(n+j\le10\), where \(v\) is the actual size-\(n\) profile. All the additional scalar terms integrate to zero by degree-thirteen quadrature and the paid restores: here \(j\le3\), and the decoder has degree at most nine.

* For \(j=0,1\), the row \(D_j\) is zero.
* For \(n=7\), new traces are pure. The old decoder agrees with each true measured entry, so the trace residual is a polynomial multiple of the seven-site hull \(B\), of degree at most nine. Both \(D_2\) and \(D_3\) annihilate \(BP_2\) on the six new sites. Indeed, after cancellation of \(B\), the barycentric formula sums polynomials of degree at most four against \(1/P'(x_i)\), giving zero.
* For \(n=8\), only \(j=2\) is new. If the root is not unary, each child has size at most six, so the same purity and \(BP_2\) argument applies. Otherwise \(v=Au\) for an actual size-seven profile \(u\). Subtract its scalar multiple of \(\mathbf c^{\odot6}\). The remaining new trace is zero, and the remaining old vector is in \(F_7=F_6+\mathbb R\mathbf d_o\). The scalar contribution is paid by (3); the \(\mathbf d_o\) contribution is paid by the new \(k_9\) comparison. For \(g\in F_6\) the decoder vanishes and the new output for \((g,0)\) is zero. The seven measured old rows of \(A_o g\) vanish by the degree-six inlet. Hence \(D(A_o g)\in BP_2\) on the new sites, already annihilated by \(D_2\).

These exhaust the paid sizes. Applying the true unary integration-by-parts comparison replaces the large child by its root with leaf pads; its own largest child is strictly smaller. Inducting on that largest child proves all the ordinary order conditions, exactly as in the order-ten proof; the scalar and unused-stage directions have not been discarded. The equality over the reals is obtained by this argument and the certified common zero, not by treating interval enclosures of zero as equalities.

## Literal replay and first failure

Reconstruct the full twenty physical rows from their action on each old coordinate vector and the six-row new block. The replay checks the original row sums, the two new comparisons on the *assembled* tableau, the thirty reverse and twenty-two scalar comparisons, and all **3,047** original rooted conditions through eleven. The order-twelve tree with a root carrying four leaves and one copy of the rooted tree for \(\mathbf c^{\odot3}\odot A\mathbf c^{\odot2}\) has factorial 252. Its elementary weight minus \(1/252\) lies in \((-8.51,-8.50)10^{-7}\) in embedding one and \((-2.254,-2.252)10^{-6}\) in embedding two. Hence each method is exactly order eleven. The remaining last \(k_9\) entry, last \(k_8\) entry, and last normalized self tap were fixed choices here, not necessary constraints. The degree-four comparison on (4) in particular need not stay fixed under changes of the unused \(k_9\) entry; any higher-order claim requires additional original comparisons.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
