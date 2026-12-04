# At pure midpoint rank ten, at most eighteen physical sites can carry a diffuse first reverse seed

Consider a real strictly explicit original 26-stage Runge–Kutta tableau of ordinary rooted order sixteen, with actual \(f_8=10\) and nonzero first reverse seed
\[
              \mathbf s\coloneqq A^\mathsf T\mathbf b-
                                    (I-C)\mathbf b,\qquad
              C=\operatorname{diag}(A\mathbf1).
\]
Suppose it has at least sixteen numerical seed labels, as in the remaining high-label case of the [first-seed restrictions](../erk16-width26-f8-ten-first-seed/README.md). Then at most eighteen original physical coordinates have \(s_i\ne0\). If exactly eighteen have \(s_i\ne0\), then \(f_7\le8\) and the actual \(F_6\) has nonzero seed restriction. Neither conclusion assumes anything about the terminal clock.

Write \(k=26-m\) for the offseed physical count, where \(m\) is the number of nonzero first-seed sites. The pure and full spaces \(F_j,E_j\) use rooted grade size minus one. Write \(z,h\) for the individually silent and individually live offseed counts for \(\mathbf b\), and \(h_+\) for the number of individually positive offseed output weights, so \(z+h=k\) and \(h_+\le h\).

## 1. The actual offseed Gram bound

Use \(\mathbf c=A\mathbf1\), \(Y=I-C\), \(N=A^\mathsf T\), and the actual signed band \(B_j=\mathbf s\mathbb R[X]_{\le j-1}(\mathbf c)\), where multiplication by a polynomial evaluation is entrywise. The [original reverse calculation](../erk16-width26-f8-ten-first-seed/README.md#1-actual-reverse-ranks-and-the-forbidden-intermediate-label-counts) gives \(L_i=B_{i+1}\) for \(0\le i\le6\), and \(B_7=E_8^\perp\). In particular, these rows are entirely seed-supported. Also \(\sum s_i P(c_i)=0\) for every polynomial of degree at most fourteen by the actual first-seed order budgets. We use the full numerically diffuse seed, without assuming separate signed pool cancellation.

For each original \(\mathbf v\in F_6\) the fit \(\mathbf s\odot\mathbf v\in B_7\) is paid by \(2+6+8=16\). Thus the seed restriction is a uniform polynomial \(Q(\mathbf c)\) of degree at most six. Denote by \(\mathcal Q\) the entire resulting polynomial subspace, and \(q=\dim\mathcal Q\). The actual ordinary fit \(\mathbf b\odot \mathbf v=\mathbf s P(\mathbf c)\) has degree at most five: both it and the fit of \(C\mathbf v\in F_7\) are in \(B_7\), and comparison on at least sixteen distinct seed labels gives \(\deg(XP)\le6\). This proves \(b_iQ(c_i)=s_iP(c_i)\) at each physical seed site. Any member of \(F_7\) vanishes on the live offseed sites: their literal axes are in \(E_8\) by support of \(B_7\), and its \(\mathbf b\)-weighted row annihilates \(E_8\) by \(1+7+8=16\). In particular \(f_6\le z+q\).

For \(U\in\mathcal Q+X\mathcal Q\) we have \(\deg U\le7\) and \(b_i U(c_i)=s_iP_U(c_i)\) on the physical seed, with \(\deg P_U\le6\). The true scalar quadrature and first-seed moments then give
\[
           \int_0^1 U(X)^2\,dX
                         =\sum_{i\ {\rm offseed}}b_i U(c_i)^2.
\]
Indeed the omitted seed contribution is the signed moment of \(P_U U\), of degree at most thirteen. Thus evaluation at the \(h_+\) positive offseed rows is injective on this space: a vector in its kernel would have a nonpositive right-hand side. If \(q>0\), the polynomial space cannot be invariant under multiplication by \(X\) (use a polynomial of maximum degree), so
\[
                    q+1\le\dim(\mathcal Q+X\mathcal Q)
                              \le h_+\le h .
\]
It follows that \(f_6\le z+h-1=k-1\), and therefore \(k\ge7\) if \(q>0\).

There is an analogous trace bound at grade seven without assuming its entire seed trace is uniform. Restrict \(E_7^\perp\) to the physical seed sites and divide coordinatewise by \(s_i\). This has rank at most \(26-(f_7+8)=18-f_7\), and contains the eight-dimensional uniform degree-seven polynomial space from \(B_8\). The actual \(F_7\) seed trace lies in this space by the grade budget \(2+7+7=16\). Its intersection with that uniform polynomial space has rank at most \(h_+\): for any represented uniform \(Q_7\) of degree at most seven the actual relation \(b_i Q_7(c_i)=s_i P_7(c_i)\) on seed, with \(\deg P_7\le6\), yields the same Gram identity. The nonuniform contribution has rank at most \(10-f_7\), by the entire restricted row cap after the eight uniform dimensions. Its offseed kernel has rank at most \(z\), so
\[
                    2 f_7\le z+h_+ +10\le k+10 .                 \tag{1}
\]

## 2. An empty uniform grade-six trace requires at least eight offseed sites

If \(q=0\), the whole \(F_6\) is carried by the invariant coordinate space \(G\) spanned by silent offseed axes other than the literal origin. This \(G\subset F_8\): its columns annihilate \(B_7\) by support, and their ordinary scalar pairings and original anchor vanish, so graded separation puts them in \(F_8\).

If \(F_6\) were not itself invariant, \(W_7=F_6+C F_6\subset G\cap F_7\) would have rank at least seven. The invariant target \(G+AG+\delta_{\le7}\) would then have dimension at most \(f_8+\dim G-\dim W_7\le\dim G+3\), since \(AW_7\) and the true primitive discrepancies \(\delta_{\le7}\) lie in \(F_8\). The [ordered Hermite gain](../erk-native-paid-reverse-clock-gain/RKPaidOrderedNodalGain.lean) requires dimension at least \(\dim G+4\). Thus \(F_6\) is invariant. Its grade-seven target contains \(AF_6\) and the true discrepancies \(\delta_{\le5}\subset F_6\), so the outgoing gain of three gives \(f_7\ge f_6+3\ge9\). Now (1) gives \(k\ge8\).

For every forward gain in this proof, an invariant space used as input is supported on silent physical sites. At any numerical clock with nonzero ordinary pooled weight it therefore cannot match the constant on that block. Degree-fifteen ordinary scalar quadrature requires at least eight distinct nonzero weight pools, by testing the square of the hull of at most seven clocks. At least seven such clocks are nonzero. These are more than the required three or four failed nonzero blocks. The [forward primitive law](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean) puts \(\delta_{\le d}\) in the actual grade \(d+1\); the two gains above use \(d=5,7\), respectively.

## 3. Seven offseed sites also lead to a contradiction

Assume \(k=7\). The preceding sections show \(q>0\). All inequalities in
\[
            6\le f_6\le z+q\le z+h_+-1\le k-1=6
\]
are equalities, and \(\dim(\mathcal Q+X\mathcal Q)=q+1=h\). Thus the original silent offseed axes, of rank \(z=6-q\), all belong to \(F_6\); none is the literal origin. All individually live offseed weights are positive.

A nonzero finite-dimensional polynomial space with dimension increment exactly one under the first mark has the form
\[
             \mathcal Q=J\mathbb R[X]_{\le q-1}
\]
for one monic polynomial \(J\). To see this, for \(q>1\) take \(V=\{Q\in\mathcal Q:XQ\in\mathcal Q\}\), of dimension \(q-1\). Then \(V+XV\subset\mathcal Q\) and its dimension is at least \(q\) by maximum degree, hence it equals \(\mathcal Q\). Induct on \(q\), with the one-dimensional case immediate. The fit degree cap gives \(\deg J\le7-q\). For \(Q_j=JX^j\) with \(0\le j\le q-1\), the ordinary fits \(P_j\) obey \(P_j=X^j P_0\): stepwise both evaluations agree at all seed sites and all comparison degrees are at most six. Consequently \(\deg P_0\le6-q\) if it is nonzero.

The positive Gram identity on \(J\mathbb R[X]_{\le q}\), of dimension \(h\), makes the evaluations on the \(h\) live offseed rows an isomorphism. Their clocks are therefore distinct and none is a root of \(J\). For every test polynomial \(R\) with \(\deg R\le2h-1=2q+1\), order and first-seed exactness give
\[
                \int_0^1 J(X)^2R(X)\,dX
                       =\sum_{i\ {\rm live\ offseed}}
                                  b_i J(c_i)^2 R(c_i).
\]
The ordinary degree is at most fifteen and the omitted signed term \(P_0JR\) has degree at most fourteen. The clocks are the \(h\) Gaussian nodes for weight \(J^2\): their monic hull is orthogonal to every degree-at-most-\((h-1)\) polynomial for that weight. In particular all are strictly between \(0\) and \(1\). For this last claim, if that hull had fewer than \(h\) distinct sign-changing roots inside the interval, the product of its sign-changing root factors there, of degree less than \(h\), would give a nonzero integral of constant sign, violating orthogonality. If \(\deg J\le6-q\), the preceding identity would also be paid at degree \(2h\); the square of the hull would give zero quadrature but a strictly positive \(J^2\) integral. Thus \(\deg J=7-q\).

The literal origin is therefore onseed: it cannot be silent offseed because the full silent kernel has already been earned, and it cannot be live offseed because those clocks are strictly internal. Its clock is zero, so the uniform fit \(J\) on \(F_6\) must satisfy \(J(0)=0\).

If \(q\le2\), the true \(F_5\) seed traces have degree at most five, by applying one actual \(C\)-mark into \(F_6\) and comparing on all seed labels. They lie in a dimension-at-most-\((q-1)\) part of \(J\mathbb R[X]_{\le q-1}\), since \(\deg J=7-q\). Because \(f_5\ge5\) and \(z=6-q\), the whole silent offseed axis space \(G\) is in \(F_5\). Then \(G+AG+\delta_{\le5}\subseteq F_6\) requires outgoing gain at least three, whereas \(f_6-\dim G=q\le2\). This excludes \(q=1,2\).

To exclude \(q\ge3\), let \(a\) be the first physical live offseed clock, and \(b\) the last. For every \(Q=Jp\), \(\deg p\le q-1\), the true forward equation at the first live offseed row yields
\[
                          \int_0^a Q(X)\,dX=0 .
\]
Indeed \(Q\) is an actual \(F_6\) seed trace. Both \(AF_6\) and \(AG\) vanish on the live offseed rows because \(G\subset F_6\); subtracting the silent offseed coordinates of a realizing \(F_6\) vector shows its seed contribution vanishes there too. The scalar primitive is exact at live offseed rows, because the degree of \(Q\) is at most six and the true discrepancies belong to \(F_7\). Finally there is no earlier live offseed donor at the first such row.

At the last physical live offseed column the true reflected equation yields
\[
                          \int_b^1 Q(X)\,dX=0 .
\]
Indeed every monomial reverse discrepancy \(\mathbf r_i\) for \(0\le i\le6\) lies in \(B_{i+1}\), which is seed-supported. Thus the reflected scalar equation for \(Q\) is exact on this original column. Its contribution from seed rows equals the same component of \(N(\mathbf s (P_0p)(\mathbf c))\), which is zero because \(\deg(P_0p)\le5\) and \(N B_6\subseteq B_7\). Silent offseed rows have zero weight; there is no later live offseed row; and the last offseed weight itself is nonzero. This proves the stated equation.

Each interval orthogonality forces at least \(q\) sign changes of \(J\) in the interval interior, by testing the product of its sign-changing root factors otherwise. Since \(J(0)=0\) and \(\deg J=7-q\), \(q\ge4\) is impossible already on \((0,a)\). At \(q=3\), the three nonzero roots of the degree-four \(J\) must all be simple and lie in \((b,a)\), so \(0<b<a<1\). Pick one such root \(\xi\), and use \(p=J/[X(X-\xi)]\) of degree two in both interval equations. The difference of their two integrals is the integral on \((a,1)\) minus the integral on \((0,b)\) of \(J^2/[X(X-\xi)]\). It is strictly positive, since the former integrand is positive and the latter negative away from the endpoints. This contradicts both integrals being zero. Thus \(k\ge8\) in all cases.

## 4. Eighteen physical seed sites: exclusion of seventh-grade rank nine

Assume \(k=8\) and \(f_7=9\). Equality throughout (1) forces \(h_+=h\), the actual silent offseed kernel to have rank \(z\), the uniform-compatible seed trace space to have rank \(h\), and exactly one actual nonuniform trace direction. Let \(G\) be the full silent offseed axis space, now in \(F_7\). If \(h=0\), \(G\) is invariant of rank eight and its genuine target \(G+AG+\delta_{\le7}\) lies in \(F_8\) of rank ten; this contradicts gain four. Take \(h>0\).

The actual row \(\mathbf s\odot\mathbf v\) from a nonuniform \(\mathbf v\in F_7\) is seed-supported and outside \(B_8\). Since \(E_7^\perp\) has rank nine and contains \(B_8\) and that actual row, it is entirely seed-supported. It follows that \(F_8\) vanishes on individually live offseed rows: \(\mathbf b\odot F_8\subseteq E_7^\perp\) by \(1+8+7=16\). Moreover \(N B_7\) and the actual \(\mathbf r_7\) are seed-supported because they annihilate \(E_7\).

Let \(A_H\) be the submatrix on the original \(h\) live offseed sites, in physical order; write \(W\) for their positive diagonal matrix of ordinary weights and \(A_H^\ast=W^{-1}A_H^\mathsf T W\). For each actual uniform trace \(Q\) of degree at most seven, its vector of evaluations \(\mathbf Q_H\) satisfies
\[
    A_H\mathbf Q_H=\left(\int_0^{c_i}Q(X)\,dX\right)_{i\in H},
      \qquad
    A_H^\ast\mathbf Q_H=\left(\int_{c_i}^1Q(X)\,dX\right)_{i\in H}.
\]
For the first, repeat the seed contribution argument from Section 3, now with \(F_7,G\subset F_7\) and the live offseed vanishing on \(F_8\). The degree-seven forward primitive is paid there. For the second the reflected equations through degree seven are exact on every offseed column by seed-support of \(\mathbf r_0,\ldots,\mathbf r_7\). The seed contribution of \(Q\) is zero by seed-support of \(NB_7\), since \(b_iQ(c_i)=s_iP(c_i)\) on seed with \(\deg P\le6\). The silent contributions are again zero.

Scalar quadrature gives \(\int_0^1Q=\mathbf1^\mathsf T W\mathbf Q_H\), because its seed contribution is a signed moment of the degree-at-most-six \(P\). Evaluation of the uniform trace space at the \(h\) live offseed clocks is an isomorphism by the positive Gram identity and the attained dimension \(h\). Hence the two adjoint identities imply \(A_H+A_H^\ast=\mathbf1\mathbf1^\mathsf T W\) on the entire \(h\)-dimensional space. This is impossible: the left diagonal is zero by original strictness, whereas the right diagonal has all \(b_i>0\). Therefore \(f_7\le8\). Section 2 then also forces \(q>0\) when \(k=8\).

The conclusions are original-tableau restrictions in the nonzero-first-seed, \(f_8=10\), high-label chart. No standalone Lean verification or total width-26 exclusion is asserted.
