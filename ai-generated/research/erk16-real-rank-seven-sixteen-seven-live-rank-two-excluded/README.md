# The actual rank-two seven-live case is impossible at sixteen seeds

Take an original real strictly explicit width-26 order-16 tableau with \(f_8=10\), zero first reverse seed, \(\dim L_6=7\), and seed-supported \(P=E_8^\perp\) on sixteen physical quadratic seed sites with at least fifteen numerical labels. Then the remaining actual \(f_7=8\) chart cannot have seven individually living offseed stages. After the [quadratic residue](../erk16-real-rank-seven-seed-only-sixteen-quadratic-residue/README.md), this leaves \(h=6\) at either seventh rank, or \(h=7\) only at \(f_7=7\). No unrestricted width exclusion is claimed.

## 1. Paid primitives before the reproducing calculation

Suppose \(f_7=8,h=7\). The [saturation result](../erk16-real-rank-seven-seed-only-sixteen-saturated-excluded/README.md) and the [quadratic residue](../erk16-real-rank-seven-seed-only-sixteen-quadratic-residue/README.md) give actual \(\dim T_7=5\), \(f_5=5,f_6=6\), and \(T_5=J\mathbb R[X]_{\le1}\), \(T_6=J\mathbb R[X]_{\le2}\), with nonzero \(\deg J\le4\). Here \(T_j\) denotes actual ordinary seed trace of the pure space \(F_j\). The common seed-zero kernel of \(F_5,F_6\) has rank three; since there are exactly three silent axes it equals their full span. The literal origin is onseed or living offseed. True marks place \(J\mathbb R[X]_{\le3}\) in \(T_7\). The original primitive relations are
\[
  \int_0^a XJ=\int_0^a X^2J=0,\qquad
  \int_\beta^1(1-X)J=\int_\beta^1 X(1-X)J=0 ,
\tag{1}
\]
at the first physical nonzero living offseed clock \(a\) and the last physical living offseed clock \(\beta\ne1\), respectively, by the actual \(F_6\) lifts, quiet \(AS\subset F_7\), and true \(L_5\to L_6\) reflected advance. We will seek a smaller genuine polynomial in \(T_7\) whose marked lifts pay a **third** right primitive.

The actual \(T_7\) is wholly ordinary of degree at most seven, by the sixteen-site scalar \(E_7\) restriction. Write \(\mathcal U\) for that polynomial space. For every \(p\in\mathcal U,\ \deg R\le8\), the three-band signed comparison gives
\[
                       \int_0^1 pR=\sum_{\text{living offseed }i} b_i p(c_i)R(c_i).
\tag{2}
\]
The endpoint Gram needs five distinct positive effective nonunit pools, so the seven physical living rows have six or seven numerical clocks.

If six clocks occur and the unit pool cancels, the five effective nodes must all be roots of the shifted degree-eight Legendre polynomial: the weighted evaluations fill five dimensions and the degree-eight test annihilates them. A literal living origin is then impossible. At a seed origin every \(p\) vanishes at zero, and the full Gaussian rule and degree-seven cardinal tests show it also vanishes at the three omitted Gaussian roots. Thus \(p\) belongs to a polynomial space of dimension at most four, contrary to five. If the unit pool does not cancel, the six effective nodes carry the five-dimensional reproducing hyperplane of the [saturation argument](../erk16-real-rank-seven-seed-only-sixteen-saturated-excluded/README.md#1-at-equality-the-true-trace-is-a-single-polynomial-ideal-segment), applied to scalar pools only. The true endpoint and seed/live origin alternative force the fixed nine-point Lobatto grid. Full Lobatto cardinal tests give \(\mathcal U=Q\mathbb R[X]_{\le4}\), where \(Q\) is the monic hull of the three omitted Lobatto nodes. The genuine right stop for \((1-X)Q\), at \(\beta\) on the original physical order, is impossible by the [fixed cubic checks](../erk16-real-rank-seven-seed-only-sixteen-quadratic-residue/README.md#3-rank-and-support-when-f_66-and-the-reflected-cubic-exclusion), including numeric zero. The right stop is paid by the actual five marked \(F_7\) fits for \(Q\) as in Section 4 below; no assumption about the physical placement of a duplicate is needed.

## 2. Two actual annihilator directions on seven distinct clocks

Now the seven original living clocks \(x_i\) are distinct. Let \(Z\) be the five-dimensional space of vectors \(z_i=b_i p(x_i)\) from (2), and \(V=Z^\perp\). The evaluation map into \(Z\) is injective: if all such weighted values vanish, test (2) against \(p\). Let \(\ell_j\) be the shifted Legendre polynomials, \(k(X,Y)\) the reproducing kernel through degree seven, \(r_i=\ell_8(x_i)\), and \(s_i=\ell_7(x_i)\). Let \(C_{\rm L}\) act by multiplication by \(x_i\) on these seven coordinates. Then \(r\in V\), and there is a second specified vector \(v\in V\) with
\[
                  C_{\rm L}v=s+r,\qquad v_t=2
\tag{3}
\]
at the true terminal \(t\). To verify this, start with \(v_i=-k(0,x_i)/4\), which satisfies the first equation by Christoffel–Darboux, also at numerical zero. If the literal origin is onseed, its pure anchor gives \(p(0)=0\), so \(v\in V\). If it is the living origin \(o\), add \(1/(4b_o)\) at that one physical coordinate; then \(\sum z_i v_i=0\) since \(p(0)=z_o/b_o\). This adjustment does not change (3). The two vectors \(r,v\) have no common zero coordinate: if both vanished then so would \(s\), contrary to the coprimality of consecutive Legendre polynomials.

Write \(B=\operatorname{diag}(b_i)\), \(K=(k(x_i,x_j))\), and \(\Lambda=B^{-1}-K\). By (2) and genuine reproduction, \(\Lambda\) is symmetric and kills \(Z\). The actual commutator identity is
\[
 C_{\rm L}\Lambda-\Lambda C_{\rm L}
      =4(sr^{\mathsf T}-rs^{\mathsf T})
      =4(C_{\rm L}v r^{\mathsf T}-r v^{\mathsf T}C_{\rm L}).
\tag{4}
\]
It is simply the Christoffel–Darboux identity on pairs of these original living nodes.

If \(v\) and \(r\) are dependent, (3) and \(r_t=1\) give \(v=2r\), and hence \(s_i=(2x_i-1)r_i\). All seven clocks lie on the fixed Lobatto grid. If \(v,r\) are independent, \(V=\operatorname{span}\{r,v\}\). Write the symmetric \(\Lambda\) in that basis as
\(\alpha rr^{\mathsf T}+\gamma(rv^{\mathsf T}+vr^{\mathsf T})+\delta vv^{\mathsf T}\).
Projecting the left factor in (4) modulo \(V\) gives
\[
       \alpha\,\overline{C_{\rm L}r}+(\gamma-4)\,\overline{C_{\rm L}v}=0,\qquad
       \gamma\,\overline{C_{\rm L}r}+\delta\,\overline{C_{\rm L}v}=0 .
\]
The two projected vectors cannot be independent. Nor can both be zero: an invariant rank-two space at seven distinct diagonal clocks would be supported on only two physical coordinates, whereas the actual \(r,v\) have union support seven. Thus \(V+C_{\rm L}V\) has rank three, and the space of \(u\in V\) with \(C_{\rm L}u\in V\) has dimension one.

## 3. The cyclic case gives an actual smaller generator

If the last one-dimensional space is not invariant, choose its nonzero \(u\). Then \(V=\operatorname{span}\{u,C_{\rm L}u\}\). In particular every \(u_i\ne0\) since \(r,v\) have union support seven. There are real polynomials \(A_1,B_1\) of degree at most one with \(r_i=u_i A_1(x_i),\ v_i=u_i B_1(x_i)\). Set \(A_2=XB_1-A_1\), of degree at most two; equation (3) gives \(s_i=u_i A_2(x_i)\). For the numerical hull \(H=\prod_i(X-x_i)\) put
\[
                             D=A_1\ell_7-A_2\ell_8 .
\tag{5}
\]
It is nonzero by coprimality and the degrees. It is divisible by \(H\), has degree at most ten, and has both endpoint factors: the terminal belongs to \(H\), and \(A_2(0)=-A_1(0)\), \(\ell_7(0)=-1,\ell_8(0)=1\). Thus \(Q=D/H\) has degree at most three.

The diagonal information needed to put \(Q\) in the **actual** \(\mathcal U\) follows from the same rank-two pairing. In the basis \(u,C_{\rm L}u\), \(\Lambda_{ij}/(u_i u_j)\) is the evaluation of a symmetric polynomial of bidegree at most \((1,1)\). Off the diagonal it equals
\[
                 -4\,\frac{A_1(x_i)A_2(x_j)-A_2(x_i)A_1(x_j)}{x_i-x_j}.
\]
The divided polynomial has the same bidegree. Agreement off the diagonal forces equality as polynomials, since each of the seven rows has six distinct evaluation points in the other variable. Taking its diagonal limit and using \(K_{ii}=4(\ell_8'\ell_7-\ell_7'\ell_8)(x_i)\) gives
\[
                                     b_i^{-1}=-4u_i D'(x_i).
\tag{6}
\]
In particular the actual roots of \(H\) are simple in \(D\). For every \(R_4\) of degree at most four, the weighted values of \(Q R_4\) are \(-R_4(x_i)/(4u_iH'(x_i))\), by (6). They annihilate \(u,C_{\rm L}u\) by the Lagrange top-coefficient identity, so they belong to the true weighted space \(Z\). Choose the actual \(p\in\mathcal U\) with these same weighted values. The polynomial \(p-Q R_4\) is a constant multiple of \(H\), since its degree is at most seven. But \(\int pH=0\) by (2), and \(\int Q R_4 H=\int D R_4=0\) by the two Legendre orthogonalities in (5). Positivity of \(\int H^2\) makes that constant zero. Thus
\[
                                    \mathcal U=Q\mathbb R[X]_{\le4}.
\tag{7}
\]

## 4. The new third right primitive is contradictory

Whenever (7) holds with \(\deg Q\le3\), the actual marked weighted fits through \(X^4Q\) bound the signed base coefficient of \(Q\) by degree two in the polynomial/divided cases and degree one plus the single-clock direction in the localized case. Hence the right inputs
\[
                                    (1-X)X^jQ,\qquad j=0,1,2
\]
all lie within degree six and their seeded ordinary weighted rows lie in the true \(L_5\). Their transpose advances and reverse discrepancies lie in \(P=L_6\), so all three genuine right stops occur at the original last living nonunit \(\beta\) with \(Q(\beta)\ne0\). Such a stage exists by the endpoint Gram. Any later living nonunit stage with \(Q=0\) is now masked by \(Q\) itself, and any later unit stage by \(1-X\). If \(\deg Q\le2\), the positive right self-test is impossible. If \(\deg Q=3\) in the cyclic case, \(D=QH\) has both endpoint factors and is orthogonal through degree five by (5). The three true right moments force the reflected scaled monic cubic. Reflecting \(D/[X(X-1)]\) gives precisely the [cubic-plus-proper-root moment pencil already excluded](../erk16-real-rank-seven-seed-only-sixteen-quadratic-residue/README.md#3-rank-and-support-when-f_66-and-the-reflected-cubic-exclusion). Its reflected anchor \(1-\beta\ne0\) is a genuine root and the remaining factor is monic quartic, with multiplicities retained.

## 5. A coordinate direction or a fixed seven-clock set

If instead the selected one-dimensional space in \(V\) is invariant, distinct numerical clocks give an actual coordinate axis in \(V\); call its clock \(\xi\). Every \(p\in\mathcal U\) vanishes at \(\xi\), and the restrictions of \(r,v\) to the other six sites are collinear. If \(\xi\ne1\), the retained terminal gives \(v'=2r'\) on the other sites, so they are fixed Lobatto nodes by (3). If \(\xi=1\), the vector \(k(1,\cdot)\) also lies in \(V\) since every \(p(1)=0\). On the other nodes, if \(r'\not\equiv0\), write \(v'=\rho r'\) and \(k(1,\cdot)'=\sigma r'\). The identities
\[
              s'+r'=C_{\rm L}v',\qquad
              (I-C_{\rm L})k(1,\cdot)'=4(s'-r')
\]
first imply \(r'\) has no vanishing coordinate (else both Legendre values vanish), then give \(\sigma=-8,\rho=2\) by equality of affine polynomials at six distinct nodes. If \(r'\equiv0\), all six retained nodes are Gaussian roots. The literal origin then cannot be living, as zero is not a Gaussian root. Comparing with full Gaussian quadrature makes every \(p\in\mathcal U\) vanish on the two omitted Gaussian roots as well as at zero and one, forcing dimension at most four. This is impossible.

Thus in every coordinate-axis case the six retained nodes are fixed Lobatto. Compare with full Lobatto cardinal probes in (2); it gives (7) with \(Q\) the hull of the three omitted fixed Lobatto nodes. The dormant \(\xi\) is itself a root of \(Q\), since every \(p\in\mathcal U\) vanishes there. Take the last physical nonunit among the six retained clocks. Any later dormant input is masked by \(Q(\xi)=0\); later unit inputs are masked by \(1-X\). Thus the original right cubic stop in Section 4 is at a fixed node outside the roots of \(Q\), with numerical zero allowed by the quadratic residue checks.

Finally take the dependent case of Section 2 where all seven live nodes already lie on the fixed Lobatto grid. The two omitted nodes are roots of the actual \(J\) by full Lobatto cardinal tests in (2), so \(J=Q_2 L\) with \(Q_2\) their monic quadratic and \(\deg L\le2\). Both actual \(a,\beta\) in (1) are distinct proper nodes. At a seed origin numerical zero is not living here: it would have \(r_0=1,\ v_0=-k(0,0)/4=-16\), inconsistent with \(v=2r\). At a live origin zero is physically first, so it cannot be \(\beta\). The four equations (1) are homogeneous linear equations on the three coefficients of \(L\). The attached exact replay checks rank three for all 420 ordered choices of two omitted proper nodes and two retained proper clocks, and all 210 choices with zero omitted, at each of primes 1033 and 100483. Each tests all four row triples of the original moment matrix. The roots and all moment denominators reduce with the same distinctness and units as in the [previous Lobatto checks](../erk16-real-rank-seven-seed-only-eighteen-closed/README.md#3-a-true-backward-primitive-at-the-penultimate-living-offseed-site). Thus no nonzero \(L\) exists.

This proves the scoped seven-live exclusion in both origin positions, including numerical repetitions and an actual dormant terminal in the scalar pairing.
