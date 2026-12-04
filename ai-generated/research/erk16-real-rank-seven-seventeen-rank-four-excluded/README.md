# The four-dimensional seventh seed trace is impossible at seventeen seed sites

Work over the reals in the original width-26 strictly explicit order-16 chart with \(f_8=10\), zero first reverse seed, actual \(\dim L_6=7\), and seed-supported \(P=E_8^\perp\). Assume seventeen physical quadratic seed sites on at least fifteen numerical seed clocks, empty uniform fifth trace, and actual seventh seed trace of rank four. These assumptions are inconsistent. In particular, an empty uniform fifth trace at seventeen seed sites can have only three or four physically living offseed sites and actual seventh seed trace of rank three. This does not settle the rank-three or positive-uniform cases, nor give a new unrestricted width bound.

The argument first earns an ordinary seed polynomial and its first clock mark **in the actual sixth pure space**; it does not posit an ordinary fifth lift. The first and last physical living rows then give the scalar primitive stops. With five living rows and degree five, a paid quadratic mask supplies a third equation.

## 1. Earn the ordinary sixth lifts and the literal silent axes

Use rooted grade equal to tree size minus one. Write \(T_j\) for the restriction of actual \(F_j\) to the original seed sites, and \(\mathcal U\) for the ordinary degree-at-most-seven subspace of \(T_7\). The [seventeen-site census](../erk16-real-rank-seven-seed-only-sixteen-seventeen-census/README.md#2-leading-ranks-for-an-empty-fifth-uniform-trace) gives \(f_6=7,f_7=8\) and, under \(\dim T_7=4\), leaves the following:
* four physical living offseed sites, all with distinct clocks, with literal silent offseed origin;
* five physical living offseed sites, all with distinct clocks, with literal seed or living offseed origin.

In both alternatives \(\dim\mathcal U=3\). All actual vectors in \(F_7\) are zero on living offseed sites since \(\mathbf b\odot F_7\subset P\). There are nine offseed sites. The physical silent axes, discarding the literal origin if offseed and silent, therefore give an effective seed-zero carrier \(S\) of dimension four in either alternative. It contains the whole \(F_6\) seed-zero kernel. Consequently \(\dim T_6\ge3\). If its rank were four, the actual mark \(C T_6\subset T_7=T_6\) would give invariance. This is impossible because \(T_6\) contains the original nonlocal fifth line \(W\), which has at least nine nonzero numerical clock components, so its cyclic \(C\)-span has rank at least nine by Vandermonde. Thus \(\dim T_6=3\), its seed-zero kernel is all of \(S\), and \(\dim T_7=4\) with
\[
                         T_7=T_6+CT_6 .
\tag{1}
\]
For the last equality, \(T_6\) itself again cannot be invariant. In particular \(AS\subset F_7\) and all these actual advances are quiet on living offseed sites.

There is a nonzero ordinary polynomial \(J\) of degree at most five whose uniform evaluations \(J,XJ\) are both in \(T_6\) and whose \(X^2J\) is in \(T_7\). Here is the proof in the three actual reverse bands. The [regular sixth restriction](../erk16-real-rank-seven-seed-only-sixteen-seventeen-census/README.md#1-use-actual-leading-dimensions-on-the-seed-sites) is \(\mathbf d\odot T_6\subset P+CP\).
* **Polynomial band:** \(T_6\subset\mathbb R[X]_{\le7}\) in seed evaluations. It contains no nonzero \(C\)-invariant subspace: multiplying a nonzero polynomial by \(X\) strictly raises degree as long as the degree is at most seven, and even the comparison at degree eight is injective on the at least fifteen clocks. The one-step argument below gives \(T_6=J\mathbb R[X]_{\le2}\) with \(\deg J\le5\).
* **Divided band:** \((C-\xi I)T_6\subset\mathbb R[X]_{\le7}\) for the actual denominator clock \(\xi\) outside the seed clocks. This is an injective clock-equivariant normalization. The preceding argument in the normalized space gives \(T_6=(J/(X-\xi))\mathbb R[X]_{\le2}\), \(\deg J\le5\). The multiples of the first numerator by \(X-\xi\) and \(X(X-\xi)\) belong to \(T_6\), and realize \(J,XJ\).
* **Localized band:** \(T_6\subset\mathbb R[X]_{\le6}+\mathbb R\boldsymbol\psi\) with \(\boldsymbol\psi=\mathbf h/\mathbf d\) nonzero, supported at the single clock \(\xi\). If \(\boldsymbol\psi\in T_6\), subtract it from the actual \(W\) and \(CW\) to obtain \(J,XJ\) from the ordinary part \(J\) of \(W\), of degree at most five. This ordinary part is nonzero because \(W\) is nonlocal. Otherwise \(T_6\) contains no nonzero invariant subspace: an invariant space of the diagonal clock matrix splits into individual clock components, and any such component in this band has zero degree-at-most-six polynomial part, by comparison on at least thirteen other nonlocal labels. Its only possible nonzero local component would then span \(\boldsymbol\psi\), which is absent. Apply the one-step argument to obtain \(T_6=(Q+\alpha\boldsymbol\psi)\mathbb R[X]_{\le2}\). The polynomial part \(Q\ne0\); the actual second mark and degree cap give \(\deg Q\le4\), comparing away from \(\xi\). The two masks \(X-\xi,\ X(X-\xi)\) give the required \(J=(X-\xi)Q,\ XJ\) in \(T_6\).

For the one-step argument, on a three-dimensional \(V\) with \(\dim(V+CV)=4\), the kernel of \(V\to(V+CV)/V,\ v\mapsto Cv\), has dimension two. On this kernel the condition that \(Cv\) remain in that kernel loses at most one further dimension. A nonzero vector in the second kernel has its first two marks in \(V\). The three are independent unless their span gives a nonzero invariant subspace in \(V\). This argument does not require \(C\) invertible. In each band the last ordinary mark \(X^2J\) is paid by \(CT_6\subset T_7\). The independent \(J,XJ,X^2J\) fill \(\mathcal U\).

## 2. The scalar identity and the two literal primitive stops

Normalize \(J\) to be monic. The three true pure lifts of the preceding section give three actual ordinary weighted rows in \(P\). They are exactly the first two clock marks of the row for \(J\), since they agree on seeds and are all zero offseed. Polynomial comparison at the at least fifteen labels bounds the base signed coefficient of that row by degree four in the polynomial/divided form, or by degree three plus the actual local row in the localized form. In the latter form compare away from the local clock, leaving at least fourteen labels. The signed moments of the extended base hold through degree fourteen, and of the localized base through degree thirteen; the local row's total is zero. The [actual fifth reverse bands](../erk16-real-rank-seven-seed-only-eighteen-empty-uniform-only/README.md#1-signed-rows-actually-allowable-at-the-penultimate-reflected-column) then give two consequences:
\[
                 \int_0^1 J R
                       =\sum_{i\in\mathcal L} b_iJ(c_i)R(c_i)
                              \qquad(\deg R\le10),
\tag{2}
\]
and the actual seeded weighted input for \((1-X)J\) lies in \(L_5\). In (2) the ordinary degree is at most fifteen and the required signed degrees are respectively fourteen and thirteen. Here \(\mathcal L\) consists of original physically living offseed sites.

Let \(\beta\) denote the clock of the last physically living offseed site other than the terminal. Its clock is not one because the live clocks are distinct. The \(N=A^{\mathsf T}\) image of the true seeded input lies in \(L_6=P\), and the true degree-at-most-six reflected primitive discrepancy is in \(P\) also. The only physically later living offseed input is killed by \(1-X\). Thus
\[
                             \int_\beta^1(1-X)J=0.
\tag{3}
\]
For the other direction let \(a\) denote the first physically nonzero living offseed clock. For \(XJ\), whose degree is at most six, use the actual \(F_6\) lift, and subtract the advances of the silent offseed input on \(S\): all these advances are in \(F_7\) and quiet at this row. If the literal origin is silent offseed it is killed by the mask \(X\); all physically earlier living offseed clocks are zero and are killed by the same mask. The actual primitive discrepancy lies in \(F_7\), so
\[
                              \int_0^a XJ=0.
\tag{4}
\]
When the literal origin is nonsilent and \(J(0)=0\), the same argument with \(J\) gives \(\int_0^a J=0\), using the actual \(F_6\) lift of \(J\). These stops use no numerical ordering among the clocks.

## 3. Four living offseed sites

Let \(H=\prod_{i\in\mathcal L}(X-c_i)\). From (2), \(\int JH R=0\) for \(\deg R\le6\); the unit terminal gives a factor \(X-1\) of \(H\). The monic \(G=JH/(X-1)\), of degree at most eight, is orthogonal through degree six for \(1-X\). Positivity rules out degrees at most six. Write \(K_j\) for the monic degree-\(j\) polynomial orthogonal for \(1-X\). Then \(G=K_7\) with quartic \(J\), or \(G=K_8+\eta K_7\) with quintic \(J\). If \(G(0)=0\), the positive weight \(X(1-X)\) forces \(G/X\) to be its degree-seven monic orthogonal polynomial, so \(JH\) is the fixed nine-point Lobatto hull.

In the fixed \(K_7\) case, the 105 exact normalized right quartic values in the [fixed-grid replay](../erk16-real-rank-seven-seed-only-sixteen-saturated-excluded/README.md#3-five-and-six-living-stages) contradict (3). In the fixed Lobatto quintic case the [147 proper and 21 zero right tests](../erk16-real-rank-seven-seed-only-sixteen-saturated-excluded/README.md#4-four-living-stages-earn-the-missing-pure-rank-and-use-both-directions) give the same result. In the remaining moving quintic, \(G(0)\ne0\); the clocks \(a,\beta\) are among the proper physical live factors of \(G\), outside the five selected factors of \(J\). They need not have a numerical ordering; factor coincidences are allowed. The [two degree-210 stopped quintic norms](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-saturation/README.md#4-the-literal-origin-cannot-be-silent-offseed) have no common root, so (3) and (4) are incompatible. That replay uses only the two scalar stops, not an ordinary fifth lift. Here they were instead paid by the complete four-dimensional effective silent carrier and the two sixth lifts.

## 4. Five living offseed sites: degrees three and four

The literal origin is nonsilent. If seed, the anchored pure lift implies \(J(0)=0\); if living offseed, \(H(0)=0\). Thus the monic \(G=JH/[X(X-1)]\) is a polynomial. Equation (2) gives orthogonality through degree five for \(X(1-X)\); positivity gives \(\deg G\ge6\), so \(\deg J\in\{3,4,5\}\). Write \(p_k\) for the monic orthogonal polynomial of degree \(k\) for \(X(1-X)\).

If \(\deg J=3\), \(G=p_6\) and the simple fixed eight-point Lobatto hull has both endpoints. Its first nonzero living clock is proper. If the origin is onseed then \(J\) contains zero and two of the six interior roots; otherwise \(J\) contains three interior roots. The attached exact replay checks the 60 choices of each type for the normalized left value in (4), all nonzero.

If \(\deg J=4\), \(G=p_7+\eta p_6\). At living origin the literal five-clock order is \(0,a,c,\beta,1\). The quartic is selected from four of the seven roots of \(G\); \(a,\beta\) belong to the complement. Take the two symmetric norms of the normalized factors \(\int_0^1 tJ(at)\,dt\) and \(\int_0^1(1-t)J(\beta+(1-\beta)t)\,dt\), each over a distinguished root and four different factor indices of \(G\). They are forced zero by (3) and (4).

At seed origin, \(J=XJ_3\) and the four nonterminal factors from \(H\) are the complement of the three chosen factors of \(J_3\). The first nonzero physical live clock \(a\) is not one, even if a live zero can occur numerically. The stopped \(\int_0^a J,\int_0^a XJ\) give two symmetric norms using \(\int_0^1 tJ_3(at)\,dt,\ \int_0^1 t^2J_3(at)\,dt\). The right norm now uses \(\int_0^1 (1-t)(\beta+(1-\beta)t)J_3(\beta+(1-\beta)t)\,dt\). This last normalization by \((1-\beta)^2\) is valid even at \(\beta=0\). The formula remains true if a factor of \(J_3\) or of the complement is zero owing to a repeated endpoint root of the original hull.

As \(|\eta|\to\infty\) in \(\mathbb C\), six roots stay bounded near the six simple roots of \(p_6\), and at most one grows linearly, by the root sum. A normalized factor for \(d\) chosen roots grows at most as degree \(d\) when its distinguished root grows, degree one when a chosen root grows, and degree zero otherwise. The seed-origin right factor has one extra power when the distinguished root grows. Hence the degree bounds are \(2d\binom6d\) and \((2d+1)\binom6d\) in the latter case. Symmetry makes these polynomials integral at 4001, since all moment and monic-polynomial denominators are units there. The replay interpolates the exact reductions, reaches all the asserted degrees \([120,120,140]\) and \([120,120]\), and obtains gcd one in each branch. In particular the first norm in each branch has unit leading coefficient. Any common monic positive-degree characteristic-zero factor is integral at this prime and reduces to a monic factor of the same degree, impossible. Factor multiplicities were part of the characteristic-zero symmetric norm; only the interpolation samples discard nonsquarefree reductions. The same integral-root argument transfers the nonzero fixed \(p_6\) products, where the six roots are distinct and avoid the endpoints in the finite splitting field.

## 5. Five living offseed sites: the quintic

If \(J(0)=0\), including a numerically zero root at living origin, the two true left stops are \(\int_0^a J=\int_0^a XJ=0\). Together with (3) they give the exact [quartic endpoint-pencil contradiction](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-quintic-endpoints/README.md#1-reduce-to-a-quartic-and-a-quadratic): \(J=XJ_4\), \(G=J_4(X-a)(X-\beta)S_2\), with its six paid orthogonality equations and the three stops. Here \(a\ne0,1\), \(\beta\ne1\), and \(a\ne\beta\); a possible numerical \(\beta=0\) is allowed. It follows that the only case still needing analysis has literal living origin, exact physical order \(0,a,c,\beta,1\), and \(J(0)\ne0\).

For that case, \(M_i=\int_0^1 JH/(X-c_i)=b_iJ(c_i)H'(c_i)\) by (2). Take three actual lifts \(\mathbf u_j\) of \(X^jJ\), for \(0\le j\le2\); the first two belong to \(F_6\) and the third to \(F_7\). The separate seed-zero vectors
\[
                        \mathbf v_j=(X^jJ)(\mathbf c)-\mathbf u_j
\]
lie in \(E_7\) and have actual live values \(c_i^jJ(c_i)\). They are not asserted to be marks of an ordinary fifth lift.

For an arbitrary quadratic mask \(R=\sum_{0\le j\le2}r_jX^j\), the actual forward error on living offseed rows is
\[
                  \mathcal E_R(i)=
                    \sum_{\substack{k\in\mathcal L\\k<i}} a_{ik}J(c_k)R(c_k)
                                   -\int_0^{c_i}JR .
\tag{5}
\]
Indeed subtract \(A\sum_j r_j\mathbf u_j\) from the true degree-at-most-seven primitive error, and subtract the silent offseed advance of the resulting input, whose seed support is zero and whose silence carrier is entirely in \(F_6\). This gives a genuine \(F_8\) vector with exactly (5) on \(\mathcal L\). If \(\deg R\le1\), the primitive and both advances belong to \(F_7\), so (5) vanishes on \(\mathcal L\).

Pair the three genuine \(E_7\) vectors \(\mathbf v_j\) with the true \(F_8\) error under the ordinary weighted pairing. The seed support of \(\mathbf v_j\) is zero, and the silent offseed weights are zero. Thus \(\sum_i b_iJ(c_i)\mathcal E_R(i)c_i^j=0\) for \(0\le j\le2\). On the five distinct nodes, Lagrange interpolation shows that the corresponding weighted profile \((M_i\mathcal E_R(i))_i\) is affine in \(c_i\). It vanishes at the literal origin, so it is \(\lambda_R c_i\). No division by a signed weight, \(M_i\), or \(J(c_i)\) was used.

At the first proper physical row \(a\), the monic quadratic \(R=X^2\) masks the preceding clock zero; at the second proper row \(c\), \(R=X(X-a)\) masks both preceding clocks. The linear difference of the two masks has zero true error, so the affine coefficient is the same. This gives
\[
                         \frac{M_a}{a}\int_0^a X^2 J
                           =\frac{M_c}{c}\int_0^c X(X-a)J .
\tag{6}
\]
Both divisors are nonzero by live distinctness and the literal origin. Equations (3), (4), (6) and the genuine anchored degree-eight hull are exactly the inputs of the [three-mask exact elimination](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-quintic-closed/README.md#3-an-exact-elimination-from-4-and-8). Its independent singular-pivot test and the nonsingular resultants with the paid \(p_7^{120}\) nuisance factor exclude them. Only the scalar elimination is imported; the original sixth and seventh pure lifts and moment fit have been obtained above without a uniform fifth trace.

The rank-four branch is therefore excluded in all three actual reverse bands. All products and resultant references here are exact mathematical replays, not a new end-to-end Lean theorem.
