# Exclusion of the twelve-clock interior three-pool donor

**Theorem.** No real nineteen-stage order-twelve explicit tableau in the neutral aligned, full-spread late-surplus, head-one single-clock second-adjoint chart can have twelve distinct numerical abscissae and an interior compensated donor with exactly three nonzero pooled recipient abscissae. Together with the [finite clock catalogue](../erk12-late-surplus-one-adjoint-fixed-resonance-free-clock-exclusion/README.md), this leaves only **eleven numerical abscissae and 50 necessary labelled records** for any such donor. These records are not tableaux. We do not exclude the eleven-clock case, donors with more pools, or unrestricted nineteen-stage methods.

By the [twelve-clock rank profile](../erk12-late-surplus-one-adjoint-twelve-fixed-rank-three-exclusion/README.md) there are exactly three cubic-varying clean labels: nonfixed \(e=2s\), another nonfixed \(P\), and a fixed \(H\). Each has rank two; all other numerical fibres have rank one. Each varying fibre has exactly two cubic values because \(v^2\) is affine in \(v\) there. At \(H\) the values are zero (the truthful class) and a single nonzero value. On the entire \(H\)-fibre all defects are proportional to \(v\), by its fixed weights. Other fixed rows are individually truthful. The purely dirty stage-two label has \(v=\chi=0\). The four nonfixed clean labels \(N\) consist of three Gaussian nodes \(G\) on \([0,t]\) and one extra point; the physical scales \((s,e)\) are the ten possibilities per donor from the catalogue.

## Which disagreement must occur first?

In the normalized coordinates \(z=c/s\), put \(h=P/s\); thus the lowercase \(h\) now denotes the **nonfixed** partner, not the fixed \(H\). Retain \(u=(Z-2I)v,B=z^2(z-2)^2/4,J=5I_B/4,k=\chi+(Z+7I)u/4\). Let \(Y\) be the first individually truthful positive fixed row, writing the same letter for its physical abscissa. It exists since the other positive fixed fibres are truthful. Before it, if \(H>0\) the only possible positive fixed stage is on the single nontruthful class at \(H\). If \(H=0\) both origin classes are permitted, but only the four nonfixed labels are available at positive abscissae.

Suppose \(P\) has not changed its cubic before the fourth distinct positive clean label. Then the first four positive profiles are aligned in \(u=B,\chi=K\) if present before \(Y\); an earlier stop with even fewer labels would have all predecessors aligned and is already impossible. The [first-four and changed-origin identities](../erk12-late-surplus-one-adjoint-twelve-fixed-cubic-rank-alternative/README.md#the-common-first-departure-argument) allow both cubic values at 2 and do not permit an earlier origin change in this case. After four such profiles there are at most two extras: the other cubic class of \(P\), and either the fifth positive label or the changed origin. If those two extras are at different numerical labels the same five-profile rank identity gives \(k=J\) on every predecessor; then the genuine fifth-grade zero moment of \(k\) at \(Y\) contradicts \(I_J(Y/s)>0\). The only remaining possibility is that \(H>0\) and \(P\) itself is fifth. On every predecessor the fifth-grade defect \(g=(Z-hI)u\) now agrees with the ordinary polynomial \((z-h)B(z)\): all mismatches in \(u\) are at \(P\), annihilated by the factor. Dirty scalar input has zero total. This would give
\[
                      \int_0^Y (x-P)x^2(x-e)^2\,dx=0.
\]
The replay rejects this on all 750 (donor, scale, eligible nonfixed \(P\), positive fixed \(Y\)) choices. The first differing cubic at \(P\) must therefore precede the fourth positive label. It cannot be at \(s\), by the original three-node cubic identity followed by the quartic identity fixing the normalized label 1 before a fourth occurs. If \(H=0\), the origin cannot change before that first \(P\)-disagreement while the prior positive cubes are aligned. Thus \(P\) is **third**, and its two early differing classes have \(k=J(h)\) by the aligned-predecessor quartic equation. Rank two makes this equality true at all stages on \(P\).

Define
\[
       g=(Z-hI)u,\qquad q=k-5g/4,\qquad S(z)=J(z)-5(z-h)B(z)/4 .
\]
At the two exceptional pairs at 2 and \(h\), \(g=0\) and \(q=1/3,J(h)\) respectively. We will use an identity valid at **any clean target** whose earlier clean abscissae all lie in \(0,1,2,h\), regardless of predecessor cubic or fifth-grade values. Let \(m_j\) denote its clean incoming moment of degree \(j\). The four [original scalar moment formulas](../erk12-late-surplus-one-adjoint-thirteen-minimal-donor-exclusion/README.md#the-original-scalar-moments-relate-the-two-departures), including \(m_1=z^2/2+2v\), give
\[
 q-S(z)=\tfrac54[m_4-(3+h)m_3+(2+3h)m_2-2h m_1]=0.
\]
The bracket is the moment of the nodal polynomial \(x(x-1)(x-2)(x-h)\). This identity includes a changed origin and the first new fourth label. Also \(I_S(Y/s)\ne0\) in all 750 placements: the checker evaluates the exact identity \(48I_S(y)=y^3[h(3y^2-15y+20)-y(y-2)(2y-5)]\).

## A positive fixed partner: use the *truthful row's* scalar quadrature

Suppose \(H>0\). Before \(Y\) the origin is truthful; all five possible positive labels are in \(N\cup\{H\}\). In addition to \(1,2,h\), call the remaining two \(a,b\) in normalized order of first occurrence. The fourth row gives \(q_a=S(a)\) by the nodal identity. Every repeat at that fourth label before \(Y\) has the same profile: either it has rank one or it is the unique nontruthful \(H\)-class. The same is true if \(s=H\). Thus until the fifth positive label appears, every clean predecessor has \(q=S\), and the truthful row would give \(I_S(Y/s)=0\). All five positive labels occur before \(Y\), including both early classes at \(2,h\).

At \(Y\) the six distinct scalar clean nodes are \(0,N,H\) and the total dirty coefficient is zero. Hence its pooled scalar weights are uniquely the cardinal-polynomial integrals \(\rho_x\) on \([0,Y]\). The fifth-grade \(g\) vanishes at \(e,P\) and the dirty class. It is **not necessarily constant on the full fixed fibre** at \(H\), but is constant on the only class actually preceding \(Y\). Consequently the original truthful row gives the missing amplitude relation
\[
                       \rho_s g_1+\rho_{sa}g_a+\rho_{sb}g_b=0,
                 \qquad g_1=(1-h)/4\ne0.
\]
No zero moment of \(g\) on the donor's three pooled scalar sites was assumed.

On the five samples \(1,2,h,a,b\), the same [four necessary columns](../erk12-late-surplus-one-adjoint-twelve-fixed-rank-three-exclusion/README.md#four-necessary-columns-on-five-physical-labels) lie in \(\langle g,Zg,q,Zq\rangle\): the nonterminal marker \(F(sz)\); the primitive of the nodal polynomial \(N_a=z(z-1)(z-2)(z-h)(z-a)\); the primitive \(I_S\); and the primitive of the degree-at-most-five interpolant to the five actual \(g\)-values and zero at the origin. Here \(F(x)=x(132x^5-330x^4+300x^3-120x^2+20x-1)\). They agree across the two observed pairs at \(2,h\) because they take scalar values on both; all primitive input equalities are required only on predecessors. Even an early \(H=1\) is nonterminal on these samples.

Except for the exact zero-weight cases below, eliminate one of \(g_a,g_b\) using the truthful-row relation, leaving at most one free amplitude \(U\). For any of the four necessary columns \(M\), its affine multiplier \(D_M\) is determined by \(D_M(2)=3M_2,D_M(h)=M_h/J(h)\). The three remaining values \(M_i-D_M(i)q_i\) at \(1,a,b\) must be \(g_i\) times an affine function. Use the three-row collinearity determinants and their six pairwise eliminations of the free \(q_b\), as in the linked formula. Degrees in \(U\) are bounded by \(d=\deg g_a+\deg g_b\) for pairs of constant columns and by \(d+1\) for pairs involving the interpolant primitive. If \(\rho_s=0\) and the two other weights are nonzero, both amplitudes are proportional to \(U\) and every determinant has a factor \(U\). It cannot be zero on the actual tableau: otherwise \(g\) would be supported only at \(s\), contradicting the independent original columns \(g,Zg\). This includes the full fixed fibre, since its truthful class has \(g=0\) and its only other class was sampled. Remove this genuine nonzero factor and reduce each degree cap by one.

There are 4,500 placements: the catalogue scales, eligible positive \(H\) (necessarily \(s\) if \(s\) is fixed), third nonfixed \(P\), both remaining chronological orders, and all six positive fixed endpoints \(Y\), including \(Y=H\) or \(Y=t\). The checker verifies all 5,250 relevant scalar node weights before assigning orders: the only vanishing weights on the five positive nodes are the **exact** Gaussian zeros when \(Y=t\) and the node is off the donor triple. For every nonzero weight its residue is a unit. For the 4,140 generic assignments the reduced amplitude gcd is one, and at least one eliminated polynomial attains its exact characteristic-zero degree bound. Thus a hypothetical common real amplitude would be algebraic and integral at the chosen place and would reduce to a common zero; no integrality of the eliminated \(q_b\) is needed.

In the other 360 cases \(\rho_s=0\) and exactly one of the two remaining weights is nonzero, so the corresponding \(g_a\) or \(g_b\) is **zero**, not a normalized free amplitude. If \(g_a=0\), each constant column must give \(M_a=D_M(a)S(a)\). If \(g_b=0\), each pair of constant columns must give \(M_bD_L(b)=L_bD_M(b)\). In all 180 cases of each type at least one of these scalar identities has nonzero reduction. This excludes all positive fixed partners.

## A changing origin: remove its marked contribution before using scalar quadrature

Now let \(H=0\). All positive fixed stages are individually truthful and \(s\) is nonfixed. After \(1,2,h\) there is just one remaining nonfixed clean label, \(a=A/s\). It occurs before the first positive fixed row. Indeed until then, if only \(1,2,h\) have appeared, the nodal identity gives \(q_0=S(0)=0\) on **every** intervening clean origin row even when its cubic changes, and \(q=S\) on every other known row. The truthful endpoint would give the already excluded \(I_S(Y/s)=0\). Hence \(q_a=S(a)\) at its first occurrence, again by the scalar nodal identity.

On the nontruthful origin class \(g_0=2h v_0\ne0\). Choose \(r=q_0/g_0\) on this class. The fifth-grade defect \(w=q-rg\) vanishes on both origin classes and is constant on every numerical fibre: it is \(1/3\) at \(e\) and \(J(h)\) at \(P\), zero on fixed and dirty stages, and has two remaining unknown values \(w_s,w_A\). The six-grade marker, constant also on both origin classes, has on the clean stages the form
\[
                            m=\lambda Zg+D(Z)w ,
\]
where \(D\) is affine. To see this, constancy at \(2,h\) forces its remaining cubic multiplier of \(v\) to contain \((Z-2I)(Z-hI)\), leaving \(g\) times an affine polynomial. Since \(w_0=0,m_0=0\) and \(g_0\) actually changes, the constant term of that affine polynomial is zero. The two other changing labels now require \(D(2)=3F(e),\ D(h)=F(P)/J(h)\).

The first positive fixed abscissa must be \(t\): its true quadrature annihilates the nodal polynomial \(x\prod_{j\in N}(x-j)\), and the [150 first-fixed checks](../erk12-late-surplus-one-adjoint-small-clock-fixed-cubic-required/README.md#the-first-two-positive-fixed-labels) leave only \(t\). Choose the *next distinct* positive fixed endpoint \(Y'\ne t\). Its six eligible scalar nodes are \(0,N,t\); let \(\rho'_j\) be their cardinal-polynomial integrals on \([0,Y']\). Write \(\omega=(5,8,5,0)\) on the three donor Gaussian nodes and the non-Gaussian extra. Since \(w\) is genuinely constant across all origin and other cancelling classes, \(\sum_N\omega_jw_j=\sum_N\rho'_jw_j=0\). These two equations uniquely determine \(w_s,w_A\) in every admissible placement (the two-by-two determinant is a unit at the common place).

At normalized 1, \(g_1=(1-h)/4\) and \(q_1=S(1)\), so
\[
                  r=(S(1)-w_s)/g_1,\qquad
                  \lambda=(F(s)-D(1)w_s)/g_1.
\]
At \(a\) the two original equations \(r g_a=S(a)-w_A\) and \(\lambda a g_a=F(A)-D(a)w_A\) consequently imply
\[
                   r[F(A)-D(a)w_A]-\lambda a[S(a)-w_A]=0 .
\]
This elimination does not divide by \(r\), \(\lambda\), or \(g_a\). All **250** placements (five donors, five nonfixed scales, two orders of \(P,A\), five successors \(Y'\)) give nonzero residue.

All numerical exclusions use the common place above \(10{,}000{,}019\), with distinct simple fixed and Gaussian abscissae and denominators verified as units. Both real outer Gaussian orientations and every finite clock choice are included. The remaining eleven-clock records have a pure half clock \(1-u/2\), five donor choices \(t\), five half-clock parameters \(u\), and \((s,e)=(1/2,1)\) or \((t/2,t)\); no finiteness of coefficients is implied.
