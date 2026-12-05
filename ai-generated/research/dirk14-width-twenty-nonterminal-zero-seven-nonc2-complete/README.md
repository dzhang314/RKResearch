# Seven zero-pooled reflected quadratic labels are impossible in the nonterminal rank-thirteen tuple

**Scoped theorem.** There is no original real ordinary lower triangular width-20 order-fourteen Runge–Kutta tableau with \(b_s\ne0,c_s\ne1,e_6=13,e_7=15,e_{11}=19\) and seven actual numerical support labels of the genuine second reflected adjoint defect \(d\), all its numerical pools zero.

The \(C(2)\) case is already impossible: the [seven-label rank reduction](../dirk14-width-twenty-nonterminal-zero-pool-rank-seven/README.md) forces \(f_7=8\), \(L_7(\mathbf c)\in F_7\) at these ordinary ranks, whereas \(C(2)\) makes the actual first row zero (its quadratic defect is \(c_1^2/2\)), so every pure stage vector vanishes there and \(L_7(0)\ne0\). It remains to complete the non-\(C(2)\) branch.

Indeed the [sparse-clean completion](../dirk14-width-twenty-nonterminal-zero-seven-sparse-clean-complete/README.md) leaves, without \(C(2)\), exactly two literal joint-zero ghost rows, four weighted clean rows at distinct numerical clocks, and seven dirty pairs. We exclude this last four-clean chart below. Eight zero-pool labels and live reflected pools remain separate.

## 1. The fourth pure vector is jointly invisible to the ordinary weights

Use true \(F_j,E_j,M_j\) with grades as in the [nonterminal cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md). The actual literal two-ghost space \(K\) equals \(F_3\). The rank reduction supplies
\[
   F_4=K+\mathbb R w,\qquad
   F_5=K+w\mathcal P_1(C),
\]
where \(w\) is a genuine fourth-grade vector cleared on \(K\), nonzero on some dirty rows. The true products are
\[
                 d\odot w=d P_4(C),\qquad
                 b\odot w=d Q_2(C),
\tag{1}
\]
with \(\deg P_4\le4,\deg Q_2\le2\), \(P_4\ne0\). Thus \(w_i=P_4(c_i)\) on each of the two actual dirty peers at a label, and \(w=0\) on the weighted cleans.

The ordinary scalar moments through degree thirteen require at least seven distinct nonzero full numerical \(b\)-pools. The four weighted clean physical rows can account for at most four labels. Therefore at least three dirty numerical labels have nonzero ordinary pools **over their dirty rows alone**. Each dirty pair has opposite nonzero \(d\)-entries, so summing the second equality of (1) on that pair gives zero. Its \(w\)-values coincide, and a nonzero ordinary pooled weight implies \(w=0\) on that pair. Hence \(P_4\) has a zero at each of the at least three such labels. The second identity at the actual dirty rows then forces \(Q_2\) to vanish at the same labels; as it has degree at most two, \(Q_2=0\). Thus
\[
                                b\odot w=0
\tag{2}
\]
pointwise, even at a dirty label whose ordinary weights might otherwise cancel.

The signed grade-four contrast \(bP_4(C)-dQ_2(C)=bP_4(C)\) is supported only on the weighted cleans. The [quartic clean-contrast gate, §4 of the cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md#4-joint-quartic-and-fifth-direction-bounds) applies to its actual numerical support: a contrast supported at at most three clean labels forces \(P_4=0\), which is impossible here. Consequently all four distinct weighted clean labels have \(P_4(c_i)\ne0\). In particular no such label can also carry a dirty row with nonzero individual ordinary weight, by (2) and \(w=P_4\) on dirties.

Let \(n_b\) count distinct dirty labels with nonzero ordinary pooled weight on their dirty rows. We have \(3\le n_b\le4\) by the roots of \(P_4\), and the actual ordinary contributing labels are precisely these \(n_b\) labels together with the four distinct clean labels, disjoint from them. Thus the ordinary numerical support has seven or eight labels.

## 2. Seven ordinary contributing labels contradict the first clean pivot

If \(n_b=3\), the seven ordinary contributing numerical labels have monic hull orthogonal to \(\mathcal P_6\) by the true degree-thirteen scalar moments. Hence they are exactly the seven simple shifted Legendre roots, all nonzero and in \((0,1)\). In reflected chronological coordinates \(Y=I-C\), \(N\) the actually reversed transpose, and \(v\) the reversed ordinary weights, put \(P(Y)=P_4(1-Y)\). The Gauss labels are unchanged as a set by reflection. The true signed input \(\theta=vP(Y)\) of grade four is supported only at the four weighted clean positions, nonzero at each.

At the first nonzero physical pivot \(i\) of \(\theta\) in reverse chronology, with reflected clock \(a=1-c_i\ne0\), the true commutator \(YN-NY-N^2\) has value in \(M_6=d\mathcal P_4(Y)\), hence zero at this clean pivot. Since the actual earlier \(\theta\)-inputs are zero, its literal value there is \(-N_{ii}^2\theta_i\), forcing \(N_{ii}=0\). The true primitive errors for \(\theta,Y\theta\) belong to \(M_5,M_6\), respectively, and are zero at that clean row. Their numerical outputs thus vanish there by the zero diagonal and earlier zeros. Since \(v_i\ne0\), this yields the two exact scalar conditions
\[
                       JP(a)=J(XP)(a)=0 ,
\qquad JP(y)=\int_0^y P(X)\,dX .
\]

But \(P\) is a polynomial of degree at most four, divisible by the hull \(D_3\) of the three reflected dirty ordinary contributing Gauss labels. Thus \(P=D_3 B\) for an affine polynomial \(B\). The determinant of the two conditions on its coefficients is
\[
         \Delta =
         \left(\int_0^a D_3(x)\,dx\right)
         \left(\int_0^a x^2 D_3(x)\,dx\right)
                   -\left(\int_0^a xD_3(x)\,dx\right)^2 .
\]
It is nonzero at every fixed role of the three dirty Gauss roots and the other clean pivot. In fact the product over the \(\binom73\cdot4=140\) possible roles is symmetric in the seven fixed roots of \(L_7\), and reduces to **38 and 404** at split primes 643 and 673, respectively. The leading coefficient of \(L_7\) and all integration denominators here are units at both primes; the exact two-mode replay below checks the product. Thus the characteristic-zero determinant is nonzero in every true role. The two primitive conditions force \(B=0\), impossible since \(P_4\ne0\).

Therefore there are eight distinct ordinary contributing labels, with \(n_b=4\).

## 3. Three wholly unweighted dirty pairs give a genuine rank-five mask

In the eight-label case \(P_4\) has exactly the four dirty ordinary contributing labels as its roots, since it has degree at most four and is nonzero. On the other three dirty labels it is nonzero. These three pairs are wholly unweighted by (2), whereas the four dirty mass labels and four clean labels are all distinct as ordinary contributing labels. A clean numerical clock may nevertheless coincide with a wholly unweighted pair label; we will explicitly allow that possibility.

On each of the three nonzero \(w\)-support labels both actual dirty peers have equal nonzero \(w\). Thus \(w\mathcal P_2(C)\subset F_6\) contains the literal indicator of each of those three disjoint two-coordinate masks (interpolate at the three distinct labels). Define the genuine mask space
\[
                              U=K+w\mathcal P_2(C).
\]
It has rank five, consists of the two literal ghost axes plus those three actual pair indicators, and is contained in \(W^\perp\), where \(W\) is the true seven-dimensional local \(d\)-span. Since \(F_6\cap W^\perp\) has rank five by the seven-label rank proof, this is exactly \(F_6\cap W^\perp\). Choose \(H\in F_6\) with the remaining nonzero \(\tau(H)\)-direction. We have
\[
                 F_6=U+\mathbb R H,\qquad
                 F_5=K+w\mathcal P_1(C)\subset U .
\tag{3}
\]
The two actual values of \(H\) at **every** dirty pair are unequal (all seven pooled \(dH\)-values are nonzero by the true barycentric line). At a weighted clean the entire \(F_6\) vanishes because \(bF_6\subset M_6=d\mathcal P_4\). In particular \(H=0\) there.

Call a row unmasked if it is outside the five mask indicators in \(U\), i.e. one of the four weighted dirty pairs or the four weighted clean rows. On every unmasked row the actual sixth pure trace in (3) is the one-dimensional line \(\mathbb R H\), while the true \(F_5\) is a rank-four hyperplane inside \(U\).

For a scalar polynomial \(P\), let \(m(P)\in U\) be the mask vector equal to \(P(c_i)\) on both literal ghost coordinates and on all six actual wholly unweighted pair coordinates, and zero elsewhere. Fix a nonzero annihilator \(\alpha\) of \(F_5\) on the five-dimensional space \(U\), and let \(\Lambda(P)=\alpha(m(P))\). Whenever \(\deg P\le5\) and \(\Lambda(P)=0\), the actual cleared scalar input \(P(\mathbf c)-m(P)\) has grade at most five and vanishes on each of the eight masked physical rows individually. No earlier masked copy is dropped from a true input.

## 4. A necessary early unmasked origin and an earlier completed mask pair

Take the first three distinct nonzero **unmasked** numerical labels \(a_1,a_2,a_3\) in actual physical chronology. They exist from the eight distinct ordinary contributing labels, and let \(V_3=\prod_{j=1}^3(X-a_j)\). If no unmasked origin precedes the third such debut, the polynomials \(P\in V_3\mathcal P_2\) of degree at most five with \(\Lambda(P)=0\) form a space of dimension at least two. Their true cleared inputs are zero throughout the prefix through that third debut, and their primitive evaluation map at the three labels is injective (three distinct double roots and the primitive root at zero would exceed degree six). Their genuine grade-six discrepancy on the chosen rows has rank at most one by (3), impossible. Thus some unmasked exterior origin precedes the third proper debut.

Use the anchored space \(X V_3\mathcal P_1\), still of degree at most five. Its kernel under \(\Lambda\) has dimension at least one; the three proper primitive values again give an injective map. The actual cleared inputs in that kernel vanish throughout the prefix through the third proper debut, including earlier unmasked origins and all masked rows. Their exterior grade-six discrepancies are scalar multiples of the single genuine \(H\). For a nonzero such allowed polynomial, the common multiplier is nonzero. Therefore all earlier unmasked origin rows are \(H\)-silent, and no unmasked dirty pair can be completed in that prefix (its two actual \(H\)-values differ, whereas the two scalar primitive values agree). There are no repeated unmasked labels except the actual four dirty pairs, since the four clean labels and four weighted dirty labels were proved distinct in §1. Also \(\Lambda\) is nonzero on \(X V_3\mathcal P_1\), or the full two-dimensional input space and its injective primitive map would contradict the rank-one trace.

Now consider the first physical unmasked origin \(i\), before the third proper debut. Its actual row restricted to \(U\) kills \(F_5\) since \(AF_5\subset F_6\), \(H_i=0\), and it is unmasked. This restriction must therefore be a scalar multiple \(\lambda\alpha\) of the above hyperplane annihilator. Choose \(P\in X V_3\mathcal P_1\) with \(\Lambda(P)\ne0\). At the actual origin \(i\) all earlier and current unmasked scalar inputs \(P(c_j)\) vanish. The original unmodified scalar primitive is exact there because \(F_6\) vanishes there. Thus
\[
              0=(AP(\mathbf c))_i=(A m(P))_i=\lambda\Lambda(P).
\]
Consequently all its actual indicator-mask coefficients vanish: each of its two literal ghost taps is zero, and its total tap into either or both earlier rows of any of the three wholly unweighted pair masks is zero.

All strictly earlier unmasked exterior rows have nonzero and distinct clocks (no earlier unmasked origin by firstness, no completed unmasked pair by the preceding rank). There are at most two such numerical labels before this origin. The true scalar primitive at the origin is exact through degree five; using the vanishing mask pools just earned, the Vandermonde equations at these distinct preceding unmasked labels and zero force every individual unmasked tap and its diagonal zero. Hence any remaining nonzero tap in this physical row must come from an earlier completed **masked** dirty pair with canceling individual taps. If no such pair preceded it, every actual coefficient of this origin row would be zero; all positive-grade rooted values would vanish there, contrary to the actual \(L_7(0)\ne0\) relation. Thus at least one wholly unweighted masked pair was completed before this first unmasked origin.

## 5. A completed masked pair forces two earlier clean rows at its mask clocks

Take an actual masked pair with both physical rows \(j<k<i\), at the same clock \(\sigma\). Its two \(w\)-values agree. Compare the actual row difference \(A_{k,\cdot}-A_{j,\cdot}\), with all future column coefficients zero by lower triangularity.

On the two literal ghosts its coefficients are zero individually: \(K=F_3\) implies \(A\mathbf e_\nu\in F_4=K+\mathbb R w\) for each such ghost axis, whose exterior values agree at the two rows with equal \(w\). Every scalar polynomial \(P\) of degree at most four has
\[
                       AP(\mathbf c)-(JP)(\mathbf c)\in F_5
                                      =K+w\mathcal P_1(C).
\]
The two rows have equal values of the scalar primitive and of every genuine \(F_5\)-vector. Hence their numerical scalar outputs agree on all such polynomials.

There are at most five distinct exterior numerical labels in their union of actual prefixes through \(k\): at most the three unweighted masked labels and at most two distinct unmasked proper labels (before the first unmasked origin \(i\), which itself precedes the third). Since their literal ghost tap differences already vanish, the five scalar monomial tests zero the pooled difference of exterior taps at each such numerical label separately. Therefore their row difference annihilates **every** scalar input polynomial, in particular degree five as well.

The \(w\)-inputs on exterior rows are constant at each clock except where a masked pair label is also the label of an unmasked physical row. Such mixed clocks in the actual prefix must come from a weighted clean row: ordinary weighted dirty labels are zeros of \(P_4\), whereas the three wholly unweighted mask labels are nonzero \(P_4\)-values. On an unmixed label the pooled difference of taps already kills \(w\). The only possible differences in the \(w\)-read come from mixed labels, at most two by the preceding unmasked count. But \(Aw\in F_5\) and its actual values at \(j,k\) are identical. Consequently if there were at most one mixed label, its entire weighted tap difference on \(w\) would have to be zero. The difference on \(Cw\) would then also vanish, by multiplying that same pooled value by its numerical label.

In that situation the actual row difference would kill all of
\[
                       E_5=\mathcal P_5(\mathbf c)+K+w\mathcal P_1(C),
\]
since its scalar, literal ghost, \(w\) and \(Cw\) reads vanish. Numerical rooted stage values through grade five already agree at \(j,k\) by this same \(E_5\) decomposition. Grade-six extension values then agree because their earlier inputs are genuine \(E_5\) vectors killed by the row difference; grade-six rooted products of lower grades also agree. Thus all actual grade-six stage weights agree on that dirty pair. In particular the true \(H\in F_6\) would have equal values at \(j,k\), contrary to its genuinely nonzero local \(dH\)-pool.

Therefore the completed masked pair before \(i\) requires **two distinct mixed numerical clocks** among its actual prefixes through \(k\), each including a weighted clean physical row there. Since the first unmasked origin \(i\) precedes the third distinct proper unmasked label, there are at most two earlier nonzero unmasked labels altogether. They must be precisely these two clean rows, both at clocks of the three masked unweighted pairs. In particular the very first actual unmasked exterior row is a proper weighted clean row at a mask clock.

## 6. That first unmasked clean row cannot occur at a mask clock

Let its clock be \(a\ne0\), one of the three distinct masked pair labels \(\sigma_1,\sigma_2,\sigma_3\). There is no earlier unmasked physical row. Its literal two ghost taps are zero since \(A K\subset F_4=K+\mathbb R w\) and \(w=0\) on this clean row. All its other earlier scalar inputs are thus at some of the three masked labels, and its own diagonal input is at \(a\).

As this is a weighted clean row, the true \(F_6\) vanishes there, so its genuine scalar primitive is exact through degree five. Apply it to the polynomial
\[
                           P(X)=(X-a)
                               \prod_{\sigma_j\ne a}(X-\sigma_j)^2
\]
of degree five. All actual earlier exterior scalar inputs and the diagonal input are zero, and the literal ghost taps vanish. Thus its numerical output is zero. But its scalar primitive \(JP(a)\) is nonzero: substitute \(X=a t\), \(0\le t\le1\), and the factor \(t-1\) times the two squares has strict sign except at finitely many points. This contradicts exactness at that actual clean row.

Therefore the eight-ordinary-label branch is impossible, just as the seven-label branch. This exhausts the four-clean chart.

By the pinned sparse-clean completion all other no-\(C(2)\) seven-zero-pool cases at this original nonterminal rank tuple are already impossible. Thus the non-\(C(2)\) case is also impossible. Together with the literal first-origin obstruction for \(C(2)\) at the start of this proof, this excludes the entire seven-zero-pool case. No unrestricted width-twenty or stage-minimum result follows from this scope join alone.

## Replay

The replay checks the fixed 140-role determinant product and the physical mask and rank budgets in two exact modes. The causal equality of actual rows and all grade transfers above are mathematical, not a new Lean-native certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
