# The six-literal-ghost live chart is impossible in the nonterminal rank-thirteen window

**Scoped theorem.** Consider an original real ordinary width-20 order-fourteen lower triangular tableau with \(b_s\ne0,c_s\ne1,(e_6,e_7,e_{11})=(13,15,19)\), \(C(2)\) failing, and at least thirteen distinct numerical support labels of the genuine quadratic adjoint defect \(d\). If there are six literal joint-zero ghost rows and at most one distinct weighted clean label, the chart is impossible. Repeated dirty rows, same-clock clean/dirty copies, and signed weights are allowed.

Together with the [live-pool ghost restrictions](../dirk14-width-twenty-nonterminal-live-ghost-rank-restrictions/README.md), [four-clean exclusion](../dirk14-width-twenty-nonterminal-live-four-clean-complete/README.md) and [three-clean exclusion](../dirk14-width-twenty-nonterminal-live-three-clean-exclusion/README.md), this finishes **every non-\(C(2)\) live-pool candidate with fourteen distinct dirty labels**. With thirteen live labels six ghosts are likewise impossible. The remaining thirteen-label configurations and separate \(C(2)\) lane are not excluded here.

## 1. The original rank-five mask intersection and the early-origin barrier

Use original \(F_j,E_j,M_j=\operatorname{Ann} E_{13-j}\) from the [cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md). In particular \(f_3=2,f_6=6,f_7=7+\delta\) with \(\delta\in\{0,1\}\), genuine \(F_6\) noninvariant, actual \(M_j=d\mathcal P_{j-2}(C)\) for \(2\le j\le6\), and the cyclic part \(d\mathcal P_5(C)\) has codimension one in \(M_7\). The literal joint-zero axes \(K\) have rank six.

If the fifth signed map \(\Gamma:f\mapsto[d\odot f]\in M_7/(d\mathcal P_5)\) were nonzero, \(M_7\) would be supported entirely on dirty coordinates. Then \(K\subset E_6\), and in fact \(K\subset F_6\) by the positive ordinary scalar Gram: the scalar profile of a joint-zero vector in \(E_6\) pairs to zero against every scalar polynomial of degree at most six. Consequently \(F_6=K\) would be invariant, impossible. Thus \(\Gamma=0\); the inherited at-most-one-clean masked square makes every \(F_5\) vector jointly silent. The quartic is silent by the at-most-three-clean gate. Hence \(F_4,F_5\subset K\).

If \(f_5=5\), its unit next gain forces \(F_5\) noninvariant and \(F_6=F_5+CF_5\subset K\), again the impossible invariant equality. Therefore \(f_4=3,f_5=4\). Neither \(F_4\) nor \(F_5\) is invariant by the two-detector cuts of §1 of the live-pool ghost restrictions. In particular \(F_5=F_4+CF_4\), and its next clock gain has rank at least one inside \(F_6\cap K\). On the other hand \(K\cap E_6\) has rank at least five by the single extra annihilator dimension, and this intersection is pure by the Gram. If its rank were six, \(F_6=K\) again. Thus
\[
                L=F_6\cap K=F_5+CF_5,\quad \dim L=5.
\tag{1}
\]

We first exclude \(\delta=0\). If \(L\) is invariant, causally project it by its same-clock earliest pivots, preserving the true scalar moments because it is pure. The degree-at-most-six projected scalar primitive discrepancy is in the image of \(F_7\), since both the original error and the correction from \(AL\subset F_7\) are there. This range has rank \(f_7-5=2\). If \(L\) is noninvariant, \(L+CL=K\) is in \(F_7\). On the actual principal exterior array, the degree-six scalar error range is contained in \((F_7+AK)|_{\rm ext}\), of rank at most \((7-6)+(6-5)=2\), because \(AL\subset F_7\). Either range contradicts the three-detector primitive test: choose the first three distinct nonzero base-live retained labels, with hull \(V_3\), and use \(XV_3\mathcal P_2\) of degree at most six. These inputs are zero through the three witnesses, and their primitive evaluations have rank three (a kernel primitive of degree at most seven would have four distinct double roots, namely zero and those three labels). Projected constant bases merely give nonzero scaling at each base-live witness. The scalar moments, preserved in the projected test, ensure these witnesses exist.

Thus \(\delta=1,f_7=8,L_7(\mathbf c)\in F_7\). Moreover \(K\subset F_7\): every literal ghost axis is in \(E_7=\operatorname{Ann}(d\mathcal P_4)\); its scalar degree-at-most-seven profile is orthogonal to \(\mathcal P_6\) by the true ordinary pairing, hence is a multiple of \(L_7\), which itself is pure. Consequently the exterior \(F_6,F_7\) traces have ranks one and two respectively.

Let \(T\) be the actual principal exterior array on the fourteen physical rows outside \(K\). The scalar degree-\(\le6\) error lies in
\[
                \mathcal R_7=(F_7+AK)|_{\rm ext},
                        \qquad\dim\mathcal R_7\le2+1=3,
\tag{2}
\]
again by \(AL\subset F_7\). At the first three distinct nonzero exterior labels, the anchored polynomial space \(XV_3\mathcal P_2\) vanishes through their actual prefix and gives rank-three primitive outputs. Therefore its three discrepancy vectors span the **whole** range (2). At every exterior origin occurring through this prefix, those discrepancies are zero; hence every exterior \(F_7\) vector would be zero there, contrary to \(L_7(0)\ne0\). We have proved that **no exterior origin can precede the third distinct nonzero exterior witness**. No ordinary order for a principal or projected array is asserted.

## 2. An invariant \(L\) is impossible even at a retained zero-clock ghost

Suppose \(L\) is invariant. Causally project it within \(K\), removing its five earliest independent same-clock pivots. Write \(\pi\) for the reduction, \(E\) for zero reinsertion, \(Q=I-E\pi\) for the projection onto \(L\), \(X'=\pi CE\), \(A'=\pi AE\), and \(v=\pi\mathbf1\). The reduction is clock-commuting and causal. All fourteen actual exterior rows are retained unchanged, with \(v_i=1\); exactly one ghost slot remains. The true ordinary scalar moments of \(v\) are preserved by the functional \(b^{\mathsf T}E\), since all removed vectors are pure.

For \(\deg p\le5\), its projected primitive error is
\[
 A'p(X')v-(Jp)(X')v
       \in\mathcal R'=\pi F_6+\pi A L,\qquad
                  \dim\mathcal R'\le(6-5)+(5-4)=2 .
\tag{3}
\]
Indeed \(AF_5\subset F_6\) and \(F_5\) is codimension one in \(L\). At the first three distinct nonzero retained base-live labels (where \(v_i\ne0\)), if no base-live origin occurs through their prefix, \(V_3\mathcal P_2\) gives rank-three primitive values, contradicting (3). There must be a base-live origin. The anchored \(XV_3\mathcal P_1\) has rank-two primitive evaluations and its discrepancy vectors span \(\mathcal R'\). On their original projected prefix these vectors equal \(-v_i Jp(c_i)\). In particular every member of \(\mathcal R'\) is \(v_i\) times a clock-polynomial value on that prefix, and is zero at every origin or base-zero row there.

This base-live origin cannot be an exterior row: the first three proper retained witnesses occur no later than the first three distinct nonzero actual exterior labels (all exterior rows are retained base-live), contrary to (2). It must therefore be the single retained ghost slot at zero. Denote its actual reduction functional on original coordinates by \(\lambda\). It is supported only on original zero-clock ghost coordinates, and \(\lambda(\mathbf1)\ne0\) by base-liveness. Formula (3) gives \(\lambda(F_6)=\lambda(AL)=0\).

In fact \(\lambda(A E_6)=0\). The retained row at this first base-live origin kills the scalar projected inputs \(p(X')v\) for all \(\deg p\le5\), since the discrepancy and primitive at zero both vanish. Its prefix has at most two distinct nonzero base-live labels plus the zero; interpolation at these at most three labels gives zero grouped sums of actual row taps weighted by their \(v\)-values. All other rows in its prefix with zero base have zero entries of every \(\pi F_6\) vector, by the spanning property just proved. Thus every \(\pi E_6\) vector in this prefix is \(v_i\) times a function of its clock, and the grouped tap sums kill it. Therefore the row of \(A'\) kills \(\pi E_6\). For original \(E_6\) inputs, reinserting and adding their removed part in \(L\) gives the same zero under \(\lambda A\), since \(\lambda A L=0\).

We must not assume that \(\lambda\) is multiplicative on coordinatewise products; the retained ghost is not a literal stage. Instead examine actual rooted products at its zero-clock support.

Every pure \(F_6\) vector is killed by \(\lambda\), and every unary extension of an input through grade six is killed by \(\lambda A E_6=0\). At the zero-clock ghost block a leaf-child branch contributes \(\mathbf c=0\); any other root branch factor restricts to its genuine pure part of the same grade, since its scalar profile is a positive power of the clock. Thus for a nonleaf tree of grade seven with at least two root children, all nonzero possibilities for their extension grades (each at least two) are
\[
                              2+5,\quad 3+4,\quad 2+2+3 .
\tag{4}
\]
The restriction of \(F_5=F_4+CF_4\) to the zero-clock block equals that of \(F_4\), so a \(2+5\) product on this block agrees with a genuine product in \(F_6\). A \(2+2+3\) product reduces to \(4+3\) by \(F_2F_2\subset F_4\). For \(3+4\), if \(F_3\) is noninvariant, its unit next gain gives \(F_4=F_3+CF_3\), so this restriction agrees with a genuine \(F_3F_3\subset F_6\) product.

If \(F_3\) is invariant, on the zero-clock block its pure restriction has dimension at most one: it splits by numerical clocks and contains the genuine \(\mathbf g=A\mathbf c-\mathbf c^{\odot2}/2\), with \(g_1=c_1^2/2\ne0\) at the literal first nonzero clock (a zero first row would contradict \(L_7(0)\)). If \(\mathbf g\) is nonzero at the zero block, that rank-one restriction equals \(F_2|_{0}\), and the \(3+4\) product is again a grade-six pure product there. If the restriction is zero, the product vanishes there outright. The sole other possibility is \(F_3=\operatorname{span}(\mathbf g,h_0)\), with \(\mathbf g\) supported entirely at the one proper clock \(\gamma=c_1\), and \(h_0\) supported at zero. This is impossible already in the original tableau, as follows.

The scalar cubic defect \(\mathbf j=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\) is in \(F_3\). Its coefficient on \(\mathbf g\) at clock \(\gamma\), read at the literal first stage, is \(4\gamma/3\). Until the first physical row with nonzero clock different from \(\gamma\), every physical \(\gamma\)-row has \(\mathbf j_i=\gamma g_i+\gamma^3/6\), since all its input clocks are zero or \(\gamma\). The two equalities force \(g_i=\gamma^2/2\) at all these \(\gamma\)-rows. At the first different nonzero clock \(t\) (guaranteed by scalar moments), \(A\mathbf g\in F_3\) vanishes, so the total tap into all preceding \(\gamma\)-rows is zero. Its quadratic and cubic defects are likewise zero. All other previous input clocks are zero, so these two exact primitive conditions force the same diagonal to be \(t/2\) and \(t/3\), impossible. This eliminates that last invariant-cubic possibility.

Hence every product in (4) is killed by \(\lambda\), by identifying its restriction with a true grade-six pure product. Through grade six all nonleaf weights are killed as well, because their scalar profile vanishes on the zero block and their pure parts are in \(F_6\). At grade seven the unary case was proved above. In any zero-profile combination of trees, the coefficient of the single-vertex constant profile is zero (all other scalar profiles have positive degree). Therefore \(\lambda(F_7)=0\). But \(\lambda(L_7(\mathbf c))=L_7(0)\lambda(\mathbf1)\ne0\). This contradiction excludes invariant \(L\), without claiming full rooted transport through the nonmultiplicative projection.

## 3. A noninvariant \(L\) excludes invariant \(F_3\) and every nonsingleton quadratic clock support

Now suppose \(L\) is noninvariant. Then \(K=L+CL\) by dimensions in (1).

If \(F_3\) were invariant, causally project it within the six ghost slots. The retained ghost space \(K'\) has exactly four physical coordinate slots. The literal unit steps \(F_5=F_4+CF_4,\ L=F_5+CF_5,\ K=L+CL\) give
\[
                 \pi F_4=\mathbb R h,\quad
                 \pi F_5=h\mathcal P_1,\quad
                 \pi L=h\mathcal P_2,\quad K'=h\mathcal P_3 .
\]
These powers are independent by the actual ranks. In particular each of the four retained ghost slots has nonzero \(h\), and their numerical clocks are distinct. The true projected scalar degree-\(\le3\) discrepancy lies in the line \(\pi F_4=\mathbb R h\), since the omitted \(F_3\) contribution extends into \(F_4\). At the first two distinct nonzero base-live retained labels \(a,t\), \(V_2\mathcal P_1\) would give rank two if no base-live origin preceded the second (primitive degree at most four versus the root zero and two proper double roots). Hence there is a base-live origin; the anchored cubic \(XV_2\) gives a nonzero primitive evaluation column (six root multiplicities versus degree four) and forces \(h=0\) at that origin. It cannot be any of the four retained ghost slots, where \(h\ne0\). Therefore it is an exterior origin preceding the second distinct nonzero exterior label, contradicting (2). This excludes invariant \(F_3\).

If the actual quadratic defect \(\mathbf g\) has support at at least two numerical clocks, \(F_3=\mathbf g\mathcal P_1(C)\) by rank two. All the subsequent actual unit clock steps, including noninvariant \(F_3,L\), now give
\[
 F_4=\mathbf g\mathcal P_2,\quad F_5=\mathbf g\mathcal P_3,\quad
 L=\mathbf g\mathcal P_4,\quad K=\mathbf g\mathcal P_5.
\]
As \(K\) is the whole six-slot literal space, every ghost has nonzero \(g_i\), and all six ghost clocks are distinct. The prior [five-distinct-ghost monomial obstruction](../dirk14-width-twenty-tight-five-distinct-quadratic-ghosts-exclusion/README.md) uses just these properties and the genuine \(F_3,F_4,F_5\) bands, not an upper bound of five on the ghost count. For completeness its local argument is: the product \(\mathbf g^{\odot2}\in F_4\) identifies \(g_i=G(c_i)\) on the active ghosts for a nonzero quadratic-at-most \(G\). The first exterior must have at least four prior ghosts; otherwise the three true zero marks \(A(C^j\mathbf g)\), \(j=0,1,2\), kill all earlier taps by distinct-clock Vandermonde, and a diagonal-only exterior has nonzero quadratic defect at a proper clock or a zero row at zero, both impossible. On these first four actual distinct ghost rows, \(A\mathbf g=A G(\mathbf c)\) at each prefix, with true scalar errors \(A c=c^2/2+\mathbf g\), \(A c^2=c^3/3+\mathbf g R(c)\) and \(A\mathbf g=\mathbf g T(c)\) for affine \(R,T\). Comparing the two degree-at-most-three scalar polynomials at four distinct clocks gives \(G\mid JG\). A nonzero polynomial dividing its primitive from zero is a monomial, since every root gains one multiplicity and the primitive also has root zero. Thus \(G(x)=\kappa x^m\), \(m=0,1,2\). At the first proper exterior the same three zero marks kill preceding ghost tap sums for exponents \(m,m+1,m+2\). Choose two distinct positive exponents among these (at most four); their true scalar primitives are exact by \(F_5\subset K\). The two yield incompatible diagonal values \(a/(r+1)\) at its nonzero clock \(a\). This argument covers six ghosts word for word.

Therefore the remaining subcase is the original singleton quadratic support and noninvariant \(F_3\).

## 4. Transfer of the exact singleton-cubic local proof to five later ghost slots

The quadratic defect is supported on one numerical clock \(\alpha=c_1\ne0\). Project its actual clock-local line \(F_2=\mathbb R\mathbf g\) at its earliest pivot, the literal first row. The retained ghost space \(K'\) has exactly five physical coordinate slots. All the earned noninvariant unit clock advances give
\[
 \pi F_3=\mathbb R h',\quad \pi F_4=h'\mathcal P_1,\quad
 \pi F_5=h'\mathcal P_2,\quad \pi L=h'\mathcal P_3,\quad
 K'=h'\mathcal P_4 .
\tag{5}
\]
Again the five actual retained ghost slots have distinct clocks and nonzero \(h'\)-values.

The local support part of the [singleton-quadratic proof](../dirk14-width-twenty-tight-one-clock-moving-cubic-singleton/README.md#1-a-local-quadratic-and-the-complete-four-slot-ghost-flag) applies with five rather than four retained slots. Indeed \(A\mathbf g\notin F_2\): if it were, at the first physical row of clock different from \(\alpha\) all preceding clocks would be \(\alpha\), with equal nonzero quadratic defects \(\alpha^2/2\); \(A\mathbf g=0\) there would kill their total taps. Its row sum then equals its diagonal, and its zero quadratic defect forces its clock and diagonal zero. All earlier rooted weights are constant across the single-clock prefix by induction, so all its nonleaf weights vanish and the actual \(L_7(0)\) pure relation is impossible. Choose \(h'=\pi A\mathbf g\). The local products \(\mathbf g^{\odot2}\in F_4,\ \mathbf g\odot A\mathbf g\in F_5\) project to vectors supported at at most one clock. By (5) the required head multipliers of degrees one and two have at least four other distinct roots, so their projection is zero and these products belong to \(F_2\). They force \(\mathbf g,A\mathbf g\) to be constant separately on the nonzero \(\mathbf g\)-support. Any later physical peer of that support would then have zero \(\pi A\mathbf g\)-value, contrary to (5). Thus \(\mathbf g=(\alpha^2/2)\mathbf e_1\) and the projection simply removes the first stage.

The original \(\mathbf h=A\mathbf g-\alpha\mathbf g\) is supported on precisely the other **five** ghost rows, its entries all nonzero and their clocks distinct; \(h_i=g_1 a_{i1}\) for \(i>1\). The original \(F_3,F_4,F_5\) are \(\mathbb R\mathbf g+\mathbf h\mathcal P_j(C)\) for \(j=0,1,2\), respectively. Every exterior tap to row 1 is zero, and the true \(A\mathbf h,A(C\mathbf h)\) vanish at every exterior. If the first exterior had at most two prior cubic ghosts, their two marked Vandermonde moments would kill all earlier taps. Since its diagonal-only row would have either nonzero quadratic defect or a zero row, this is impossible. Hence the first three cubic ghosts are literally rows 2,3,4. The first exterior is proper by (2), so no old factorization of exterior taps is needed to earn this point.

The first-two actual cubic-row formulas in §3 of the singleton proof now transfer unchanged: their local prefix, singleton quadratic, true \(F_3\), and distinct nonzero cubic heads are exactly the same. More explicitly their two clocks \(a,b\) are nonzero (for the second, after deleting the first quadratic row the scalar degree-two error lies in \(\mathbb R\mathbf h\) on the retained prefix; the anchored quadratic \(x(x-a)\) excludes \(b=0\) by its nonzero \(h_b\) read). The first clock differs from \(\alpha\), and the two actual prior taps, obtained from the exact quadratic/cubic equations, give \(a\ne3b,\ b\ne3a\). Normalize by \(a\) as in the pinned proof. All subsequent local **third and fourth cubic equations** in the [third-row reduction](../dirk14-width-twenty-tight-third-moving-cubic-ghost-exterior-reduction/README.md) and [fourth-row reduction](../dirk14-width-twenty-tight-fourth-moving-cubic-radau-reduction/README.md) use only these original local rows and the stated \(F_2,F_3,F_4,F_5\) bands. The fifth later cubic ghost never contributes to these prior rows by physical triangularity. We can therefore transfer their exact guarded algebra as follows.

* If the fourth cubic ghost precedes the first exterior, it has exactly the first quadratic and three earlier cubic ghosts in its actual prefix, with the same local equations (2) of the fourth-row reduction. That proof excludes the nonsingular third case and forces the singular values \(5r^2-22r+5=0,\ c=5(1+r)/4,\ d=(27-5r)/12\), with nonzero original hull denominator. The [final complete tight proof](../dirk14-width-twenty-tight-nonterminal-complete-exclusion/README.md#3-the-true-residual-at-the-surviving-norm-root-contradicts-both-placements) evaluates the **original** residual \(R_1=-25(15r+13)/6561\ne0\) at this very fourth ghost, excluding this placement. This contradiction is entirely local, regardless of whether the fifth cubic ghost is before or after the first exterior.
* If the first exterior precedes the fourth cubic ghost, it is after exactly three cubic ghosts. The third-row proof forces the same singular third and the first exterior clock \(c\), with its actual diagonal zero. Those are its true local scalar/marked equations through degree four; no extra later ghost has been included in that prefix.

It remains to check that in the second placement there cannot be two or more exterior rows before the fourth cubic ghost. This needs particular care here because repeated numerical exterior labels are allowed.

The first exterior's three cubic-ghost taps form a nonzero vector in the line annihilating the two independent true marks \(\mathbf h,C\mathbf h\) on clocks \(1,r,c\). All three entries of this tap vector are nonzero: a vector supported at at most two of these distinct nonzero-head labels cannot kill the two marks. Consider a second actual exterior before the fourth cubic ghost. Its cubic-ghost taps are proportional by the same two marks, with multiplier \(\tau\). Its first quadratic tap is zero, its additional tap to the earlier exterior is \(\mu\), and its own diagonal is \(\epsilon\), with clock \(T\). Every exterior's scalar primitives through degree four are exact since \(F_5\subset K\); hence
\[
              \tau JP(c)+\mu P(c)+\epsilon P(T)=JP(T)
                                      \qquad(\deg P\le4).
\tag{6}
\]
The exact comparison from §1 of the complete tight proof forbids \(T\ne0,c\): using \((X-c)(X-T)\) and its clock multiple in (6) and scaling by \(c\), elimination gives \(6(T/c)^2(T/c-1)^3=0\). If \(T=0\), then a literal exterior origin has appeared before the third distinct nonzero exterior witness (indeed the only prior exterior label is \(c\)), contrary to (2).

If \(T=c\), use the actual scalar degree-two Vandermonde tests at the three distinct prior ghost clocks. The two exterior rows have equal pooled coefficients at each clock. At label 1 no earlier exterior contributes and the first exterior's ghost tap there is nonzero, so \(\tau=1\). Their two actual \(A(C^2\mathbf h)\)-values are then equal and nonzero: the first three ghost taps annihilate \(\mathbf h,C\mathbf h\) and cannot also kill \(C^2\mathbf h\) by the three-column Vandermonde. The interposed exterior itself carries \(\mathbf h=0\). Since \(A(C^2\mathbf h)\in F_6\) and the exterior \(F_6\) trace has rank one, the two actual exterior head evaluations coincide.

We now show this repeated same-clock pair would have identical entries on **all** of \(E_7\), even without a nonzero weight or a singleton support assumption. Write \(\mathbb R w\) for the exterior \(F_6\) trace. The rank-two exterior \(F_7\) contains \(w,Cw,L_7(\mathbf c)|_{\rm ext}\). At least one of the last two is independent of \(w\): otherwise \(Cw\) proportional to \(w\) would make \(w\) supported at a single numerical clock, and the same proportionality for \(L_7(\mathbf c)|_{\rm ext}\) would make its values zero at all the other at least twelve distinct dirty labels, impossible for a nonzero degree-seven polynomial. Thus \(F_7|_{\rm ext}\) is spanned by \(w\) and either \(Cw\) or \(L_7(\mathbf c)|_{\rm ext}\). At any equal-clock pair with equal \(w\)-values, both spanning evaluations coincide. Scalar polynomials also coincide, proving equality on \(E_7\).

The actual ordinary spaces \(E_j\), \(7\le j\le11\), are not clock-invariant: their annihilators are \(d\mathcal P_{11-j}(C)\), not invariant on at least thirteen distinct actual dirty labels. Their true unit gains through full \(E_{12}\) therefore have the exact form \(E_{j+1}=E_j+CE_j\). Equal evaluation at a same-clock pair persists under each such advance, contradicting \(E_{12}=\mathbb R^{20}\). This excludes \(T=c\) without deleting a stage, assuming a nonzero pool on that label, or comparing weights. In particular the argument also covers two physical stages one of which happens to be clean.

Thus precisely one exterior can interpose before the fourth cubic ghost. In this actual row's prefix it contributes at clock \(c\) with zero \(\mathbf h\). The old one-interposed fourth-clock equations (2) and their original residual audit in §§2–3 of the complete tight proof apply on exactly this prefix: the extra scalar tap contributes \(aH_3(c)\) and \(acH_3(c)\) to the two marked residuals there, while the actual hull input vanishes at \(c\). They force \(d=(27-5r)/12\), but at that true clock the original residual difference is
\[
                         R_2-cR_1=\frac{160(5r+213)}{19683}\ne0
\]
by the same coprimality with \(5r^2-22r+5\). The exact old denominator guards are inherited only from those identical local equations, not from a presumed rank or later ghost count. Nothing after this fourth cubic ghost contributes. This final contradiction excludes the singleton quadratic moving case too.

The invariant and noninvariant \(L\) alternatives are now both exhausted, proving the scoped six-ghost theorem.

## Replay

The shared verifier pins the exact inherited local arithmetic and proofs. The compact new replay checks the degree, dimension and rooted-partition transfers; no old large determinant or resultant receipt is copied. The local chronological transfers and repeated-clock full-rank contradiction are mathematical proofs, not a new end-to-end native Lean certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
