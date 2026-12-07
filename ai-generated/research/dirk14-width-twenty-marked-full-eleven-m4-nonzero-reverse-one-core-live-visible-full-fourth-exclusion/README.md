# Full-eleven M4-double: visible quartic exclusion with a fully represented forward core

**Scoped theorem.** Consider the original real ordinary lower-triangular width-twenty order-fourteen rank tuple \((13,15,16,17,19,20)\), with one reverse invariant direction, live numerical \(q\)-pools and \(d\notin U_r\). Then:

* Failure of \(C(2)\) with \(z=\dim U_f=2\) is impossible.
* Under \(C(2)\), every genuinely visible quartic cell with \(U_f\subset F_4\) and \(z=2\) or \(3\) is impossible. In particular a visible \(f_4=z+1\) is excluded in both these ranks.

The proof of the second assertion works whenever a true original zero-clock row is already known to evaluate every positive-grade rooted weight through grade eight to zero, even if the entire physical matrix row is not zero. The first assertion earns this weaker but sufficient property by a genuine aggregate-tap induction, not by assuming stage order two. Missing forward-core components in \(F_4\) and the invisible reflected cubic remain separate.

## 1. True origin and fixed visible profile

Use the [one-core live profile dispatch](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-profile-dispatch/README.md). Grades are rooted tree order minus one. The actual \(\tau\) is the single forward clock supporting \(U_r\), \(d=\lambda q+u_d,\lambda\ne0\), with \(q\perp U_r\). The true bands are
\[
 M_3=\mathbb Rd,\quad M_4=U_r+q\mathcal P_1,\quad
 M_5=U_r+q\mathcal P_2,\quad M_6=U_r+q\mathcal P_3,\quad
 M_7^0=U_r+q\mathcal P_4 .
\]
The nonterminal/terminal marking is literal, \(b_s\ne0,c_s=1,Ae_s=0\). Each \(F_4\) vector has an admissible polynomial profile \(P\in\mathcal P_4\), with
\[
                   d f=u'_d+\lambda q P(C),\quad u'_d\in U_r,
                  \qquad f_i=P(c_i)\quad(c_i\ne\tau,\ q_i\ne0).
\tag{1}
\]
The kernel of the profile map is contained in \(U_f\); its rank is at most one. At least twelve distinct numerical \(q\)-pools are nonzero, at least eleven off \(\tau\).

Suppose for now an actual zero-clock row \(i_0\ne s\) evaluates all positive-grade rooted vectors through grade eight to zero. Consequently every true pure grade at most eight vanishes there. The actual \(G_7=F_6+CF_6\) has rank seven and is terminal-zero. The possible extra scalar line \(L_7(\mathbf c)\in F_7\) cannot occur, since \(L_7(0)=-1\ne0\) at this row. Thus \(F_7=G_7\). Its genuine terminal scalar model is
\[
 e_s=G(\mathbf c)+u_s+hS(C),\quad G=xD,\quad
 D=L'_7/56,\quad \deg S\le6-z .
\]
Indeed its scalar profile is anchored at zero, takes value one at the terminal, and is orthogonal to \(\mathcal P_5\) for \((1-x)dx\) by the true ordinary pairing. These are exactly the fixed Lobatto scalar conditions. Under \(C(2)\) the literal zero first row provides this property immediately.

The off-core weighted clean axes, namely \(q_i=0,\ b_i\ne0,\ c_i\ne\tau,\ i\ne s\), have the true scalar kernel representations of §2 in the profile dispatch. At any such axis other than \(i_0\), evaluation at the actual model-zero row forces the scalar cardinal to vanish at zero, so its clock is a proper \(D\)-root; another off-core weighted clean at zero would contradict its own cardinal value one. Because \(F_7=G_7\) and \(Ae_s=0\), the actual clean-column formula has no extra scalar correction. The fixed ordered proper-cardinal primitive gate permits at most one proper clean, with at most the additional \(i_0\) at zero.

The profile contrast of §3 of the dispatch thus applies with exactly the same fixed-hull conclusion as in \(C(2)\). A nonzero profile forces two off-core weighted cleans, the actual \(i_0\) at zero and one proper root \(r\), and \(\tau\) another distinct proper root of \(D\). Up to scale,
\[
                        P(x)=\frac{D(x)}{(x-r)(x-\tau)} .
\tag{2}
\]
The scale may be normalized to the monic quartic for the fixed arithmetic. In particular \(P(r),P(\tau),P(0),P(1)\) are nonzero. The proof used only the true model-origin row and \(F_7=G_7\), not its full physical zero row.

## 2. Full fourth-core inclusion restores the actual mask algebra

Assume \(2\le z\le3,\ U_f\subset F_4\) and a nonzero visible profile. The actual forward strips are \(F_6=U_f+h\mathcal P_{5-z}, F_7=U_f+h\mathcal P_{6-z}, F_4\subset U_f+h\mathcal P_{3-z}\), with \(h\perp U_f\), \(U_f\) clock-invariant. Comparing the actual ordinary products \(bh,b C^{5-z}h\) in \(M_6\) on at least eleven off-core dirty clocks yields
\[
                         bh\in U_r+q\mathcal P_{z-2}.
\tag{3}
\]
The polynomial comparison is exact: its degree is at most \(3+5-z\le6\), so the resulting degree-\(3\) cap on its clock shift lowers the original degree to \(z-2\).

The genuine forward unit clock gains and the actual terminal identity give
\[
 E_8=\mathcal P_7(\mathbf c)+U_f+h\mathcal P_{7-z},\qquad
 E_9=\mathcal P_7(\mathbf c)+U_f+h\mathcal P_{8-z}.
\]
Multiplying the terminal identity by \(C-I\) pays the reduction of scalar degree eight with nonzero leading coefficient. Moreover \(E_9+CE_9+C^2E_9\) has annihilator exactly \(U_r\) by \(M_4=U_r+q\mathcal P_1\) and the head degree comparison at the many dirty labels. Its dimension nineteen therefore makes the numerical representation \(\mathcal P_7+U_f+h\mathcal P_{10-z}\) direct, giving at least \(11-z\) distinct actual \(h\)-support labels. No assertion of true pure grade ten is needed for that numerical closure.

For any pure \(w\in F_8\), its scalar component in the \(E_8\) strip is orthogonal to \(\mathcal P_5\). Indeed the \(U_f\) part has zero ordinary local sums, and (3) makes the head-polynomial part pair zero with \(b\mathcal P_5\) using the precise signed degree budget
\[
                            (z-2)+(7-z)+5=10 .
\]
The true model-origin row makes the scalar component vanish at zero, hence it is a multiple of \(L_6+L_7\). If \(w\) is terminal-zero, its scalar coefficient vanishes too, since both \(U_f,h\) are terminal-zero and \((L_6+L_7)(1)=2\).

Now for any clock-local \(u\in U_f\subset F_4\) and \(v\in F_4\), the genuine product \(uv\) is pure grade eight, terminal-zero and localized at that clock. Its remaining head polynomial in \(h\mathcal P_{7-z}\) must vanish: local orthogonality of the invariant part and \(h\) forces it zero at the at least \(10-z\) other head-support labels. Thus \(uv\in U_f\). In particular \(U_f\) is a real coordinatewise algebra, closed under multiplication by actual \(F_4\) vectors. Each localized finite coordinate algebra is spanned by disjoint full indicator classes: choose a vector separating the distinct nonzero evaluation functionals and interpolate the class indicator by a polynomial in it with zero constant term. Applied at each clock this gives a literal indicator basis \(m_j\) of \(U_f\), with disjoint physical supports. These are genuine grade-four masks, not assumed coordinate axes.

Clear the \(U_f\) component of a true nonzero-profile quartic, obtaining \(f=hR(C)\in F_4\), \(0\ne R\in\mathcal P_{3-z}\). Each localized \(U_f\) vector has zero profile, since its scalar profile of degree at most four vanishes at all other off-core dirty clocks. Thus clearing \(U_f\) leaves the profile (2) unchanged. Multiplication by each mask indicator preserves \(U_f\) by the just-proved grade-eight result, so \(m_j f\) is a multiple of \(m_j\); orthogonality \(f\perp U_f\) makes it zero. This pays the actual mask values even if \(R\) has a root at a mask clock.

## 3. Restore the exact quartic at the exceptional core clock

Outside \(\tau\) and the masks, every \(h\)-live raw coordinate is dirty (\(q_i\ne0\)): if \(q_i=0\), (3) forces \(b_i=0\), and the literal zero-\(b,q\) axis outside the core belongs to \(U_f\) by the true local characterization. That contradicts the chosen disjoint mask supports and \(h\perp U_f\). Thus (1) gives \(h_iR(c_i)=P(c_i)\) at every unmasked head outside \(\tau\).

At \(\tau\), if \(R(\tau)=0\), the actual \(f\)-values are zero there. Equation (1) and \(q\perp U_r\), \(P(\tau)\ne0\), imply the whole localized \(q_\tau=0\). By (3), \(b h_\tau\in U_r\). The localized head \(h_\tau\) is terminal-zero, orthogonal to \(U_r\), and has zero local \(q\)-pair. The exact local characterization of \(U_f\) in the profile dispatch therefore puts \(h_\tau\) in \(U_f\); since \(h\perp U_f\), its entire local restriction is zero. No numerical inversion of \(R\) at a pole was used.

Suppose now \(R(\tau)\ne0\). The true \(f^2\in E_8\) is annihilated by \(U_r\subset M_4\), so the single core relation at \(\tau\) annihilates \(1,h,h^2\). Furthermore the local \(E_4\)-trace at \(\tau\) is the same as the \(E_7\)-trace: it spans the unit, the actual masks, and \(h=f/R(\tau)\) there. The local annihilator of \(E_7\) is exactly \(U_r|_\tau\), since a localized annihilator in \(M_6=U_r+q\mathcal P_3\) cannot have a nonzero head part on the many other dirty labels.

Each grade-four mask multiplier preserves the local \(U_r\): its product with the core relation annihilates \(E_5\) by the genuine grade \(4+5=9\) pairing, and is clock-local, hence belongs to that same local annihilator. The one-dimensional reverse line therefore lies entirely in one actual mask or entirely off the masks. Since \(hR=f\) vanishes on every mask, \(h\) is zero on their portions at \(\tau\) in the present nonzero-\(R\) case.

The unmasked physical fibre at \(\tau\) has at most two dimensions after the core relation, from its local span of the unit and \(h\), hence at most three raw rows. If the core is on the unmasked block, its annihilations of \(1,h,h^2\) show that any repeated raw dimension is an actual difference of two equal-amplitude rows (three distinct amplitudes would contradict Vandermonde, and three all-equal amplitudes would have two local annihilators instead of one). If the relation is on a mask, the unmasked block already has full local trace of dimension at most two. In either case each distinct unmasked amplitude class has zero sum of every \(U_r\) vector, and \(q\) has equal entries on any actual duplicate class by \(q\perp U_r\).

Every unmasked class with nonzero amplitude \(h_*\) has nonzero \(q\)-pool. Otherwise all its individual \(q\)-entries vanish (there is at most the one duplicate), and (3) makes its restricted ordinary weights belong to \(U_r\) after division by the nonzero common amplitude. Its local indicator is orthogonal to \(U_r\), kills \(q\), and has ordinary product in \(U_r\). It would belong to \(U_f\) by the exact local characterization, impossible since it is disjoint from all mask supports.

Pool the true identity (1) on a nonzero-amplitude class. Its \(u_d,u'_d\) sums are zero, so using \(d=\lambda q+u_d\) gives \(h_* R(\tau)=P(\tau)\) by its nonzero \(q\)-pool. This holds at every live unmasked head at the actual core clock. Thus the quartic fit has been restored globally on all unmasked heads, whether or not the core contains repeated physical coordinates.

## 4. The fixed first-current obstruction

Clear the actual mask values of \(P(\mathbf c)-f\), obtaining a true \(\Theta\in E_4\) with model \(P\). It is supported only on unmasked head-zero rows. These have numerical clocks among the fixed Lobatto nodes by the terminal identity, and the only possible nonzero labels of \(\Theta\) are \(0,r,\tau,1\), because of (2). The actual off-core weighted clean \(r\) is unmasked (its ordinary product cannot belong to \(U_r\)) and head-zero by (3). Its actual \(\Theta\)-value \(P(r)\) is nonzero.

Thus the first nonzero physical row of \(C\Theta\) is a proper clean clock \(a\in\{r,\tau\}\). The actual grade-seven pure commutator \((CA-AC-A^2)(C\Theta)\) vanishes there because all \(F_7=U_f+h\mathcal P_{6-z}\) values there are zero. Its first-current diagonal square refunds the actual diagonal. The true scalar primitive at that row then forces \(J[xP](a)=0\), since its grade-six error vanishes there. The [rank-one visible cubic proof](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-rankone-visible-complete/README.md), §3, checked this exact fixed quartic integral for all thirty ordered distinct roles from the six proper \(D\)-roots, with residue product 1033 modulo 1361. The root and denominator lifting guards depend only on (2), not on the former rank-one premise. Contradiction.

This proves the asserted visible-quartic obstruction for every fully represented fourth core under a genuine model-zero origin. Under \(C(2)\) it applies directly. Since the visible profile rank is at most one with kernel inside \(U_f\), a rank \(f_4=z+1\) automatically contains all of \(U_f\).

## 5. Non-C(2) rank two earns a true low-model origin

Suppose \(z=2,\ d\notin U_r\), and \(C(2)\) fails. The profile dispatch already gives \(F_3=U_f,f_4=3,f_5=4\), with a nonzero visible quartic profile (since \(f_4>z\)). Its actual joint third-grade hiding gives exactly two nonzero joint-amplitude classes with indicators spanning \(U_f\): there are at least two by rank and at most two by invariant dimension. Both have one clock, \(q=b=0\) pointwise on their supports, since every \(bf_3\in M_3\cap U_r=0\) and \(qf_3=0\). The core is supported entirely on one such class or outside them by the joint-third-grade invariance. Each class is therefore a literal singleton, or one of them has two copies if it contains the core difference: its localized subspace orthogonal to the reverse relation belongs to \(U_f\) by the local characterization, with dimension one on that mask. In the latter case the two actual copies agree on every rooted weight through \(E_9\), because the core annihilates \(E_9\). The head \(h\) vanishes pointwise on each mask by its orthogonality to both \(U_f,U_r\).

Delete all raw rows of these two masks by principal selection, leaving a numerical triangular array \(B\) with bases one. Ordinary scalar quadrature is unchanged because the masks are pointwise \(b\)-zero. The forwarded scalar errors for inputs of degree at most three lie in a single vector line \(g\), the exterior part of the true \(F_4/U_f\). Indeed the omitted scalar contributions are the constants \(p(t_j)\) on each mask times the aggregate \(A m_j\in F_4\); the genuine primitive errors are also in \(F_4\). Thus
\[
                            Bp-Jp\in\mathbb Rg\qquad(\deg p\le3).
\tag{7}
\]
There are at least two distinct nonzero retained labels by the ordinary moments. Let \(a,b_*\) be the first two such labels. If no retained zero-clock row occurs before the second, then the degree-three family \((x-a)(x-b_*)\mathcal P_1\) vanishes on the entire prefix through that debut. Its two primitive evaluations have rank two: a kernel primitive would have roots at zero and double roots at \(a,b_*\) in degree at most four. This contradicts (7). So a zero-clock retained row occurs before the second distinct nonzero label.

Use the degree-three anchored input \(x(x-a)(x-b_*)\). Its entire prefix inputs and outputs vanish again, and its primitive values at the two nonzero labels are not both zero by the same double-root count. Thus its error multiplier of \(g\) is nonzero. It follows that \(g=0\) at every zero-clock row in this prefix, and its values are equal at all repetitions of the first nonzero label \(a\).

Take the first retained zero row \(i_0\). All preceding unmasked raw rows, if any, have the same nonzero clock \(a\) and equal \(g\). The scalar law (7) on the constant gives equal retained row sums at these rows. Their actual aggregate taps \(A m_j\) to each fixed mask class are equal too, because \(A m_j\in F_4\) and its exterior is a multiple of \(g\). By induction on rooted trees, all those preceding unmasked rows have equal values for every rooted weight through grade ten: the leaf is constant; for an extension of a tree of grade at most nine, all earlier unmasked inputs are in the same-clock group with equal previous tree values by induction, their retained row sums agree, and the actual mask inputs have equal values within each mask class, with equal aggregate taps. The latter is automatic for a singleton and follows from the true duplicate relation annihilating \(E_9\) otherwise. Rooted products preserve equality. This argument does not assert that repeated rows are impossible when a reverse relation is present.

At \(i_0\) itself, \(g=0\), and (7) on \(1,x\) gives zero total tap to the preceding common nonzero clock and zero own diagonal (if there are no preceding unmasked rows, just zero diagonal). Its aggregate taps to each entire mask also vanish because \(A m_j\in F_4\) and \(g=0\) there. Consequently every extension of a tree of grade at most nine has zero weight at the original physical \(i_0\): the common earlier unmasked values have zero aggregate coefficient, each mask's common value has zero aggregate coefficient, and the own diagonal is zero. The recursive products make every positive-grade tree vector through grade ten zero there. This proves the required actual pure model-zero origin through grade eight. It does **not** require that individual taps into a duplicate class vanish, or that the whole physical matrix row be zero.

We have now paid all premises of §§1–4: \(U_f=F_3\subset F_4\), the genuine model-zero origin and terminal-zero \(F_7\), and a visible quartic (rank-three \(F_4\) exceeds \(z=2\)). Hence the fixed primitive contradiction excludes the entire non-\(C(2)\), rank-two forward, visible-cubic cell.

No unrestricted DIRK14 stage bound or native whole-tableau Lean theorem is asserted.

## Replay

The two direct pinned endpoints contain the actual profile/rank dispatch and fixed quartic primitive arithmetic. The new local algebra, true low-model origin induction, and class restoration are mathematical; no duplicate arithmetic script is needed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
