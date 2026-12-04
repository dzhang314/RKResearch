# A grade-eight rank obstruction excludes the complete normalized \(z=3\) fibre

**Theorem.** A real nineteen-stage, order-twelve ERK tableau in the late-surplus full-spread one-adjoint-escape chart with head lengths \((2,3)\) cannot satisfy \(c_6=3c_3\). This rules out every real embedding of the surviving degree-fifty inlet field, both possible orders at stages 11 and 12, and all possible coefficients in the remaining rows. It does not rule out other values of \(c_6/c_3\) or change the unrestricted \(19\)–\(20\) interval.

The contradiction uses a rank bound on **original rooted-tree discrepancies**, not a numerical search for a tableau. The chart requires its pure space through grade eight to have dimension twelve. We first exhibit eleven independent restricted to the first twelve stages. We then construct three more columns, zero on those stages, whose evaluations at physical 13 and 14 have rank two. The two new clocks need never be computed or reduced modulo a prime.

## 1. Recover the inlet field without specializing any free coefficient

Use grade \(=\) tree order minus one. Normalize \(\widehat A=A/t,\ X_i=c_i/t\) with \(t=c_3\ne0\), and write \(z=X_6,\ r=X_8,\ x=X_{10}\). The [formal-root component is impossible](../erk12-late-surplus-two-three-formal-root-exclusion/README.md); hence the [actual inlet polynomials](../erk12-late-surplus-two-three-finite-inlet/README.md) satisfy
\[
 M_{135}(z,r)=f_r(z,r,t)=R_3(z,r,t)=A_2(z,r,x)=Z_q(z,r,t,x)=0.
\]
At \(z=3\) the first polynomial factors over \(\mathbb Q\), up to nonzero scalar, as \((r-4)^{35}H_{50}(r)\), with \(H_{50}\) irreducible of degree fifty. At \(r=4\) the actual regularity guard \(D(r)\ne0\) fails: \(D(Y)=-Y/2+(6+r)/5\) at \(z=3\), so \(D(4)=0\) when \(r=4\). Thus let \(K=\mathbb Q[r]/H_{50}\). Choose the simple root \(r=445\bmod 997\). It defines a place of this *whole* number field: every possible real \(r\) defines an isomorphic abstract copy fixing \(\mathbb Q\), and the claimed nonzero quantities below are algebraic in that copy.

At this place \(f_r,R_3\) retain degrees \(5,10\) in \(t\) and have linear gcd with root 103. With this \(t\) the pair \(A_2,Z_q\) in \(x\) retains degrees \(2,3\) and has linear gcd with root 285. To justify reconstruction at each step: the unit leading coefficient makes every common root integral at any extending place, and the degree of the characteristic-zero gcd cannot exceed that of the reduced pair with these preserved degrees. An actual common root therefore belongs to the ground field and has the stated residue. No full matrix is assumed algebraic.

Write \(F(Y)=YD_5(Y)\), \(D_5=132Y^5-330Y^4+300Y^3-120Y^2+20Y-1\). The actual normalized clean marker is
\[
 W=W_n/W_d,\qquad W_n(X)=-2X D_5(tX),\qquad
 W_d(X)=3\left[D_5(2t)+(X-2)
                  \frac{8D_5(zt)/(z^2P)-D_5(2t)}{z-2}\right],
 \quad P=3z^2-15z+20 .
\]
Its slope is nonzero and its root \(e=679\bmod997\) satisfies \(F(te)\ne0\). Thus the physical grid is coprime; in particular \(W_d\) cannot vanish at *any* actual clean. The two [scalar fits are regular](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md). The checker reconstructs their quantities from the original formulas and checks all further divisions, including \(M_r,M_x,E(x),D(r),D(x)\), where \(E(X)=X(X-1)(X-2)(X-z)(X-r)\).

The [physical clock census](../erk12-late-surplus-two-three-rigid-final-seven/README.md) now gives seven distinct clean clocks in the first twelve: \(0,2,z,r,x,y,k\), in normalized units, with \(y=X_{11},\ k=X_{12}\). The nonzero reverse scores off the double at physical 13 and 14 are supported on clean stages, by the [actual two-layer backward comparison](../erk12-late-surplus-two-layer-u-first-complete/README.md). They are at two distinct new clean clocks, not among those seven, and \(A_{14,13}=0\). These are the only higher-row facts about coefficients we use.

For clarity, \(y,k\) are not assumed to range over all roots of an arbitrarily selected projection. The [physical grade-five charge](../erk12-late-surplus-two-three-finite-eleventh/README.md) is zero through 10. Its clean advance at 11 gives the quadratic \(\Upsilon\) after division by \(X(X-2)(X-z)(X-r)(X-x)\). At this place its two roots are simple, \(281,918\); the corresponding numerators of the *charge itself* are \(506,118\). On the original first four nonzero cleans and either subsequent clean the determinant of \(W,XW,X^2W,(JF)(tX),G_0\) is respectively \(406,898\) and is nonzero. Here \(J\) denotes primitive from zero and \(G_0\) is the normalized advance of the actual fourth dirty \(v\)-block, as in the [four-probe computation](../erk12-late-surplus-two-three-four-probe-determinant/README.md). Together with the five dirty directions these detect the entire dimension-ten space \(F_7\) through 11. The commutator \(\widehat A^2g_f+\widehat A(Xg_f)-X(\widehat A g_f)\) is pure of grade seven and zero through 11, so vanishes globally. Its entry at 12 is \((y-k)\widehat A_{12,11}(g_f)_{11}\). The two clocks differ and the charge is nonzero, hence \(A_{12,11}=0\). Thus the advance vanishes at 12 also and \(k\) is the other root of the *same* quadratic. Both actual roots are integral with these distinct reductions (all its degree-two coefficients are integral and the leader is a unit). The checker treats both orderings in the resulting extension of \(K\).

## 2. Determine the original first twelve rows by true stage weights

We may fix \(X_2=-1\) for this rank computation. On the leading fourteen rows the quadratic discrepancy \(d=\widehat A X-X^{\odot2}/2\) is supported at physical 2 alone. Conjugate this **truncated** strictly lower-triangular matrix by the second-stage shear of the [finite-clock normal form](../erk12-late-surplus-two-three-finite-clock-normal-form/README.md), replacing \(X_2\) by \(-1\). Its product correction is a multiple of the pure grade-two coordinate \(\mathbf e_2\), so both the forward and inverse shears identify the filtered tree-pair spaces with unchanged scalar models. This prefix claim needs no ordinary output row and no assumption about any copy *after* physical 14. Hence the normalized prefix still has the [original upper bound \(\dim F_8=12\)](../erk12-nineteen-late-surplus-three-adjoint-forced-seventh/README.md) on its pure rank. Rescaling \(A\) by \(t\) simply rescales each homogeneous grade.

The following are all measured inputs, not free coordinates introduced by a parametrization. Normalize the cubic direction \(V=\widehat A d/v_3\) to \(V_3=1\), so \(v_3=-X_2/4=1/4\). It is zero at the clean stages and its values at physical \(3,4,6,8\) are \(1,-4,z^2(2-z),V_r\), with \(V_r\) from the regular fit. Stage 2 also has \(V_2=0\). Take \(W=\widehat A(X\odot V)\). This differs from the [original grade-five head](../erk12-nineteen-full-spread-r2-lower-core/README.md) \(\widehat A((X-1)\odot V)\) by \(\widehat A V=(1-X)\odot V\); its clean values are therefore exactly \(W_n/W_d\) in the inherited normalization, including \(W(2)=-4/3\). The shear does not change normalized \(V\) or the clean values of \(W\): \(V_1=V_2=0\), and rescaling \(d\) and its nonzero first advance by the same factor cancels. The distinguished \(r\)-block indicator is pure through grade six by cubic interpolation on the four \(V\)-clocks. Its normalized advance \(G\) is just column 8 of \(\widehat A\) on the first fourteen stages, because there is **only one dirty representative of this status in the prefix**. On the clean probes \(G\) differs from \(G_0\) above at most by its fixed nonzero carrier scale.

For grade \(m\le6\) the actual pure directions are as follows, with older ones retained:
\[
 \begin{array}{c|ccccc}
 m&2&3&4&5&6\\\hline
 \text{new directions}&d&V&XV&X^2V,\ W&X^3V,\ XW .
 \end{array}
\]
Here \(Xv\) multiplies componentwise. At grade seven append \(X^2W,(JF)(tX),G\) by the full rank just established. The primitive \((JF)(c)\) is pure since the [actual terminal marker](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md) has scalar model \(F\) and zero numerical advance; the shear changes its polynomial evaluation at most by a multiple of \(\mathbf e_2\). Write \(F_m\) for the restricted pure span in this paragraph, not for a space of arbitrary polynomial functions of \(X\).

Here is the rank calculation, given as a short reproducible algorithm instead of a list of large algebraic tableau coefficients. For every rooted tree \(u\), let \((\Phi_u,\mu_u)\) be its numerical Butcher weight vector and scalar polynomial in normalized units, starting with \((\mathbf1,1)\), extending by \((\widehat A,J)\), and taking rooted sums by multiplication. Then \(\widehat A\Phi_u-(J\mu_u)(X)\) belongs to \(F_m\) for \(m=|u|\). The checker constructs \(\Phi_u\) on already recovered physical rows directly by rooted recursion. When the earlier rows give full column rank on the displayed \(F_m\)-basis, fit the unique coefficients of this discrepancy there and impose the same equality on the next row. If the rank is short, **skip the equation** rather than infer any characteristic-zero relation from a modular kernel. At a new dirty row an unknown \(W_i\) is the genuine linear expression \(\widehat A_{i,\cdot}(X\odot V)\). Add the defining identities \(\widehat A\mathbf1=X,\ \widehat A X=X^2/2+d,\ \widehat A d=v_3V\), all known clean \(W_i\), and the literal zero \(A_{12,11}\). Grades through six suffice here. Sequentially the coefficient ranks at physical \(i=2,\ldots,12\) are \(i-1\); all pivots used are units at the chosen place. Thus the normalized earlier rows are uniquely reconstructed over the algebraic inlet, integral at this place, in either order of \(y,k\). This induction is what permits their reduction. We do not reduce arbitrary real parameters.

## 3. Exhibit the two additional pure directions

First find the physical rank of the following eleven vectors on stages 1–12: the ten columns through grade seven and \(X^3W\) in grade eight. It is eleven in both orders. Their first entry is always zero, so they span every restricted vector whose first entry is zero on those twelve.

Both new clean stages have donors only among the first twelve because \(A_{14,13}=0\). Their rows, at a proposed clock \(X\), satisfy the same grade-\(\le7\) unary equations calibrated on those twelve stages. At a clean stage all five dirty directions vanish, \(W=W_n/W_d\), \(JF\) is its known degree-seven polynomial, and \(G\) is the eighth donor coefficient. Move that term to the coefficient matrix and clear \(W_d\) from the right sides. The resulting system has a constant donor matrix and polynomial right sides of degree at most eight. The checker selects twelve original equations with unit determinant at the good place. Thus they give a unique candidate row \(a(X)=n(X)/W_d(X)\), where each entry of \(n\) has degree at most eight in characteristic zero. It is not asserted that this row satisfies all other equations at every \(X\). It *must* be the actual row at each prospective new clean and at the seven old clean clocks, where the actual earlier rows, padded by zeros, satisfy these same equations. Unit pivots suffice to lift the selected original equation indices, irrespective of any additional equations.

Now form three elementary grade-eight discrepancies:
\[
 X\,\widehat A(X^6)-X^8/7,\qquad
 X\,\widehat A\big(X^3\odot \widehat A X^2\big)-X^8/21,\qquad
 \widehat A X^7-X^8/8 .
\]
Subtract from each its unique linear combination of the eleven displayed columns agreeing on the first twelve stages. After applying the candidate row \(a(X)\) at a new clean, each remainder is a rational function with denominator \(W_d(X)\) and numerator of degree at most nine. Indeed each test uses only one prospective donor row, with at most one clock mark; \(X^3W\) and the other basis columns obey the same bound. Each numerator vanishes at the seven **distinct** old clean clocks. Dividing by
\[
 H_7(X)=X(X-2)(X-z)(X-r)(X-x)(X-y)(X-k)
\]
therefore leaves three polynomials of degree at most two, in characteristic zero, even if some entries of \(n\) have smaller degree. At the same good place their coefficient matrix in ascending powers reduces to
\[
 \begin{pmatrix}644&789&286\\419&497&257\\285&161&541\end{pmatrix},
 \qquad \det\equiv116\pmod{997},
\]
for *both* orders. Since \(H_7\) is monic, the exact polynomial quotients are integral there. The three quadratics thus span all of \(\mathcal P_2\) over the inlet field.

Finally let \(a,b\) be the normalized clocks at 13 and 14. Both \(H_7/W_d\) values are nonzero. Evaluation of \(\mathcal P_2\) at two distinct points has rank two, already on \(1,X\). The three remainder columns vanish through 12 and have rank two on these two physical rows. Together with the previous eleven directions they give rank at least thirteen for actual pure grade eight, contradicting twelve. This last argument is over the actual real field: neither \(a,b\) nor any of the later coefficients needs to be integral, algebraic, or even enumerated.

This is a written characteristic-zero exclusion with an exact arithmetic replay, not a new Lean theorem.
