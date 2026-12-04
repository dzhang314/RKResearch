# Nineteen physical sites fail the high-label seed-only midpoints

Let a real strictly explicit original width-26 tableau satisfy ordinary rooted order sixteen, with \(f_8=10\), zero first reverse seed and \(\dim L_6=6\). Suppose the original quadratic seed \(\mathbf d\) has at least fifteen numerical labels and \(P=E_8^\perp\) is entirely seed-supported. Then at most eighteen physical coordinates have \(d_i\ne0\).

This strengthens the preceding high-label physical cap. The proof does not assume separate signed numerical pools. Its only finite calculation is the attached exact rational interval verification of 784 signed primitive integrals on the fixed nine-point Lobatto grid.

Use the [rank-six bounds](../erk16-width26-f8-ten-zero-first-rank-six-clean/README.md): the actual literal terminal is live at \(c_t=1,d_t=0\), its axis is outside \(E_7\), and \(P=D_6+\mathbb R\mathbf h_*\), where \(D_j=\mathbf d\mathbb R[X]_{\le j-1}(\mathbf c)\), \(\mathbf c=A\mathbf1\), and \(C=\operatorname{diag}(\mathbf c)\). The true signed \(\mathbf d\) moments through degree thirteen and the extra-row scalar moments through degree eight are paid. Let \(k=26-m=z+h\) be the offseed count split into \(z\) individually silent and \(h\) individually live sites; \(h\ge1\).

## 1. The endpoint-weighted Gram count

The actual \(F_5\) seed trace lies in the degree-at-most-five uniform trace plus one extra line, by \(\mathbf d\odot F_5\subset P\). Let \(\mathcal Q\) be its intersection with the uniform polynomial space and \(q=\dim\mathcal Q\). The trace has rank at most \(q+1\). All \(F_7\) vectors vanish at individually live offseed coordinates: \(\mathbf b\odot F_7\subset P\) by \(1+7+8=16\), and \(P\) is seed-supported.

Every \(U\in\mathcal U=\mathcal Q+X\mathcal Q+X^2\mathcal Q\) is the actual seed trace of an \(F_7\) vector, taking the two true marks of the realizing \(F_5\) traces. Its ordinary weighted seed fit has the form \(b_i U(c_i)=d_i P_U(c_i)+\alpha_U(h_*)_i\), with \(\deg P_U\le5\). Thus true ordinary scalar quadrature gives
\[
        \int_0^1 (1-X)U(X)^2\,dX
                        =\sum_{i\ {\rm offseed}} b_i(1-c_i)U(c_i)^2 .
\]
The omitted signed moments have degrees at most \(5+1+7=13\) for \(\mathbf d\) and \(1+7=8\) for \(\mathbf h_*\); the ordinary degree is at most fifteen. The integral is positive definite. Evaluation at the positive pooled offseed coefficients \(b_i(1-c_i)\) is injective, and there are at most \(h-1\) such distinct clocks because the true terminal is at \(1\). If \(q>0\), the two polynomial marks increase rank at least twice, so \(q+2\le h-1\) and \(f_5\le z+q+1\le k-2\).

We also have \(f_6+f_7\le k+9\). Indeed the terminal-zero part of \(E_7^\perp\), restricted to seed and divided by \(d_i\), contains the seven uniform degree-six directions from \(D_7\) and the true \(F_6\) trace by \(3+6+7=16\). Its containing rank is at most \(17-f_7\) by the paid live endpoint and graded separation. On the intersection of the actual trace with the uniform degree-six space, testing the scalar polynomial \(((1-X)Q)^2\) gives injectivity at positive pooled offseed weights other than clock \(1\). The omitted \(\mathbf d\) and \(\mathbf h_*\) terms have degrees at most thirteen and eight, respectively, by the same ordinary fit. Thus this uniform polynomial part has rank at most \(h-1\), and the nonuniform quotient at most \(10-f_7\). Adding the offseed kernel, at most \(z\), proves the sum bound. In particular \(k\le7\) forces \(f_6\le7\) (otherwise \(f_7\ge9\)), and \(f_7\le9\) follows from strict pure growth.

## 2. Empty uniform trace and the sixth/seventh-grade ranks

Assume \(k\le7\) and \(q=0\). The full \(F_5\) seed trace has rank zero or one. If it is zero or supported on one numerical clock, the whole \(F_5\) is carried by an actual invariant space of rank at most \(z+1\le7\): use the silent offseed axes other than the origin, and the local seed trace if nonzero. That local trace kills the ordinary block weight, since the original \(F_5\) column has zero ordinary weight and all other coordinates were silent. Such a carrier of rank at most seven is impossible with \(f_6\le7,f_7\le9,f_8=10\), by the [rank-seven carrier argument](../erk16-width26-f8-ten-zero-first-rank-six-nine-offseed-closure/README.md#3-the-rank-eight-carrier-is-incompatible-with-these-pure-ranks): an invariant \(F_5\) gains three; otherwise its first marked span has rank at least six and cannot be invariant at rank six by the \(f_6+1\) target cap; a rank-seven carrier then fills in \(F_7\) or earlier and gains too much. All these actual input spaces kill ordinary mass blockwise.

If the trace line has at least two numerical clock components, \(F_4\) is seed-zero, because the actual \(C\)-mark of any nonzero \(F_4\) trace would give a second independent trace in \(F_5\). Write \(K\) for the seed-zero kernel of \(F_5\); it is carried on silent offseed axes. If \(f_5=6\), \(\dim K=5\). An invariant \(K\subset F_5\) gives \(f_6\ge8\); otherwise \(K+C K\) gives at least six seed-zero dimensions in \(F_6\), and the two independent seed traces of \(\mathbf w,C\mathbf w\) from a realizing \(F_5\) vector give two more. Thus \(f_5=5,\dim K=4\), and \(F_4=K\) by its paid rank. If invariant it gives \(f_5\ge6\) by the degree-three outgoing gain two; otherwise its first clock mark has rank at least five while still seed-zero in \(F_5\). Both contradict the actual rank of \(K\). This excludes \(q=0\) for every \(k\le7\).

Therefore \(q>0\) and the first section forces \(k=7\), \(f_5=5\), \(q=h-3\), \(z=4-q\). Each inequality is equality: the silent offseed axes are all in \(F_5\), and \(\mathcal U\) has dimension \(q+2=h-1\). Both individual polynomial mark increments are one, so
\[
                  \mathcal Q=J\mathbb R[X]_{\le q-1},
                           \qquad \deg J\le6-q
\]
for a monic \(J\). This follows by induction from the codimension-one space of polynomials whose next mark stays in \(\mathcal Q\). Evaluation injectivity of \(\mathcal U\) on the \(h-1\) positive pooled offseed clocks of the endpoint test forces every offseed live site other than the terminal to have a distinct clock, none at \(1\), and all to survive that test. Thus the actual live offseed clocks have a monic hull \(H\) of degree \(h=q+3\) including \(1\).

## 3. The seed-only extra is polynomial, localized, or divided

We first rule out \(\dim(P+C P)=9\). The boundary \(E_8+C E_8\) would then gain two by duality, so \(\dim E_9=21\) exactly, using the upper cap of the true rank-five \(L_5\). There are no full-space plateaus between \(E_9\) and \(E_{14}\): if \(E_i=E_{i+1}\) for \(i\le13\), its annihilator is invariant under both \(C,N=A^\mathsf T\), contains the actual quadratic seed, and the [causal invariant-seed lemma](../../lean/RKCert/ReviewedNative/CausalStage.lean) puts \(Y\mathbf b\), \(Y=I-C\), in it, contradicting \(\sum y_i b_i=1/2\). The five strict steps from rank twenty-one must all be one. Thus \(E_9^\perp=L_5=D_5\) and \(E_{11}^\perp=L_3=D_3\).

Consequently all \(F_4\) seed traces are uniform of degree at most four, since \(\mathbf d\odot F_4\subset D_5\), and their ordinary weighted fits belong to \(D_3\) by \(1+4+11=16\). If \(q_4\) is the rank of that \(F_4\) seed trace, any polynomial in its first three marked spans has degree at most seven and an ordinary seed fit in degree at most five by marking the degree-two fit. The same \((1-X)\)-Gram proof injects this marked space into at most \(h-1\) evaluations. If \(q_4>0\), three true polynomial increases give \(q_4+3\le h-1\), and \(f_4\le z+q_4\le k-4=3\). If \(q_4=0\), \(f_4\le z=4-q\le3\). Both contradict the paid \(f_4\ge4\). Thus \(\dim(P+C P)\le8\).

Since \(D_7\subset P+C P\), either \(P=D_7\) (polynomial case) or \(\mathbf h_*\notin D_7\) and there is an actual real \(\xi\) with \((C-\xi I)\mathbf h_*=\mathbf d B(\mathbf c)\) for a polynomial \(B\) of degree at most six. If \(\xi\) is a seed clock, evaluation there gives \(B(\xi)=0\). Subtracting \(\mathbf d\,B(X)/(X-\xi)\) from \(\mathbf h_*\) leaves a nonzero row supported at that seed clock, with zero total sum and thus all scalar moments zero (localized case). If \(\xi\) is not a seed clock, then \(B(\xi)\ne0\) or \(\mathbf h_*\in D_6\). Taking the actual seed-supported row \(\mathbf g=\mathbf d/(\mathbf c-\xi)\) coordinatewise on seed, polynomial division gives \(P=\mathbf g\mathbb R[X]_{\le6}(\mathbf c)\) and \(\mathbf d=(C-\xi I)\mathbf g\) (divided case).

In the polynomial case the \(\mathbf d\) scalar moment through degree fourteen is paid by pairing the top \(D_7\) row against the scalar eighth power in \(E_8\). In the divided case the \(\mathbf g\) moments through degree fourteen follow from the zero total of \(\mathbf g\in P\), the relation \(\mathbf d=(C-\xi I)\mathbf g\), and the \(\mathbf d\) moments through thirteen. In either case the ordinary weighted fit of a \(J\)-realizing \(F_5\) column has the form \(\mathbf d P_0\) or \(\mathbf g P_0\) on seed, with \(\deg P_0\le5-q\): the actual selected traces \(JX^j\) for \(j\le q-1\) belong to \(F_5\); take the top two true marks of the \(j=q-1\) realization to get \(j=q,q+1\) in \(F_7\). Their ordinary fit polynomials are \(X^j P_0\), all of degree at most six, by comparison on \(n\ge15\) actual labels.

In the localized case the fit is \(\mathbf d P_0+\beta_0\mathbf h_{\rm loc}\), where the extra is supported only at clock \(\xi\), with zero total. Its coefficient under every actual mark is multiplied by \(\xi\), because \(\mathbf h_{\rm loc}\notin D_7\) and \(C\mathbf h_{\rm loc}=\xi\mathbf h_{\rm loc}\). Comparing the same true marked trace fits now gives \(\deg P_0\le4-q\), since the degree cap is five for the ordinary \(D_6\) components. The localized extra contributes zero to any scalar polynomial moment.

## 4. The paid Lobatto grid and a finite contradiction

The literal origin cannot be silent offseed because all silent axes are in the already attained pure seed kernel. If it is onseed then \(J(0)=0\) by the actual anchor, and otherwise it is live offseed and \(H(0)=0\). In both cases \(JH\) contains the endpoint factors \(X(X-1)\). For every polynomial \(R\) of degree at most six, scalar quadrature gives
\[
                                 \int_0^1 J(X)H(X)R(X)\,dX=0 .
\]
All offseed contributions vanish by \(H\). The seed contributions are the signed \(\mathbf d\) or \(\mathbf g\) moments of \(P_0 H R\) (degree at most fourteen in the first two cases allowed above, and at most thirteen in the localized case); the localized extra contributes zero. The ordinary degree is at most \((6-q)+(q+3)+6=15\). These are actual paid identities, not an assumption about the stage signs.

It follows that \(JH/[X(X-1)]\) is the unique monic degree-seven polynomial orthogonal to degrees through six for the positive weight \(X(1-X)\). Its degree is at most seven, and if strictly smaller, testing it against itself is a contradiction. Its roots are all simple and internal by the sign-changing-root argument. Thus \(JH\) is exactly the nine-point Lobatto hull. In the coordinate \(u=2X-1\) its seven internal roots are \(0\) and the six roots of
\[
                    715u^6-1001u^4+385u^2-35=0 .
\]
One direct identification uses the derivative of the degree-eight Legendre polynomial: integration by parts gives its orthogonality for \(1-u^2\), and its explicit polynomial gives the displayed factors. The degree of \(J\) is exactly \(6-q\), hence one of \(2,3,4,5\).

Let \(a\) be the first **positive** numerical clock among the actual live offseed rows in their physical order. It is a proper internal Lobatto node: \(h=q+3\ge4\) and only \(0\) and the last physical terminal \(1\) are not proper nodes. The polynomial \(Q=XJ\) has degree at most six and is an actual uniform seed trace of an \(F_6\) vector, by marking a realizing \(F_5\) column for \(J\). All silent offseed axes are in \(F_5\), so their \(A\)-images vanish at live offseed rows (they are in \(F_6\)). The \(A\)-advance of a realizing \(F_6\) vector for \(Q\) vanishes there too (it is in \(F_7\)). Subtracting silent offseed contributions shows the seed contribution of this \(Q\) into row \(a\) is zero. All earlier live offseed inputs have clock zero if present, where \(Q\) is zero. Hence the full actual row value of \(A Q(\mathbf c)\) at \(a\) is zero. Its degree-six primitive discrepancy belongs to \(F_7\), so the paid forward primitive requires
\[
                                  \int_0^a XJ(X)\,dX=0 .
\]

The attached exact verifier checks every degree-\(2,3,4,5\) subset of the Lobatto hull not containing \(1\) as possible \(J\), and every proper internal \(a\) not in that subset. The respective case counts are \(147,245,245,147\); none of the integrals is zero. Its outward dyadic bounds start from three disjoint exact rational sign-change brackets for the positive sextic roots. This contradiction excludes \(k=7\), and Sections 1 and 2 already exclude \(k<7\). Therefore \(m\le18\).

Only the high-label seed-supported rank-six chart is claimed here. The arithmetic replay is exact, not a standalone Lean theorem.
