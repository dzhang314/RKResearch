# At most nineteen physical quadratic seed sites in the diffuse seed-only rank-six chart

Consider an original real strictly explicit width-26 tableau of ordinary rooted order sixteen with \(f_8=10\), zero first reverse seed, and original monomial reverse rank \(\dim L_6=6\). Use rooted grade size minus one and the actual full/pure spaces \(E_j,F_j\). Let \(n,m\) be the numerical and physical support counts of the original quadratic seed \(\mathbf d\). Suppose \(n\ge15\) and the original \(P=E_8^\perp\) is supported entirely on the actual nonzero \(\mathbf d\) sites. Then \(m\le19\), independently of the signed numerical pools.

The [rank-six calculation](../erk16-width26-f8-ten-zero-first-rank-six-clean/README.md) gives a live actual terminal \(c_t=1,d_t=0\), with its axis outside \(E_7\); and \(P=D_6+\mathbb R\mathbf h\), where \(D_j=\mathbf d\mathbb R[X]_{\le j-1}(\mathbf c)\) and \(C=\operatorname{diag}(\mathbf c)\). The genuine scalar moments of \(\mathbf d\) vanish through degree thirteen, and those of \(\mathbf h\) through degree eight. Let \(k=26-m=z+h\), with \(z,h\) the actual individually silent and living offseed counts. In particular \(h\ge1\).

## 1. The two original Gram bounds

Every true \(\mathbf b\odot F_7\) row is in \(P\), so all \(F_7\) vectors vanish at individually live offseed sites. The actual \(F_5\) seed trace comes from \(\mathbf d\odot F_5\subset P\) by division at each actual nonzero \(d_i\). It therefore lies in the degree-at-most-five uniform trace plus one extra line. Let \(\mathcal Q\) be its intersection with the degree-at-most-five uniform polynomial space, and \(q=\dim\mathcal Q\). The full actual seed trace rank is at most \(q+1\).

Every member \(U\in\mathcal Q+X\mathcal Q+X^2\mathcal Q\) is the seed trace of a true grade-at-most-seven column and is a polynomial of degree at most seven. The ordinary fit of any realizing column gives \(b_i U(c_i)=d_i P_U(c_i)+\beta_U h_i\) on seed, with \(\deg P_U\le5\). Thus the true scalar quadrature for \(U^2\) gives
\[
                              \int_0^1 U^2
                                  =\sum_{i\ {\rm offseed}} b_i U(c_i)^2 .
\]
The signed \(\mathbf d\)-term has degree at most twelve; the signed \(\mathbf h\)-term vanishes by its scalar moments because \(\mathbf h\) is seed-supported. Evaluation at the positive ordinary pooled offseed clocks is injective. If \(q>0\), the marked space has dimension at least \(q+2\) by the increase of maximum polynomial degree at each mark, hence \(q+2\le h\). Then \(f_5\le z+q+1\le k-1\).

Next restrict the terminal-zero part of \(E_7^\perp\) to seed and divide each coordinate by \(d_i\). Its dimension is at most \(17-f_7\) by graded separation and the paid terminal endpoint. It contains the seven-dimensional uniform degree-six trace from \(D_7\), and the genuine \(F_6\) seed trace by \(3+6+7=16\) and vanishing at \(t\). In the intersection of the actual \(F_6\) trace with that uniform polynomial space, apply the preceding Gram identity instead to \(((1-X)Q)^2\). The degree of the omitted signed \(\mathbf d\)-term is at most \(5+6+2=13\), and that of the \(\mathbf h\)-term at most \(6+2=8\). Hence evaluation is injective at the positive pooled offseed clocks other than the terminal clock \(1\), of which there are at most \(h-1\). The remaining nonuniform quotient has rank at most \((17-f_7)-7\). Adding the offseed kernel bound \(z\) gives
\[
                                  f_6+f_7\le k+9 .                \tag{1}
\]

## 2. The empty uniform fit at six or fewer offseed sites

Assume \(k\le6\) and \(q=0\). The \(F_5\) seed trace has rank at most one. If it vanishes, \(F_5\) is carried by silent offseed axes, of rank at most \(k-1\le5\), hence fills this invariant rank-five space or has insufficient rank. Invariance forces \(f_6\ge8,f_7\ge9\) by true outgoing gain three, contradicting (1).

If the trace is a line, let \(\mathbf w\) be a realizing vector and consider the physical support of its seed trace. If it lies on a single numerical fibre, there is a clock-invariant carrier of rank at most \(z+1\le k\le6\) containing \(F_5\): the silent offseed axes other than the anchor and that one local seed trace. The latter has ordinary weighted sum zero on its own block by the true \(F_5\) moment and because every other entry is silent, and is anchored if it contains the origin. The invariant carrier kills the ordinary weight separately on every block. If \(F_5\) were invariant, again \(f_6\ge8\) violates (1). Otherwise \(f_5=5\) and its first true clock mark fills the rank-six carrier \(G\subseteq F_6\). Its outgoing gain into \(F_7\) gives \(f_7\ge9\), so \(f_6\le6\) by (1). The genuine target \(G+AG+\delta_{\le5}\) has rank at most \(f_6+1\le7\) since \(AF_5\) and the degree-five discrepancies are in \(F_6\), contrary to gain three into a rank-six space.

If the actual trace line has at least two numerical components, \(F_4\) must have zero seed trace: otherwise the true \(C\)-mark of a realizing \(F_4\) vector into \(F_5\) would produce a second independent seed trace. Hence \(F_4\) lies in the silent offseed axis room and \(4\le z\le5\). If \(z=4\), \(F_4\) fills its rank-four invariant room and outgoing gain two with the true \(\delta_{\le3}\) gives \(f_5\ge6\), whereas \(f_5\le z+1=5\). If \(z=5\) and \(f_5=6\), the silent axis room is entirely in \(F_5\) and its outgoing gain three gives \(f_6\ge8\), again contradicting (1). Thus \(f_5=5\), its silent kernel is rank four, and equals \(F_4\). Invariance of \(F_4\) would give \(f_5\ge6\); noninvariance makes its first actual clock mark fill the five silent axes in \(F_5\), contradicting the nonzero seed trace. This covers all empty uniform-fit cases. Each invariant input used here kills the ordinary weight separately on every clock block, earning the failed nonzero blocks from the actual order-sixteen scalar quadrature.

## 3. Exact six-site saturation of the nonempty uniform fit

Suppose \(q>0,k\le6\). The first section forces equality in
\[
             5\le f_5\le z+q+1 \le z+h-2+1=k-1\le5 .
\]
Hence \(k=6,f_5=5\), \(q=h-2\), \(z=4-q\), and the seed kernel uses all \(z\) silent offseed axes. The actual seed trace has rank \(q+1\), with one direction outside the degree-five uniform space. Both polynomial mark increments are exactly one, so \(\mathcal Q=J\mathbb R[X]_{\le q-1}\), with \(J\) monic of degree at most \(6-q\), and its double mark space is \(J\mathbb R[X]_{\le q+1}\). The elementary cyclic proof comes by induction on dimension, using the subspace of polynomials whose next mark stays in \(\mathcal Q\), of codimension one.

The positive Gram identity here saturates injectivity on the actual \(h=q+2\) offseed live clocks: all are distinct and have positive ordinary weights. It gives, by polarization, quadrature for weight \(J^2\) through degree \(2q+2\). Their monic hull \(H\) has root \(1\) at the literal terminal, and \(H/(X-1)\) is orthogonal to degree at most \(q\) for weight \((1-X)J^2\), by the true quadrature. Its \(q+1\) roots are therefore all strictly inside \((0,1)\), by the usual sign-changing root product proof of orthogonality. The literal origin cannot be live offseed, and cannot be silent offseed either because the entire silent-axis kernel has been attained. Thus it is onseed and \(J(0)=0\).

Put \(S=JH/[X(X-1)]\), nonzero of degree at most six. As before \(\int_0^1 JHS=\int_0^1 X(X-1)S^2<0\). We consider the actual ordinary fits of the realizing traces \(J X^j\): for \(0\le j\le q-1\) take actual \(F_5\) columns; take the next two as the actual one- and two-clock advances of a top realizing column. They all have ordinary weighted rows in \(P\).

* If \(\mathbf h\in D_7\), then \(P=D_7\). All these ordinary fits are uniform of degree at most six, and on the seed the profile for \(JX^j\) is \(X^j\) times the profile \(P_0\) for \(J\), by evaluation on \(n\ge15\) distinct clocks. At \(j=q+1\) this gives \(\deg P_0\le5-q\). The seed quadrature of \(JHS\) is the signed \(D_6\) moment of \(P_0HS\), paid because the degree is at most thirteen. The offseed quadrature is zero by \(H\), contradiction.
* Suppose \(\mathbf h\notin D_7\). If there is no \(\mathbf h\)-coefficient on any of the uniform \(F_5\) ordinary fits, the pure fits lie in \(D_6\) and one ordinary marked fit remains there because \(P\cap D_7=D_6\); the second mark does as well. The same bound for \(P_0HS\) and the same contradiction follow.

Thus in the remaining case some uniform \(F_5\) ordinary fit sees \(\mathbf h\). Take its true first clock mark into \(F_6\) and compare the two ordinary fits in \(P\). Eliminating the \(D_6\) components gives, for one real \(\xi\),
\[
                           (C-\xi I)\mathbf h
                                          =\mathbf d B(\mathbf c),
                                        \qquad \deg B\le6 .
\]
For any actual ordinary fit in \(P\) whose true mark is also in \(P\), the coefficient of \(\mathbf h\) must be multiplied by \(\xi\), since \(P\cap D_7=D_6\). On uniform seed traces the ordinary-fit coefficient is determined by their seed values, since the whole \(P\) is seed-supported and \(\mathbf h\notin D_6\). It follows stepwise on the selected actual realizations of \(J X^j\) that \(\beta_j=\beta_0\xi^j\); moreover \(\beta_0\ne0\), by uniform visibility.

If \(\xi\) is an actual seed clock, the physical nonzero \(d_i\) there forces \(B(\xi)=0\). If \(B(\xi)=0\) and \(\xi\) is not a seed clock, the relation would give \(\mathbf h\in D_6\) by dividing the polynomial \(B\) by \(X-\xi\), impossible. So in the \(B(\xi)=0\) case subtract that degree-at-most-five quotient times \(\mathbf d\) from \(\mathbf h\): the remaining \(\mathbf h\) is supported only at true clock \(\xi\) and has total sum zero. It is still not in \(D_7\). Its ordinary fit contributions cancel against every scalar polynomial, and the \(D_6\) components of the fits for \(J X^j\) obey \(P_j=X^j P_0\) by the same true clock-mark comparison. The previous \(JHS\) contradiction applies.

It remains that \(\xi\) is outside the set of actual seed labels and \(B(\xi)\ne0\). Write \(P_j\) for the degree-at-most-five ordinary fit polynomial accompanying \(\beta_j\) for \(JX^j\). As an actual seed identity,
\[
             X^j R=(X-\xi)P_j+\beta_0\xi^j B,
                           \qquad R=(X-\xi)P_0+\beta_0 B .
\]
This holds as a polynomial equality by comparison on all \(n\ge15\) labels (degrees at most thirteen). At \(j=q+1\) it gives \(\deg R\le5-q\). If \(\deg J\le5-q\), then \(\deg S\le5\), and the scalar quadrature of \(J H (X-\xi)^2 S\) is zero: the seed term is the degree-at-most-thirteen \(\mathbf d\)-moment of \(R H(X-\xi)S\), and offseed terms vanish by \(H\). Its scalar degree is at most fourteen, whereas the integral is strictly negative, using the square multiplied by \(X(X-1)\). Thus \(\deg J=6-q\).

Now the actual \(F_4\) kernel of the extra coefficient in its \(\mathbf d\)-weighted fit has uniform seed trace of degree at most four. Indeed its true \(C\)-mark into \(F_5\) still has a fit in \(P\); a mark of the \(D_6\) seed fit is in \(D_7\), and \(P\cap D_7=D_6\). These uniform \(F_4\) traces belong to the degree-at-most-four part of \(\mathcal Q=J\mathbb R[X]_{\le q-1}\), of rank at most \(q-1\) since \(\deg J=6-q\). Together with the at most \(z=4-q\) silent offseed kernel this part has rank at most three. The actual \(f_4\ge4\) therefore supplies a true \(w\in F_4\) with nonzero extra coefficient \(\gamma\) in its \(\mathbf d\)-weighted fit, say \(\mathbf d\odot w=\mathbf d Q_w(\mathbf c)+\gamma\mathbf h\).

The true \((C-\xi I)w\in F_5\) has uniform seed trace
\[
                             (X-\xi)Q_w(X)+\gamma B(X).
\]
Its quadratic-weighted row lies in \(P\cap D_7=D_6\), so this is a degree-at-most-five trace and belongs to \(\mathcal Q\), say \(Jp\). Evaluating at \(\xi\) gives \(J(\xi)p(\xi)=\gamma B(\xi)\ne0\). But its ordinary weighted row lies in \(P\cap D_7=D_6\) also: apply \(C-\xi I\) to the true ordinary weighted \(F_4\) fit in \(P\), and use \((C-\xi I)P\subseteq D_7\). Yet the ordinary extra coefficient of a uniform trace \(Jp\) is \(\beta_0p(\xi)\ne0\), by the established marked coefficients. This is the final contradiction.

Thus \(k\ge7\), or \(m\le19\), in the actual seed-supported high-label rank-six chart. This is not an exclusion of nineteen sites or a new unconditional stage bound.
