# In the invisible three-clock chart a large quadratic support must have exactly eleven labels

**Theorem.** Let a real, strictly explicit, 25-stage Runge–Kutta tableau satisfy the ordinary rooted order conditions through sixteen. Use rooted grade equal to size minus one. Assume \(f_8=9\), the first reflected seed is zero, \(\dim L_6=7\), and the actual quadratic reflected seed \(\mathbf d\) has exactly three numerical labels. Put \(\mathbf c=A\mathbf1,\ C=\operatorname{diag}(\mathbf c)\), and \(\mathbf q=2A\mathbf c-\mathbf c^{\odot2}\). Suppose \(\mathbf b\odot\mathbf q\ne0\) and \(\mathbf b\odot F_4=U\), where \(U\) is the span of the three actual signed fibre parts of \(\mathbf d\). If \(\mathbf q\) occupies at least seven different numerical labels, it occupies exactly eleven. In particular twelve and thirteen are impossible. Neither the eleven-label chart nor the three-label chart is excluded by this result.

The [invisible-fourth theorem](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-fourth-ghosts/README.md) gives \(\mathbf b\odot\mathbf q=\gamma\mathbf d\), \(\gamma\ne0\), and \(\mathbf b\odot F_5=\mathbf b\odot F_6=\mathbf b\odot F_7=U\). It also gives \(f_9\le11\) and the paid outgoing Hermite gain \(\lfloor(j+1)/2\rfloor\) from an invariant subspace of \(F_j\) at the grades used below. We use \(F_6=F_5+CF_5,\ F_7=F_6+CF_6\) of ranks six and seven, the rank-three signed space \(U\), and the [physical count](../erk16-width25-eighth-nine-rank-seven-low-seed-physical-count/README.md) of six or seven actual seed sites, all live here. Their ordinary pools vanish, since the true pure \(\mathbf q\) is uniform on each original seed fibre, its weighted row is \(\gamma\mathbf d\), and each signed seed pool vanishes. Also \(L_3=E_{11}^\perp=U+\mathbb R\mathbf h\) and \(L_6=E_8^\perp=U+\mathbf h\,\mathbb R[X]_{\le3}(\mathbf c)\) by the [full trace](../erk16-width25-eighth-nine-three-quadratic-labels-full-trace/README.md).

## 1. The one-dimensional clock advance constrains the quadratic defect

Let \(n\) count distinct numerical clocks of nonzero entries of \(\mathbf q\). Let \(V\) be the largest \(C\)-invariant subspace of \(F_5\), of dimension \(k\le3\) by its paid outgoing gain. The one-drop clock argument gives
\[
                 F_5=V+\mathbf v\,\mathbb R[X]_{\le4-k}(\mathbf c).
 \tag{1}
\]
Indeed the flag of vectors whose first \(a\) marks stay in \(F_5\) drops by one at each step until invariant, as in the [cyclic proof](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md). The next mark \(C^{5-k}\mathbf v\) is outside \(F_5\) by the actual rank-six advance. For \(n\ge7\), \(\mathbf q\notin V\), since an invariant space containing \(\mathbf q\) would contain all its \(n\) independent numerical clock parts. Write its nonzero cyclic part in (1) with degree \(r\). The first three marks of \(\mathbf q\) all belong to \(F_5\) (it starts in \(F_2\)). If \(r+3\ge5-k\), the mark numbered \(5-k-r\) has a nonzero coefficient on \(C^{5-k}\mathbf v\) and cannot belong to \(F_5\). Therefore \(r\le1-k\) and \(k\le1\). When \(k=1\), \(\mathbf q\) is a cyclic generator modulo \(V\); when \(k=0\), \(\mathbf q=M(C)\mathbf v\) for some nonzero affine or constant \(M\).

If \(n=7\) and \(k=1\), the seven-dimensional invariant clock hull of \(\mathbf q\) either contains \(V\), in which case \(F_7=V+\mathbf q\,\mathbb R[X]_{\le5}(\mathbf c)\) is that hull, or is independent of \(V\), in which case \(F_7+CF_7=V+\mathbf q\,\mathbb R[X]_{\le6}(\mathbf c)\) is invariant of dimension eight. The paid gains contradict \(f_8=9\) or \(f_9\le11\), respectively. When \(k=0\), \(\mathbf v\) has either seven or eight numerical support labels, as \(M\) can delete at most one additional clock. Its invariant hull is already \(F_7\) in the first case or \(F_7+CF_7\) in the second, giving the same contradictions.

If \(8\le n\le10\), the identities \(\mathbf h^{\mathsf T} C^m\mathbf q=0\) for \(m=0,\ldots,9\) follow from \(C^m\mathbf q\in E_{11}\). Interpolation shows that each individual actual clock part of \(\mathbf q\) is killed by \(\mathbf h\), and hence by every mark of \(\mathbf h\). It is also killed by \(U\), by the actual seed uniformity and the zero signed seed pools. Thus every such part belongs to \(E_8\). Its scalar model vanishes: it is zero at the literal origin and its ordinary moments through degree seven vanish by \(\mathbf b\odot\mathbf q=\gamma\mathbf d\) and the signed pools. Uniqueness uses the positive \(X\,dX\) Gram after anchoring at zero. Hence this invariant rank-\(n\) hull lies in \(F_8\). Rank ten directly contradicts \(f_8=9\); ranks eight and nine contradict \(f_9\le11\) by the gain of four.

## 2. Earn a genuine degree-two model and a distinct spare stage

Assume \(n\ge11\). There is a nonzero polynomial \(R\) of degree at most two and a column \(\mathbf q'\) differing from \(\mathbf q\) only by an element of \(V\), such that \(\mathbf q'\) equals \(R(\mathbf c)\) on the actual support \(Q=\{i:q_i\ne0\}\) and is zero outside \(Q\).

For \(k=0\), \(F_4\subseteq\mathbf v\,\mathbb R[X]_{\le3}(\mathbf c)\), since its mark belongs to \(F_5\) and \(C^5\mathbf v\) does not. Also \(F_6=\mathbf v\,\mathbb R[X]_{\le5}(\mathbf c)\). Write
\[
       \mathbf q=M(C)\mathbf v,\qquad
       \mathbf q^{\odot2}=P_3(C)\mathbf v,\qquad
       \mathbf q^{\odot3}=P_5(C)\mathbf v,\qquad \deg P_i\le i .
\]
On at least eleven numerical \(Q\)-labels this gives \(P_3^2=M P_5\); the degree is at most six, so it is a polynomial identity. If \(M\) is nonconstant, \(M\mid P_3\), and \(P_3/M\) has degree at most two. If \(M\) is constant, \(\deg P_3\le2\) because \(\deg P_5\le5\). Thus \(\mathbf q'=\mathbf q\) and \(R=P_3/M\).

For \(k=1\), \(V\) lives on one numerical clock. The same argument with the next mark gives \(F_4\subseteq V+\mathbf q\,\mathbb R[X]_{\le2}(\mathbf c)\). Write \(\mathbf q^{\odot2}=R(C)\mathbf q+\mathbf z\), \(\mathbf z\in V\). Then \((\mathbf q+R(\mathbf c))\odot\mathbf z=\mathbf q^{\odot3}-R(C)^2\mathbf q\) lies in \(F_6=V+\mathbf q\,\mathbb R[X]_{\le4}(\mathbf c)\), supported at the single \(V\)-clock. Its cyclic polynomial vanishes at at least ten other \(Q\)-labels, hence it is zero. Therefore \(\mathbf q\odot\mathbf z\in V\). If \(\mathbf z=0\) use \(\mathbf q'=\mathbf q\); otherwise \(\mathbf q\) has a single nonzero constant value \(\lambda\) on the support of \(\mathbf z\), and \(\mathbf q'=\mathbf q-\mathbf z/\lambda\) has the required values. The model \(R\) is nonzero since \(Q\) has at least eleven labels, not just the one possible exceptional clock.

There are at least nine distinct labels on actual live nonseed sites. Indeed the literal terminal is such a site, at clock one. If there were at most eight labels, \(1-X\) times the square of their other labels' nodal polynomial would have degree at most fifteen and positive integral. Its quadrature is zero: the physical seed pools cancel at each clock and all remaining live values kill the polynomial. In addition, at least \(n-3\) actual individually silent stages realize the distinct \(Q\)-labels outside the three seed labels. The three disjoint roles therefore use at least six live seed sites, nine distinct live nonseed sites, and \(n-3\) silent \(Q\)-sites. Thus \(n\le13\), with at most \(13-n\) silent sites outside \(Q\).

Let \(a\ne0\) be the clock of the first nonzero-clock live nonseed stage \(i\). All its pure error columns through grade seven vanish individually, by \(\mathbf b\odot F_7=U\) and \(b_i\ne0\). Apply the actual forward primitives to \(X^jR(X)\), \(1\le j\le4\). The advances of \(C^j\mathbf q'\) are in \(F_{j+3}+F_6\subseteq F_7\) since \(\mathbf q\in F_2\), \(V\subseteq F_5\), and \(CV\subseteq V\). Thus strictness gives the identities
\[
 \int_0^a X^jR(X)\,dX
   =\sum_{\substack{g<i\\g\ \mathrm{silent},\ g\notin Q}}
          a_{ig}\,c_g^j R(c_g),\qquad 1\le j\le4 .
 \tag{2}
\]
The masked input is zero at all actual \(Q\)-sites and at every prior live nonseed site (the latter have clock zero). If the right side is zero for these tests, integrate \(X R(X)^2\) using three of the tests. Its integral on the oriented interval from \(0\) to \(a\) is strictly positive, also if \(a<0\), a contradiction. Thus an actual silent stage outside \(Q\) with nonzero masked contribution must precede \(i\). This excludes \(n=13\).

## 3. At twelve labels the spare clock and the actual endpoint grid conflict

Suppose \(n=12\). There is exactly one spare silent non-\(Q\) stage \(g<i\), and its clock \(\xi=c_g\) and \(R(\xi)\) are both nonzero. This saturates the disjoint physical census: six live seed sites (three pairs), nine distinct silent \(Q\)-sites at the nine nonseed \(Q\)-labels, nine distinct live nonseed sites, and \(g\), exactly 25. There are no other slots. In particular the literal origin, which has zero clock and \(q_o=0\), cannot be \(g\) and must be a live nonseed site. The nine live nonseed clocks thus include both zero and one. Their interior nodal polynomial is proportional to \(L'_8\), the derivative of shifted Legendre degree eight: with endpoints zero and one, the interior nodal polynomial of degree seven is orthogonal against \(X(1-X)\,dX\) through test degree six, and hence is unique by positivity. The degree-fifteen ordinary rule is the [fixed Lobatto rule](../erk16-width25-eighth-nine-three-quadratic-labels-visible-triple/README.md) and the two literal endpoint weights are \(1/72\). The first nonzero live nonseed site is an interior point \(a\), not the literal terminal.

Taking three consecutive differences in (2) after multiplying the lower equation by \(\xi\) shows \((X-\xi)R(X)\) is orthogonal for \(X\,dX\) on \([0,a]\) to degree at most two. It has degree three (otherwise its squared norm would vanish). After scaling to \([0,1]\) it is proportional to
\[
                         J_3(X)\coloneqq 35X^3-60X^2+30X-4 .
 \tag{3}
\]
The three roots are simple and interior by positive orthogonality. Thus the two roots of \(R\) are distinct, nonzero, and when divided by \(a\) are roots of \(J_3\).

We now earn an actual origin pure model, not just the numerical origin weight. The head kills every marked \(\mathbf q\) through degree nine by \(E_{11}^\perp\), and kills every mark of the correction \(\mathbf q'-\mathbf q\in V\) by clock invariance. Also \(\mathbf h^{\mathsf T} C^m R(\mathbf c)=0\) for \(m\le9\), because those scalar degrees are at most eleven. Therefore
\[
          \sum_{i\notin Q} h_i R(c_i)c_i^m=0,\qquad 0\le m\le9.
\]
There are only ten actual sites outside \(Q\), namely the nine live nonseed sites and \(g\). The origin is the only one at clock zero, since the nine live clocks are distinct and \(\xi\ne0\). Interpolation and \(R(0)\ne0\) give \(h_o=0\). Also \(d_o=0\). Thus \(\mathbf e_o\in E_8\); \(\mathbf e_t\in E_8\) was already earned. The actual pure subtractions of these two columns have scalar models \(-(1-X)L'_8/72\) and \(XL'_8/72\).

Let \(W=F_7+CF_7\); (1) and \(n=12\) give rank eight, so a nonzero linear combination of these endpoint pure columns lies in \(W\), with nonzero scalar model \(P=M_0L'_8\) for a constant or affine \(M_0\). On actual \(Q\)-sites the endpoint columns themselves vanish. For \(k=1\), \(W=V+\mathbf q\,\mathbb R[X]_{\le6}(\mathbf c)\); away from the one \(V\)-clock the true equality on at least eleven labels is \(P=R S\) for \(\deg S\le6\), up to an absorbed sign. Degrees at most eight make it an identity, so \(R\mid P\).

For \(k=0\), \(W=\mathbf v\,\mathbb R[X]_{\le7}(\mathbf c)\) and \(\mathbf q=M(C)\mathbf v\), so on twelve labels \(M P=R S\) with \(\deg S\le7\). Degrees at most nine again give an identity. If \(M\) is nonconstant, its root is \(\xi\): there must be some nonzero \(F_7\)-read at \(g\), because otherwise one could apply (2) at \(g\) itself using zero preceding masked input, and positivity would contradict \(\xi\ne0\). Here \(F_7=\mathbf v\,\mathbb R[X]_{\le6}(\mathbf c)\), so \(v_g\ne0\), while \(q_g=0\). Since \(R(\xi)\ne0\), \(M\) is coprime to \(R\). The same divisibility \(R\mid P\) follows, including when \(M\) is constant.

At least one of the two distinct roots of \(R\) is therefore a fixed Lobatto interior root (the affine factor can account for at most one). But no quotient of two fixed Lobatto interior roots is a root of \(J_3\). The independent exact replay checks this as follows. Take the primitive integer \(D_7(X)=1430X^7-5005X^6+7007X^5-5005X^4+1925X^3-385X^2+35X-1\), proportional to \(L'_8\), and set
\[
                     B(X)=\operatorname{Res}_{Z}(D_7(Z),D_7(ZX)).
\]
It has degree 49. The characteristic-zero polynomial gcd of \(B\) and \(J_3\) is one. For a compact independent modular check at 101 both degrees are preserved, the remainder of \(B\) modulo \(J_3\) is \(-9X^2-2X-37\), and multiplying that remainder by \(3X^2-31X-30\) and adding \((50-5X)J_3\) gives \(1\) modulo 101. If \(D_7(a)=D_7(a\alpha)=0\), the resultant vanishes at \(\alpha\); it cannot also be a root of \(J_3\). This rules out the required root of \(R\), closing the twelve-label case.

The arithmetic replay certifies the stated coefficient check. The rest is a written proof on the original tableau and does not change the unrestricted order-sixteen bound.
