# Eleven quadratic labels are impossible in the invisible fourth-grade chart

**Theorem.** Let a real, strictly explicit 25-stage Runge–Kutta tableau satisfy the ordinary rooted order conditions through sixteen. Use rooted grade equal to size minus one. Assume \(f_8=9\), zero first reverse seed, \(\dim L_6=7\), and three numerical labels on the original quadratic reverse seed \(\mathbf d\). Write \(\mathbf c=A\mathbf1,\ C=\operatorname{diag}(\mathbf c),\ Y=I-C,\ N=A^{\mathsf T}\), and \(\mathbf q=2A\mathbf c-\mathbf c^{\odot2}\). Assume \(\mathbf b\odot\mathbf q\ne0\) and \(\mathbf b\odot F_4=U\), the span of the three actual signed seed-fibre rows. Then \(\mathbf q\) occupies exactly three numerical labels on its support. This eliminates the larger-support alternative only; it is not an unconditional stage bound.

By the [large-support classification](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-large-support/README.md), it suffices to exclude exactly eleven numerical labels on \(Q=\{i:q_i\ne0\}\). We use all of that proof's original-space interfaces: \(\mathbf b\odot\mathbf q=\gamma\mathbf d\), \(\gamma\ne0\); \(\mathbf b\odot F_7=U\); at least nine distinct live nonseed clocks; a nonzero polynomial \(R\) of degree at most two and an actual column \(\mathbf q'\) equal to \(R(\mathbf c)\) on \(Q\) and zero outside \(Q\), with \(\mathbf q'-\mathbf q\in V\). Here \(V\) is the largest invariant subspace of \(F_5\), with dimension zero or one. If \(V=0\) then \(\mathbf q=M(C)\mathbf v\) with \(M\) affine or constant and \(F_7=\mathbf v\,\mathbb R[X]_{\le6}(\mathbf c)\); otherwise \(F_7=V+\mathbf q\,\mathbb R[X]_{\le5}(\mathbf c)\), with \(V\) supported at a single numerical clock. Put \(W=F_7+CF_7\), of rank eight.

## 1. Pairing with the actual head and identifying the first forward shape

At least fourteen physical sites belong to \(Q\): at least six live seed sites (all in \(Q\)), and at least eight individually silent sites realizing the eight \(Q\)-labels outside the seed labels. A live site outside \(Q\) is exactly a live nonseed site. The ten true moments
\[
                 \sum_{i\notin Q}h_i R(c_i)c_i^m=0,
                         \qquad m=0,\ldots,9
 \tag{1}
\]
follow by subtracting \(\mathbf h^{\mathsf T}C^m\mathbf q'=0\) from \(\mathbf h^{\mathsf T}C^m R(\mathbf c)=0\). The marks of \(\mathbf q\) are paid in \(E_{11}\); all marks of its invariant correction already lie in \(F_5\); the scalar degrees are at most eleven. Here \(\mathbf h\in E_{11}^\perp\) is the actual reflected head. There are at most eleven physical sites outside \(Q\), including the literal terminal at which \(h_t=0\). Thus (1) makes every **numerical pooled** \(h_i R(c_i)\) outside \(Q\) zero, by interpolation on at most ten potentially nonzero labels. It does not assert individual zeros at repeated clocks.

Let \(a\ne0\) be the clock of the first nonzero-clock live nonseed stage. As in the large-support proof, applying forward primitives to \(X^j R(X)\), \(1\le j\le4\), gives
\[
           \int_0^a X^jR(X)\,dX
           =\sum_{\substack{g<i\\g\ \mathrm{silent},\ g\notin Q}}
                a_{ig}c_g^j R(c_g) .
 \tag{2}
\]
The same computation applies at any earlier off-\(Q\) stage at which \(F_7\) vanishes. There must be at least one earlier silent stage outside \(Q\) with nonzero clock and nonzero masked contribution; otherwise (2) would give a zero positive integral of \(XR^2\).

There is at most one numerical clock of any nonzero \(F_7\)-read outside \(Q\): in the zero-invariant case it must be the single root of \(M\), and in the rank-one invariant case it is the clock of \(V\). The first physical off-\(Q\) stage with nonzero clock must have some \(F_7\)-read, or the same primitive calculation at that stage has no nonzero predecessor and contradicts positivity. Denote this clock by \(\xi\). In particular \(\xi\ne0\), and an off-\(Q\) stage at any other label is blind to \(F_7\).

In fact
\[
          J(X)\coloneqq (X-\xi)R(X)
               \quad\text{is proportional to}\quad J_3(X/a),
          \qquad J_3(X)\coloneqq35X^3-60X^2+30X-4 .
 \tag{3}
\]
If there is only the one effective nonzero preceding label in (2), it is \(\xi\): this is obvious if there is otherwise no nonzero off-\(Q\) predecessor; if there is a distinct earlier blind predecessor, the argument below applies regardless of its actual contribution at \(i\). Taking the three consecutive differences between successive equations in (2) proves (3) in the one-label case, by weight-\(X\) orthogonality on the oriented interval from zero to \(a\). If \(R\) had lower degree, the resulting polynomial of degree at most two would have zero squared norm. The same proof works if the two preceding nonzero spare stages share the one label; an extra zero-clock predecessor contributes nothing.

Otherwise there is a second distinct numerical nonzero off-\(Q\) predecessor, at clock \(\eta\). All but two off-\(Q\) physical sites are needed for the nine live nonseed labels, so there are at most two such silent stages. The \(\eta\)-site is later than the \(\xi\)-site and has zero \(F_7\)-reads. Applying (2) at this earlier blind site now gives \(J(X)\) proportional to \(J_3(X/\eta)\) by the one-predecessor argument. Taking two consecutive differences with the factor \((X-\xi)(X-\eta)\) in (2) at \(a\) gives, after setting \(A=a/\eta\), both
\[
 \int_0^A X(X-1)J_3(X)\,dX=0,\qquad
 \int_0^A X^2(X-1)J_3(X)\,dX=0 .
\]
Their exact polynomial gcd up to a nonzero factor is \(A^2(A-1)^2\), as replayed. Since \(A\ne0\), \(a=\eta\), and (3) holds again. If the \(\xi\)-site has zero masked contribution at \(i\), the same argument still applies and its contribution at the blind \(\eta\)-site is necessarily nonzero. In all cases \(R\) is quadratic with two distinct roots, \(R(0)\ne0\), \(R(\xi)\ne0\), and its two roots divided by \(a\) are roots of \(J_3\).

## 2. If zero has a live representative among nine labels, use the actual endpoint blocks

First suppose the ordinary nonseed rule uses exactly nine distinct live labels and one is zero. Clock one is present by the literal terminal. The ordinary scalar rule is supported on those nine labels because the true seed ordinary pools all cancel. Thus the nonseed labels are the fixed Lobatto labels and both endpoint **aggregates** are \(1/72\), by the same positive \(X(1-X)\)-orthogonality and endpoint cardinals as in the [large-support proof](../erk16-width25-eighth-nine-three-quadratic-labels-invisible-large-support/README.md). In particular \(a\) is a fixed interior label and the two roots of \(R\) are strictly between zero and \(a\), so \(R(0)R(1)\ne0\).

Take the actual indicators of the outside-\(Q\) zero and unit blocks. Each indicator is killed by \(U\) (all seed sites are in \(Q\)), and by every head mark: this is the zero signed \(h\)-pool at that label earned from (1) and the nonvanishing \(R\)-value there. Hence both belong to \(E_8\). The zero block has literal origin value one and ordinary aggregate \(1/72\), even if the origin is silent or one of several copies. The unit block has origin value zero and ordinary aggregate \(1/72\), even if not the literal terminal axis. Their actual pure subtractions have scalar profiles \(-(1-X)L'_8/72\) and \(X L'_8/72\). A nonzero linear combination of these parts belongs to rank-eight \(W\) and has nonzero scalar profile \(P=M_0L'_8\), affine or constant \(M_0\).

The endpoint indicators themselves vanish on \(Q\). If \(\dim V=1\), the \(W\)-fit away from its single clock gives \(P=R S\), with \(\deg S\le6\), on at least ten distinct \(Q\)-labels; degrees at most eight make it an identity. If \(V=0\), then \(W=\mathbf v\,\mathbb R[X]_{\le7}(\mathbf c)\), and \(M P=R S\) holds on eleven labels with degree at most nine. If nonconstant, \(M\) vanishes at the first visible off-\(Q\) clock \(\xi\), and \(R(\xi)\ne0\), so \(R\mid P\) in either case. One of the two distinct roots of \(R\) must therefore be a fixed interior Lobatto label. This contradicts the exact characteristic-zero ratio resultant in the large-support proof, since that root divided by \(a\) is a root of \(J_3\).

## 3. The other two physical censuses give two incompatible orientations of the same cubic

It remains to consider the live nonseed rule with either ten distinct labels, or nine distinct labels none of which is zero. No more than ten are possible: at least fourteen \(Q\)-sites and at least one off-\(Q\) nonzero silent stage are already occupied.

* With ten distinct live nonseed labels, fourteen \(Q\)-sites, ten such live sites and the earlier proper silent site exhaust all 25 positions. Thus the literal origin is live, there is exactly one silent site outside \(Q\), at \(\xi\), and all live nonseed abscissae are physically distinct.
* With nine distinct live nonseed labels and none at zero, the literal origin is silent and lies outside \(Q\). It is distinct from the earlier nonzero silent site. Fourteen \(Q\)-sites, nine live nonseed sites and these two silent sites exhaust 25. The live nonseed labels are physically distinct; no live one shares the silent origin's zero clock.

In either census a live nonseed site with \(R(c_i)\ne0\) and \(c_i\ne\xi\) cannot share its clock with another site outside \(Q\) (the extra silent zero site in the second census has no live match). Thus (1) makes \(h_i=0\) individually at every such site. In particular it makes \(h_i=0\) at the last physical live nonseed receiver \(i\) with \((1-c_i)J(c_i)\ne0\); it exists since there are at least nine distinct labels and at most four killed labels. Write \(z=c_i\). Also \(d_i=0\).

For \(j=1,2,3\) use the original reverse input
\[
        Y^j\mathbf b\odot(C-\xi I)(R(\mathbf c)-\mathbf q').
\]
This is zero on \(Q\), zero at all silent sites, and zero after the chosen receiver, so its \(N\)-read there is zero. The removed weighted row lies in \(U\), since \(\mathbf b\odot\mathbf q'\in U\) and \(U\) is invariant. Its transpose belongs to \(L_4\). The actual reflected scalar primitive has input degree at most six, so its residual also belongs to \(L_6\). All these residual rows vanish at the receiver because \(d_i=h_i=0\). Divide by its nonzero \(b_i\) to get
\[
                           \int_z^1 (1-X)^jJ(X)\,dX=0,\qquad j=1,2,3 .
\]
Consequently \(J\) is also a reflected and scaled weight-\(X\) degree-three Jacobi polynomial on the interval from \(z\) to \(1\). This works for either sign of \(1-z\) by substitution. Equality of the cubic root sets from this result and (3) would make the affine map
\[
                                x\longmapsto \frac{1-(1-z)x}{a}
\]
permute the three distinct real roots of \(J_3\). A positively oriented affine permutation of a linearly ordered three-point set is the identity, which is impossible here because the intercept \(1/a\) is nonzero. A negatively oriented affine permutation must swap the two extremes and fix their midpoint, which requires the mean of all three roots to be a root. The mean is \(4/7\) from the coefficients, whereas \(J_3(4/7)=4/49\ne0\). This rules out both censuses.

The proof uses actual original weighted and unweighted spaces throughout. It does not exclude the remaining small-support chart or supply a new unrestricted stage bound.
