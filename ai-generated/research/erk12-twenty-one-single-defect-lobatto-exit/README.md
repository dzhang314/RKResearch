# A real 21-stage Lobatto splice with one grade-six defect cannot close

This excludes a specific attempt to remove one of the eleven forward rows from the exact [22-stage order-twelve construction](../erk12-twenty-two-real-lobatto/README.md). The obstruction uses **necessary ordinary rooted order conditions**, not a failure of a stronger sufficient simplifying assumption. It allows arbitrary real causal taps on any number of earlier **interior** scalar reverse probes. It does not exclude other 21-stage architectures, different forward or reverse seeds, transmitted reverse endpoint probes, or mergers beyond the standard splice.

## Exact scope

Use the seven fixed real Lobatto nodes \(x_i\), ordered as in the 22-stage packet, and their exact nonzero weights \(\lambda_i\) through scalar degree eleven. Set \(y_i=1-x_i\). Indices in the replay are zero-based; the midpoint is index 3.

* Take the unchanged nine-row forward seed and degree-four decoder \(D_0=\Pi_5\) from `build22.fchart`. Append the tenth row \(I_aD_0\) for any nonmidpoint interior Lobatto clock \(a\), where \(I_af=\int_0^a f\). Define \(Z(v)=v_{\rm new}-(D_0v_{\rm old})(a)\). The forward decoder is \(D=D_0+JZ\), with \(J\) in the two-dimensional old grade-six defect space and \(J(a)=1\). This includes the degree-four five-observation decoder and its full one-parameter released degree-five family.
* Use the same six reverse seed rows \(R\) and degree-three decoder \(D_R\) from `build22.reverse`. Its rough clock is any nonzero mesh \(y_i\); its mixed sixth clock \(r\) is any nonmidpoint interior \(y_i\). Both signed copies have identical incoming rows. The seven scalar reverse rows, in any strict order, integrate the old decoder to their \(y_i\), with arbitrary corrections of the form \(\sum_{j\ {\rm prior\ interior}}\Gamma_{ij}(v_j-(D_R v_{\rm old})(y_j))\). Neither endpoint scalar row transmits a probe. Signed-copy differences used to implement the six fusions are allowed, as they vanish on every reverse word. The old six actual reverse word rows through length three span all six coordinates, so an extra effective old-only correction preserving these same lower scalar values is necessarily zero.
* Take the exact signed weighted transpose and forward attachment \(B=(I-TE)D\) from the 22-stage construction. Here \(L\) is the reverse matrix, \(T\) its signed weighted transpose, \(I\) and \(E\) are primal primitive and evaluation at the actual clocks, and the suffix weights are the signed copies and the \(\lambda_i\). Literal physical folding preserves all rooted evaluations. We prove no order twelve even before folding; the proposed 21-stage count would come from the same six signed-copy and two forward-endpoint merges.

## The actual rooted source tests

Write \(g_t(X)=|t|X^{|t|-1}/t!\), with the usual rooted tree factorial, and \(\rho_t=g_t-D\Phi_{t,F}\) for the forward discrepancy. The true suffix rooted profile error obeys the following rule: each child primitive contributes the linear source \((TE-I)\rho_t\) or propagation \(T\) of the same child's stage error. The other child branches contribute their nominal factors \(X^{|s|}/s!\). This follows by direct substitution in the lower-left block \(B\). There are no products of two errors through size twelve, because each erroneous child has size at least six. Thus each source is moved to the reverse side by the weighted transpose along its unique ancestral path. Use \(X=1-Y\) for multiplication on the reverse side, and \(L\) for its primitive.

If an actual reverse word vector \(W\) has nominal polynomial \(w(Y)\), the signed copies cancel, giving its source contribution
\[
 {\cal R}_\rho(W)=\sum_i\lambda_i\{\rho(x_i)(LW)_i-(I_{x_i}\rho)W_i\}.
\]
The nominal version is zero, by exact scalar quadrature and polynomial Fubini:
\(\int_0^1 \rho(x)I_{1-x}w\,dx=\int_0^1 I_x\rho\,w(1-x)\,dx\).
Every occurring integrand has degree at most eleven. At reverse length at most three, both scalar reads are true by the lower decoder, including the primitive, so the contribution vanishes. At length four, \(W_i=w(y_i)\) is true. For \(\sigma=w-D_RW_{\rm old}\), the primitive difference at a scalar site is
\[
 \delta_i(\sigma)=-I_{y_i}\sigma+\sum_{j<i}\Gamma_{ij}\sigma(y_j),
 \qquad {\cal R}_\rho(W)=\sum_i\lambda_i\rho(x_i)\delta_i(\sigma),
\]
where \(j<i\) means strict reverse chronology. The space of these \(\sigma\)'s is \(V=\langle Y^2(Y-1)^2,\,Y(Y-1)(Y-1/2)(Y-r)\rangle\).

Here are the necessary contextual tests, including how the other possible sources are controlled. Start from a unary root over the named source tree. A unary wrap and a new leaf at the root give, respectively, a primitive and a clock multiplication on the propagation path. These operations realize each reverse word in \(L,X\); one can equally use \(Y=1-X\) by linear combinations and the shorter tests.

1. For a source \(t\) of size six and four context operations, test all \({\cal R}_{\rho_t}(W)\) at size eleven. For a source of size seven that is **nonunary**, the same test occurs at size twelve, with no size-six source inside it. Any later ancestor source in these two tests gives a shorter word and is already zero. Distinct branches cannot both contain a source of size six through size twelve.
2. For a size-six \(t\), reverse word \(XW\) with \(\operatorname{len} W=4\) is realized by attaching a leaf at the first unary source parent **before** any further operation. This removes the potential intermediate size-seven source. At size twelve one therefore obtains \({\cal R}_{\rho_t}(XW)=0\).
3. The size-twelve test leaving that parent unary and applying its primitive instead gives exactly \({\cal R}_{\rho_{[t]}}(W)+{\cal R}_{\rho_t}(LW)=0\), with \([t]\) the unary size-seven root over \(t\). Both contribute with unit coefficients. One cannot simply assume the two terms vanish separately.

## The three eligible sites and their forced chronology

All old grade-six discrepancies span the odd space \(U_6=\langle X(X-1)(X-1/2),\, X(X-1)(X-1/2)^3\rangle\), as checked on actual rooted profiles. Their sum with the **nonunary** old grade-seven discrepancies is \(U=\{f\in\mathbb R[X]_{\le6}:f(0)=f(1/2)=f(1)=0\}\). On both groups the newly appended stage is an honest evaluation, since immediate children have size at most five. The discrepancy is changed by \(f\mapsto f-Jf(a)\). Because \(J\in U_6\) with \(J(a)=1\), the image of \(U\) is exactly its three-dimensional subspace vanishing at \(a\), and the image of \(U_6\) is the line spanned by
\[
 h(X)=X(X-1)(X-1/2)(X-a)(X-(1-a)).
\]
In particular \(h\) is supported on two nonmidpoint interior mesh sites and \(I_1h=0\).

The image of \(U\) has arbitrary evaluations at the other three (eligible) interior sites, by polynomial interpolation with four prescribed roots. Since the \(\lambda_i\) are nonzero, test 1 therefore forces \(\delta_i=0\) as a linear functional on \(V\) at every eligible site. At the first eligible site, no earlier interior observations makes this impossible already for \(Y^2(Y-1)^2\), whose primitive is positive at every interior \(y_i\). Having just one earlier observation, at \(a\) or the midpoint, would require the primitive to be a multiple of that evaluation on \(V\). All 96 such augmented determinants are nonzero in the exact radical field. Thus the two other interior sites \(a\) and \(1/2\), denoted \(p,q\) in **reverse chronological order**, precede all three eligible sites. In particular their primitive defects are \(\delta_p=-I_{y_p}\) and \(\delta_q=-I_{y_q}+cE_{y_p}\) on \(V\), for the one real coefficient \(c=\Gamma_{q,p}\). Endpoints are not used as probes by hypothesis.

## An exact contradiction from the true unary terms

For \(h\) defined above, form the effective correction row and its discrepancy functional
\[
 C_j=\sum_i\lambda_i h(x_i)\Gamma_{ij},\qquad
 Q(f)=\sum_i\lambda_i h(x_i) I_{y_i}f,\qquad
 {\cal E}(f)=\sum_j C_j f(y_j)-Q(f).
\]
The latest of the two physical support sites of \(h\) cannot transmit into either support row, so there are at most four possible interior sensors. Test 1 gives \({\cal E}=0\) on \(V\). For length-five words \(XW\), the scalar value is still true; their decoder discrepancies have degree at most five. Test 2 gives \({\cal E}=0\) also on their discrepancy space. The exact reverse replay shows the joint space is \(Y(Y-1)\mathbb R[Y]_{\le3}\). Evaluations at the four potential sensors are thus a basis. Even if a sensor is not chronologically used, extend its coefficient by zero: all four \(C_j\) are fixed by ordinary interpolation on this factored polynomial space.

Choose a linear combination of size-six trees with old discrepancy exactly \(h\). The new discrepancy is still \(h\). For its unary size-seven combination, the discrepancy at the two pilots equals \(I_{x_i}h\). At \(a\) this follows immediately from \(D(a)=E_{\rm new}\). At \(1/2\) both the old degree-three decoder used to append the actual midpoint and \(D_0\) agree on the two endpoints and the zeroth and first scalar moments. Their difference is a multiple of the symmetric zero-mean polynomial \(X(X-1)(X^2-X+1/5)\); its half-interval primitive is zero. Thus the actual midpoint input is \(I_{1/2}D_0\) as needed. The unary discrepancy vanishes at \(0,1\) as in the original forward seed.

For each word \(W\) of length four, let \(\sigma=w-D_RW_{\rm old}\) and let \(\sigma_5=I_Yw-D_R(LW)_{\rm old}\). The length-five scalar value difference of \(LW\) is \(\delta_i(\sigma)\). Its scalar primitive difference includes
\(-I_{y_i}\sigma_5+\sum_j\Gamma_{ij}(\sigma_5(y_j)+\delta_j)\).
In the coupled test 3 the term \(-\sum_i\lambda_i I_{x_i}h\,\delta_i\) from \({\cal R}_h(LW)\) cancels \({\cal R}_{\rho_{[t]}}(W)\): the eligible defects are zero, the two pilot coefficients agree as just proved, and endpoint terms are zero (\(I_0h=I_1h=0\)). The surviving condition is \({\cal E}(\sigma_5)+C_p\delta_p+C_q\delta_q=0\).

The old degree-three reverse decoder has \(\sigma_5(0)=0\) and \(\sigma_5(1)=\int_0^1\sigma\); these identities also follow from evaluation at the actual old endpoint and the old output functional. Subtracting \(Y\int_0^1\sigma\) leaves an element of \(Y(Y-1)\mathbb R[Y]_{\le3}\). As a result the true necessary unary condition is
\[
 {\cal E}(Y)\int_0^1\sigma-C_p I_{y_p}\sigma-C_q I_{y_q}\sigma
                  +c C_q\sigma(y_p)=0 \quad(\sigma\in V).
\]
Evaluate it on the two displayed basis polynomials of \(V\) and eliminate \(c\). All 64 exact augmented determinants are nonzero: four forward pilots, two possible latest support sites, two orders of the pilots, four mixed reverse clocks. The six possible rough clocks have the same polynomial identities and do not affect this test. Hence no real choice of the released forward \(J\) or causal interior taps can satisfy actual order twelve in this chart.

## Replay

Run `python3 -B check.py` next to the published 22-stage packet. Its standard-library arithmetic is exact in the positive degree-eight radical field. It checks the old forward rank and defect spaces from actual rooted profiles, all 24 reverse choices by original word recurrence, and both finite determinant tests independently of any numerical solve. The proof uses no interval approximation or assumption about the unknown \(J\), \(\Gamma\), or \(c\).
