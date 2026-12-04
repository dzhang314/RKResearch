# The visible pair cannot have a nonorigin zero output or one normalized endpoint

Consider a real strictly explicit 25-stage tableau with ordinary rooted order sixteen, \(f_8=9\), zero first reverse seed, and \(\dim L_6=7\). Suppose its quadratic reverse seed \(\mathbf d\) has three numerical clock labels and six physical nonzero entries. Write \(\mathbf c=A\mathbf 1\), \(C=\operatorname{diag}(\mathbf c)\), \(Y=I-C\), and \(N=A^{\mathsf T}\); let \(o,t\) be the literal first and last physical sites. Assume \(\mathbf b\odot\mathbf q\ne0\) for \(\mathbf q=2A\mathbf c-\mathbf c^{\odot2}\), and \(\mathbf b\odot F_4=L_3\).

**Theorem.** Every \(b_i\) except possibly \(b_o\) is nonzero. Either both \(b_o,b_t\) differ from \(1/72\), or they both equal \(1/72\) and every column of \(F_8\) vanishes at the literal terminal. In particular the chart with exactly one normalized endpoint is impossible. The first statement does not assume the terminal weight is normalized; it is an actual exclusion of the nonorigin-silent case.

## 1. Earn the weighted degree-eight space and the scalar endpoint profiles

Use the [visible fit](../erk16-width25-eighth-nine-three-quadratic-labels-visible-triple/README.md) and [exact full-space ranks](../erk16-width25-eighth-nine-three-quadratic-labels-full-trace/README.md). With
\[
 U\coloneqq\operatorname{span}(\mathbf d,Y\mathbf d,Y^2\mathbf d),\qquad
 L_j=U+\mathbf h\mathbb R[X]_{\le j-3}(\mathbf c)\quad(3\le j\le6),
\]
normalize \(\mathbf h\) to vanish at the physical seed finishers. There is \(\mathbf u\in F_4\) with \(\mathbf b\odot\mathbf u=\mathbf h\), and \(\mathbf b\odot\mathbf q=\gamma\mathbf d\) with \(\gamma\ne0\). The original head and seed supports are disjoint, and the ordinary weight pooled over the physical seed sites is zero at each seed clock. Every nonzero \(\mathbf h\)-entry is live. By the visible-fit all-zero-pool exclusion, the head has at least thirteen distinct labels with nonzero signed \(\mathbf h\)-pools. A *clean* live site has \(b_i\ne0,\ d_i=h_i=0\). Both literal endpoints are outside seed and head support, whether or not the origin is itself live; the terminal is live.

We need the original \(W\coloneqq F_7+CF_7\) **at exactly rank eight**. The [low-label cyclic theorem](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md) gives \(f_5,f_6,f_7=5,6,7\); strict pure growth and \(\mathbf b\odot F_4=L_3\) give \(f_4=4\). Thus \(F_4=V+\mathbb R\mathbf u\), where \(V\coloneqq\operatorname{span}(\mathbf q,C\mathbf q,C^2\mathbf q)\). On \(F_5\), multiplication by \(\mathbf b\) is injective: the actual pure columns \(\mathbf q,C\mathbf q,C^2\mathbf q,\mathbf u,C\mathbf u\) give five independent weighted images in the rank-five \(L_4\). Since \(C^3\mathbf q\in F_5\) has weighted image in \(U=\mathbf b\odot V\), injectivity gives \(C^3\mathbf q\in V\), whence \(CV\subseteq V\) on the full original stage space. By the same dimension and independence argument through grade seven, \(F_j=V+\mathbf u\,\mathbb R[X]_{\le j-4}(\mathbf c)\) for \(4\le j\le7\). Therefore
\[
       W=V+\mathbf u\mathbb R[X]_{\le4}(\mathbf c),\qquad
       \dim W=\dim(\mathbf b\odot W)=8,\qquad
       \mathbf b\odot W=U+\mathbf h\mathbb R[X]_{\le4}(\mathbf c).              \tag{1}
\]
The weights are known on both parts of \(W\), without any division by a possibly zero \(b_i\).

Both endpoint axes are in \(E_8\), since \(L_6=E_8^\perp\) and its entries at the two endpoints vanish. In their actual scalar-plus-pure decompositions write \(\mathbf f_t=\mathbf e_t-P_t(\mathbf c)\), \(\mathbf f_o=\mathbf e_o-P_o(\mathbf c)\) in \(F_8\). Put \(L(X)=\frac1{8!}(d/dX)^8[X^8(X-1)^8]\). The same moment calculation as in the [matched endpoint proof](../erk16-width25-eighth-nine-rank-seven-low-seed-physical-count/README.md#2-the-actual-terminal-pure-model-fixes-the-triple-mass) gives
\[
        P_t(X)=b_t X L'(X),\qquad
        P_o(X)=(1-72b_o)L(X)-b_o(1-X)L'(X).                                   \tag{2}
\]
For the origin formula use \(L(0)=L(1)=1,\ L'(0)=-72,\ L'(1)=72\), and integration by parts; \(P_o(0)=1\), with moments \(b_o\,0^j\) for \(0\le j\le7\). Only \(j=0\) has \(0^j=1\). For \(P_t\) the origin value is zero, with moments \(b_t\) for the same \(j\). Uniqueness follows by subtracting candidate polynomials, factoring out \(X\), and testing against the difference divided by \(X\) in the positive \(X\,dX\) Gram. In particular \(f_t(t)=1-72b_t,\ f_o(t)=72b_o-1\). Every column in \(W\) vanishes at \(t\) by the genuine paid pure products and \(b_t\ne0\), and \(\mathbf u^{\odot2}(t)=0\) as \(\mathbf h_t=0\).

## 2. An endpoint profile in the weighted space gives a forbidden stop

Here first suppose
\[
  b_t=1/72,\qquad
  \mathbf b\odot\mathbf f_t\in\mathbf b\odot W,\qquad
  \mathbf b\odot\mathbf u^{\odot2}\in\mathbf b\odot W.                          \tag{3}
\]
The same pointwise argument as in the visible triple shows \(u_i=R(c_i)\ne0\) at all head sites, with \(\deg R\le4\), because \(\mathbf b\odot\mathbf u^{\odot2}\) is supported on the head. From \(\mathbf b\odot\mathbf f_t\) we obtain \(P_t(c_i)=0\) on all nonterminal clean sites and \(P_t(c_i)=-R(c_i)S(c_i)\) on the head with \(\deg S\le4\). The at least thirteen distinct live head labels force the polynomial identity \(P_t=-RS\). The two factors have degree four, with disjoint simple roots in the grid consisting of zero and the seven interior zeros of \(L'\).

The ordinary positive nine-point integration rule on \(0,1,\operatorname{roots}(L')\) is established in the [visible triple proof](../erk16-width25-eighth-nine-three-quadratic-labels-visible-triple/README.md). Each \(R(X)\,dX\) moment through test degree eleven comes solely from clean live sites with weights \(b_iR(c_i)\), since the physical seed pools cancel and the head weights times \(R\) are exactly \(\mathbf h\). Testing with the cardinal polynomials of the four roots of \(S\) and \(1\) shows that every one of these five clocks has a live clean representative: the positive ordinary rule evaluates those degree-eight tests to nonzero values just at their chosen nodes.

Choose the *last physical* clean site with \(y_i b_iR(c_i)\ne0\), of clock \(a\). It is an actual root of \(S\) (not \(1\)). The input \(\mathbf b\odot Y R(\mathbf c)-Y\mathbf h\), cleared by its unique seed part in \(U\), is exactly the weighted clean contribution. It vanishes on every later physical site and on all ghosts because there \(b_i=d_i=h_i=0\). Its actual transpose value at the chosen site is zero. The transposes of the two subtracted terms belong to \(L_5\) by actual transpose and clock growth, so vanish on the receiver. The [paid reverse primitive](../erk-native-paid-primitive-and-physical-reverse-port/RKPaidReversePrimitiveFlag.lean) for the reflected scalar polynomial \(Y R(1-Y)\) of degree five also belongs to \(L_5\) and has zero read there. It follows that
\[
                            \int_a^1 (1-X)R(X)\,dX=0.                         \tag{4}
\]
No stage ghost has been removed or assumed to have a column of zeros.

Reflect by \(X\mapsto1-X\). The nonzero integral in (4) would be \(\int_0^{1-a} X\widetilde R(X)\,dX\), with \(\widetilde R\) a quartic factor in the grid consisting of the seven interior roots and \(1\), and \(1-a\) a complementary root. The independent replay checks all such choices: 105 with four interior factors and an interior receiver, 35 with four interior factors and receiver \(1\), and 140 with \(1\) among the four factors. There are no zeros. Transfer is at prime \(103\), exactly as for the [fixed-grid proof](../erk16-width25-fixed-grid-left-masks-one-right/README.md): the monic rational grid reduces simply away from the endpoints in the degree-four extension, and primitive denominators are units. This rules out (3) even when the selected clean clock in (4) is zero.

There is a mirror exclusion if \(b_o=1/72\), all ordinary output weights are live, and \(\mathbf f_o,\mathbf u^{\odot2}\in W\). With \(P_o=-(1-X)L'(X)/72\), the same argument gives a polynomial factorization \(P_o=-RS\) and five actual clean clocks: the four roots of \(S\) and \(0\). Choose the **first physical** clean site with \(c_i R(c_i)\ne0\), at \(a\), necessarily a root of \(S\). The input \(C(R(\mathbf c)-\mathbf u)\) vanishes on head sites by (2)'s analogous fit for \(\mathbf u^2\); clear it on the seed fibres using the three literal indicator columns obtained by marking \(\mathbf q\) in \(F_4\) (all \(b_i\ne0\)). It then vanishes on every predecessor of the receiver. Their subtracted pure \(A\)-advances lie in \(F_6\) and vanish at a live clean site; the [paid forward primitive](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean) for \(X R(X)\) also has defect in \(F_6\). This gives \(\int_0^a X R(X)\,dX=0\), one of the same 280 excluded stops. The choice of first nonzero clean input, rather than first clean site without qualification, allows clock repetitions and zeros of \(R\).

## 3. The forbidden endpoint cases are consequences of the actual tableau

If \(b_g=0\) at some original nonorigin site, then \(d_g=h_g=0\) by their two weighted pure lifts. Thus \(\mathbf e_g\in E_8\), with scalar profile zero: its original scalar moments all vanish and its scalar profile vanishes at the origin, so the positive \(X\,dX\) Gram gives zero. Hence \(\mathbf e_g\in F_8\). By (1) this nonzero column annihilated by multiplication by \(\mathbf b\) is outside \(W\); dimensions give \(F_8=W+\mathbb R\mathbf e_g\) and \(\mathbf b\odot F_8=\mathbf b\odot W\). Because \(g\ne t\), all of \(F_8\) then vanishes at \(t\), in particular \(f_t(t)=0\) and \(b_t=1/72\). This earns (3) and contradicts the reverse stop. Thus no nonorigin ghost can occur.

If \(b_t=1/72\) and \(F_8\) has a nonzero evaluation at \(t\), then \(W=\ker(\operatorname{ev}_t|_{F_8})\) by dimension. Both \(\mathbf f_t\) and \(\mathbf u^{\odot2}\) are in that kernel, contradicting (3). In particular this applies if \(b_o\ne1/72\), since \(f_o(t)=72b_o-1\). If \(b_o=1/72\ne b_t\), then \(f_t(t)\ne0\) earns the same kernel equality, while \(\mathbf f_o,\mathbf u^{\odot2}\) both vanish there. In this case all weights are live by the first part and \(b_o\ne0\); the mirror stop applies. This proves every assertion of the theorem without closing the remaining all-live or origin-silent endpoint alternatives.

**Replay.** The bundled exact polynomial evaluation uses python-flint 0.9.0; run `python -B replay.py`. No unknown tableau coefficients enter the modular check. This is a written restricted exclusion, not an end-to-end Lean theorem or a new unconditional stage floor.
