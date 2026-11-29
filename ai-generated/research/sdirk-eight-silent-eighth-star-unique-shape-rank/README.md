# The actual star fifth is a genuine shape cut, and the three terminal/fifth shape rows have rank two

In the ten-stage strict SDIRK8 mixed-quintic, quadratic-reverse, actual silent-eighth **star** chart, the actual noncubic fifth linear row is nonzero. Together, the two terminal ratio rows and that fifth row have **rank exactly two**. Thus for each true \((g,s,z)\) the entire projective mixed shape is unique. This excludes the whole lower-rank branch, whether the true mixed and reverse numerators are coprime or not. It is not a global exclusion of true rank two, or of ten-stage strict SDIRK8. The real stage interval remains **10–11**.

Use the precise [actual five-row pencil and branch assumptions](../sdirk-eight-silent-eighth-star-four-gauss-contacts/README.md): the ordinarily/reversely silent first stage is the sole quadratic-defective row, the later nine clocks are distinct, the eighth is the only other ordinarily silent row and is actually reverse-live, \(T\) is quadratic and \(S=(X-\rho)\ell_4+\eta\ell_3\), \(\eta\ne0\). The complete cubic-star alternative was [excluded already](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-regular/CUBIC-STAR-EXACT-COVERAGE.md). The normalized early clocks are \(A=2+2t,B=2-2t,s,y=(3s-1)/2\), with \(2t^2=1\); their physical clocks are \(a=gA,b=gB,q=gs,q_5=gy\), \(g=\gamma\ne0\). At the terminal pair \(x=1-g,c=x-gu\) the paid gap has \(u^3-4u^2-u+2=0\). Denote the five shape rows in their original order by \(W_0(z),\ldots,W_4\), with true terminal ratio \(z\). Here \(W_0,W_1\) are affine in \(z\), while \(W_4=MF(q_5)-\Delta E S(q_5)\) is the true fifth row, independent of \(z\). All rows are on \((X\ell_4,-\ell_4,\ell_3)\) and kill the same nonzero homogeneous shape.

## Exactly two candidate fields for total fifth-row loss

Under \(W_4=0\), divide its first coefficient by \(g^3(s-A)(s-B)(y-A)(y-B)(y-s)\), and its other two by the same factors with \(g^2\) in place of \(g^3\). In the first two resulting polynomials divide the true \(D(s)\ne0\) from the [head-graph pivot](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth); finally divide all three by the nonzero constant \(t\). The three exact parents are **rational** with \((g,s)\)-degrees \((4,5),(4,5),(7,7)\). The three original \(s\)-Sylvester resultants have \(g\)-degrees \(40,63,63\). Their exact rational gcd has just two simple irreducible degree-twelve factors, \(G_0,G_1\), specified by the complete ascending integer arrays in the [source replay](exact-replay.txt). No rational leading coefficient of a trial clock is discarded.

In each field \(\mathbb Q[g]/G_i\), the three \(s\)-parents have exact monic joint gcd \(s-s_i(g)\), with \(s_i\) of degree eleven in \(g\); the code computes both using univariate field Euclid. On \(G_1\), direct substitution in the original field gives \(H_4(s_1)=0\), impossible at the [genuine ordinary fourth](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-hole4/README.md). On \(G_0\), the original \(E=4E_A\) and \(P_A\) both specialize to zero. Here the star \(R_A=R_\tau=1/4\), and \(J=0\) at the actual \(y=(3s-1)/2\); the [true cross identity](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#excluding-both-slope-loss-in-every-actual-front) then gives \(E_\tau=E_A=0\), already excluded even without determining \(h_5\). A separate, direct proof over the reals tests the original terminal equations below.

## The larger rank-one exclusion, including its true residual field

Suppose the rows \(W_0(z),W_1(z),W_4\) have rank at most one at a true tableau. For \(j=0,1\), write \(W_j=B_j+z C_j\). All of the following necessary equations hold whether or not a candidate row or a chosen minor vanishes:
\[
 Y_j=\det(W_4,B_j,C_j)=0,\qquad
 V_j(z)=(W_j)_0(W_4)_1-(W_j)_1(W_4)_0=0 .
\]
Here the first equation holds since \(W_j(z)\) and \(W_4\) are proportional or one vanishes. Use these symbols for the true-unit-deflated versions as well. In the ordered guard list of the [Gauss-contact source](../sdirk-eight-silent-eighth-star-four-gauss-contacts/README.md#exact-fifth-row-exact-minors-and-legal-source-divisions), the exact exponent vectors for \(Y_0,Y_1,V_0,V_1\) and the cross projection \(Z=\operatorname{Res}_z(V_0,V_1)\) are printed in [full](exact-replay.txt). An additional exact factor \(D(s)\) is removed from each \(Y_j,V_j\); no Gaussian, fifth-slope, or residual numerator factor is removed by its behavior in a reduction. The only guards are the strict diagonal, distinct actual pegs, genuine \(H_4(s)\ne0\) and paid \(D(s)\ne0\). The \((g,s)\) degrees of the two \(Y_j\) are both \((9,3)\); each \(V_j\) has \((g,z,s)\)-degrees \((11,1,10)\). The deflated \(Z\) has \((g,s)\)-degrees \((19,10)\). No inversion of a ratio-line leading coefficient is used.

The original-field projections are
\[
 H=\operatorname{Res}_s(Y_0,Y_1)=g^7G_0(g)K_{27}(g),\qquad
 P=\operatorname{Res}_s(Y_0,Z),\qquad \deg_g P=147 .
\]
The replay forms the actual Sylvesters over \(\mathbb Q(t,u)\) and multiplies back \(g^7G_0\) into the degree-27 quotient of the degree-46 first parent. This is a case split on \(G_0\), **not a claim that \(G_0\) is a physical unit**. At the simple place \((1129,203,238)\), \(K_{27},P\) retain degrees 27 and 147, leading 713 and 889, and are coprime. The independent place \((1783,79,191)\) gives full leading 410,1049 and gcd one. Thus their fixed \(g\)-resultant is nonzero in the original field. An actual finite \(g\) cannot satisfy both, even if intermediate ratio or fourth-clock leading coefficients drop. Since \(g\ne0\), every remaining candidate has \(G_0(g)=0\).

Do not discard this component just because its degree-twelve factor also appeared under the smaller fifth-row-loss assumption. Instead, reduce **both new cubics** \(Y_j\) modulo \(G_0\). There the exact identities
\[
 Y_j=(s-s_0(g))B_j^*(s),\qquad \deg_s B_j^*=2
\]
hold. The replay computes the cofactor resultant in the algebra \((\mathbb Q[g]/G_0)[u]/(u^3-4u^2-u+2)\); the two cubics no longer depend on \(t\). Its multiplication matrix on \(1,u,u^2\) has determinant whose rational numerator modulo \(G_0\) is of degree 11 and coprime to \(G_0\). Hence that element is a **unit of the entire cubic algebra**; no irreducibility of the cubic over the degree-twelve field, nor a particular embedding of it, is presumed. Thus \(s=s_0(g)\) is forced by these new equations on every component. This is precisely the true-fifth-slope loss excluded above. Rank at most one is impossible. The nonzero actual shape bounds the rank of \(W_0,W_1,W_4\) above by two, completing the proof. This does not assert that a particular pair of these rows is always independent.

## Real root isolation and independently verified terminal signs

Sturm counts over \(\mathbb Q\) give four real roots of \(G_0\) and **all twelve real** roots of \(G_1\). The disjoint thousandth intervals \((j,j+1)/1000\) have starts
\[
 G_0: 146,165,197,2335;\qquad
 G_1: -268,2,25,39,66,104,169,220,306,854,1511,2254 .
\]
The source checks the total real-root count, squarefreeness and strict rational signs before refining each interval. For \(G_1\), the exact zero \(H_4(s_1)\), not a small numerical value, forbids all twelve. On \(G_0\), independently of the total-slope-loss argument, evaluate the two full original terminal minors \(m_{012}(z),m_{013}(z)\). Their fixed cubic/quartic Sylvester determinant is strictly nonzero in all \(4\cdot2\cdot3=24\) combinations of real \(g,t,u\). In increasing \(g\), then \(t\), then \(u\) order, the signs are
\[

 (-,-,+,+,+,-),\quad (+,+,+,-,-,-),\quad
 (-,-,-,+,+,+),\quad (+,-,-,-,+,+).
\]
The direct [384-bit check](real-replay.txt) uses outward-rounded integer interval operations on the original three-head and terminal-derivative rows, their two three-by-three minors and the seven-by-seven determinant. The [separate reduced-form check](reduced-real-replay.txt) first forms the exact terminal determinant in the \(G_0,t,u\) algebra and clears a positive common denominator, then evaluates its 36 nonzero integer coefficients at 1,536-bit isolating boxes. Both computations agree on every single sign. These are signed enclosures, not floating approximations used as a nonvanishing test.

Run `python3 rank.py`, `python3 real.py` and `python3 reduced_real.py` with `python-flint==0.9.0`. They use the preceding true-pencil source, accepting the same optional `--graph PATH`. `rank.py --vectors` and `reduced_real.py --vectors` emit the finite coefficient data and compact real determinant/brackets respectively. The [portable kernel receipt](../../lean/RKCert/ReviewedNative/SDIRK8StarUniqueShapeRankCore.lean) checks the 1129 full Bézout identity, actual algebraic root brackets, and all 24 outward-rounded strict signs on [four stock Lean releases](portable-replay.txt). The full chart-to-rank and exact resultant/field calculations are source proofs; no end-to-end RK theorem is asserted in Lean.
