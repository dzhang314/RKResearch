# A unique proper clean needs at least five proper dirty predecessors

**Scope.** Consider the real marked width-20 order-14 \(C(2)\) chart \(c_s=1\), \(b_s\ne0\), \(e_6=13\), \(e_7=15\), \(e_{11}=19\). Assume fourteen singleton dirty numerical labels, four literal joint-zero ghost axes \(K\), and the unique nonterminal weighted clean row at a **proper** clock \(r\). Then at least five proper dirty stages precede that clean row. The bound concerns physical chronological stages, not numerical sorting. A unique clean at the origin, or a proper clean with at least five proper dirty predecessors, is not excluded here.

The [live fifth-rank dispatch](../dirk14-width-twenty-marked-c2-live-fifth-rank-dispatch/README.md) pays \(F_5\subset K\), \(f_5=3\), and the genuine pure bands \(F_6=K+\mathbf w\mathcal P_1(\mathbf c)\), \(F_7=K+\mathbf w\mathcal P_2(\mathbf c)\), with \(\mathbf w\) chosen zero on the literal ghosts. Use the terminal-normalized representative. The literal first row is at zero by \(C(2)\), cannot be a ghost because \(K\subset F_6\) and pure vectors vanish there, and is not the proper clean. Thus it is the unique dirty origin. It is included in the principal dirty array.

## 1. The proper clean card determines its rational head

At a nonterminal weighted clean, \(F_6,F_7\) vanish, and by the [true clean reconstruction](../dirk14-width-twenty-marked-live-q-label-cap/README.md#2-with-c2-fixed-proper-clean-pairs-and-the-same-terminal-guard) its scalar card is proportional to \(xP(x)\), where \(P=D/(x-r)\), \(D=L_7'/56\). The true grade-six decomposition therefore gives
\[
                      \mathbf w_i R(c_i)=c_iP(c_i)
                      \quad\text{on every dirty row}
\]
for a nonzero affine \(R\).

Here \(R\) is coprime to \(xP\). Otherwise it is linear, and \(H=xP/R\) is a polynomial of degree five. The vectors \(\mathbf w\) and \(H(\mathbf c)\) agree on all dirty labels except possibly the one root of \(R\); orthogonality to the actual \(\mathbf q\) forces agreement there too if present, because that dirty clock is a singleton. If the shared root were zero, this contradicts \(H(0)\ne0\) and the actual zero head at the dirty origin. Otherwise use \((C-rI)\mathbf w\in F_6\), and add literal \(K\) coordinates as necessary. Its values on all nonterminal rows are the scalar polynomial \((x-r)H(x)\), because the proper clean also reads zero. Testing against that polynomial times \(1-x\) gives the positive \((1-x)\)-weighted squared norm of a nonzero degree-six polynomial, a contradiction to the true grade-six orthogonality (\(6+1+6=13\)). Thus the affine denominator is nonzero on every dirty label.

The actual proper-clean column on dirties is proportional to \(J(xP)+\mathbf w Q_2\) for a quadratic \(Q_2\), where \(J\) integrates from zero. At any earlier proper dirty whose head is zero this would imply \(J(xP)\) vanishes at another proper root of \(D\). The [ordered distinct-root guard](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-missing-mask-complete/README.md#1-an-explicit-fourth-row-gives-proportional-divided-differences) excludes this. Hence all proper dirty predecessors have nonzero head.

## 2. Exactly three donors would fix the denominator

The clean row integrates scalar polynomials through degree six and has no ghost taps, since \(AK\subset F_7\). It has nonzero diagonal \(\delta_r=J(xP)(r)/(rP(r))\) from its own scalar card. It needs at least three distinct earlier proper dirty donors other than \(r\): otherwise \(x(x-r)\) times the square of the hull of the at-most-two such donors has degree at most six, vanishes at every accessible input and has nonzero oriented integral. Thus assuming exactly three proper dirty predecessors makes their clocks different from \(r\).

Scale by \(r\), so the three donors have distinct nonzero clocks \(t_i=z_i/r\). Let \(\eta=\delta_r/r\). By the [early-clean Uvarov cubic calculation](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-silent-early-clean-exclusion/README.md#2-an-exact-cubic-for-both-chronologies), their monic hull \(U\) is the monic form of
\[
       5(84\eta-7)t^3+5(12-156\eta)t^2+5(84\eta-6)t+4-60\eta .
\]
The exceptional \(\eta=1/12\) was ruled out there by the reproducing polynomial for \(t\,dt\), using only the three-donor scalar conditions. Those conditions apply here without assuming a second clean, since the dirty origin still has scalar clock zero.

Use \(P_*(t)=P(rt)\). Let \(N\) be the polynomial of degree at most two whose values divided by \(U'(t_i)\) are the actual scaled masses \(t_i A_{ri}/r\). Explicitly, if \(U=t^3+u_2t^2+u_1t+u_0\) and \(\mu_j=1/(j+2)-\eta\), then
\[
    N(t)=\mu_0t^2+(\mu_1+u_2\mu_0)t+\mu_2+u_2\mu_1+u_1\mu_0 .
\]
This follows by the first three coefficients of the rational function \(N/U\), paid by the degree-three scalar moments at the proper clean after multiplying by \(t\).

Because \(A\mathbf w,A(C\mathbf w)\in F_7\), the clean row kills both. Using the rational head formula and the dirty origin value zero, the two sums state that \(N(t_i)P_*(t_i)/R(rt_i)\), divided by \(U'(t_i)\), annihilates affine polynomials. Hence \(N(t_i)P_*(t_i)/R(rt_i)\) is constant. This constant is nonzero: otherwise all its dirty donor weights vanish, leaving only the origin and the clean diagonal, which cannot integrate both \(x\) and \(x^2\) exactly at the nonzero clean clock. Thus the actual affine denominator is proportional to
\begin{equation}
                  R_*(t)\coloneqq \operatorname{rem}_{U}(N P_*) .
\end{equation}
After rescaling the head we can use \(tP_*(t)/R_*(t)\) on all dirty clocks. No uncancelled denominator is zero at a dirty clock.

## 3. The fourth proper dirty clock gives two incompatible primitives

Use the genuine grade-five affine cutoff: the quadratic coefficient of \(A(p(\mathbf c)|_K)\) on the head must vanish, with \(p(\mathbf c)|_K\) supported on the physical ghost axes. Passing it gives the principal affine primitive law and the quadratic commutator law by \(xJ-Jx=J^2\) and the true grade-six refund. These are the [same one-cut laws](../dirk14-width-twenty-marked-c2-live-rank-three-chronology-transfer/README.md#3-a-proper-clean-immediately-after-the-third-proper-debut), not a lower-order RK claim for the principal array.

On the two-dimensional family \(xV_3\mathcal P_1\), where \(V_3\) is the hull of the three original proper dirty clocks, an on-cut input vanishes before the proper clean. Its commutator at that row is zero, so the nonzero clean diagonal forces its input at \(r\) zero. As \(r\) is not one of the first three donor clocks, this says the cut on this family is evaluation at \(r\) up to a nonzero scalar. In particular \(p=x(x-r)V_3\) passes.

Its commutator vanishes on the first three live dirty heads and hence on all dirties. Consider the next actual proper dirty row, which exists and follows the proper clean. If its clock is not \(r\), its input is nonzero and its diagonal is forced zero by that commutator. If its clock is \(r\), the input itself is zero. In either case the principal \(A\)-images of \(p\) and \(xp\) vanish through that fourth row: all earlier retained inputs, including the clean and the dirty origin, are zero. Thus \(Jp\) is affine times the head and \(J(xp)\) quadratic times it on the first four proper dirties.

Work in the scaled variable. Define
\begin{equation}
 H_j(t)\coloneqq\int_0^t u^{j+1}(u-1)U(u)\,du,\qquad
 L_j(t)\coloneqq\operatorname{rem}_{U}\big(N H_j/t\big),
                   \qquad j=0,1 .
\end{equation}
These are polynomials. The first three proper dirty values determine the affine and quadratic multipliers uniquely, and by the relation \(R_*=NP_*\) on those three nodes they are exactly \(L_0,L_1\) after dilation. Therefore the fourth normalized dirty clock is a common root of
\[
             \frac{R_* H_0/t-P_*L_0}{U},\qquad
             \frac{R_* H_1/t-P_*L_1}{U}.
\]
The divisions are exact by the defining remainders, and the fourth clock is nonzero and distinct from the three roots of \(U\). Their degrees are at most three and four, since \(R_*,L_0\) are affine and \(L_1\) quadratic.

The replay checks the resulting degree-three and degree-four polynomials at each of the six fixed roots of \(D\) modulo 1237 and 1361. The requisite denominators \(r^2P(r)\), the cubic leading coefficient, and the small primitive denominators are all units there. Both degrees are preserved and the two polynomials are coprime at every place. Thus their characteristic-zero resultant cannot vanish at any possible real \(r\): \(D\) has unit leading coefficient, so \(r\) is integral at a place over the prime, and the resultant of the degree-bounded polynomials has a nonzero reduction. There is no reduction of the moving fourth clock itself. This contradicts its two primitive conditions.

## 4. Exactly four proper dirty predecessors are also impossible

Let \(V_4\) be the monic hull of the first four proper dirties. They have nonzero heads by the actual proper-clean column argument. If the fourth diagonal is nonzero, the same one-cut commutator on \(xV_3\mathcal P_1\) forces every on-cut input to be zero at the fourth clock. Hence \(xV_4\) passes. We treat this pass-cut branch and then the explicit fourth.

### The fourth hull passes the affine cut

Put \(p=xV_4\). Its quadratic commutator is zero at the first three live heads, hence on the principal array including the clean. At the proper clean, the nonzero actual diagonal forces \(p(r)=0\). Thus \(r\) equals one of the four preceding dirty clocks, and the other three are proper clocks different from \(r\). Let \(U\) be their normalized monic cubic. Now \(\eta\) denotes the **total** scalar coefficient at the shared clock \(r\), divided by \(r\); the same scalar argument gives the same cubic formula for \(U\), with \(\eta=1/12\) impossible. Also \(\eta=1/15\) would give \(U(0)=0\), contradicting three nonzero proper donors.

The next proper dirty is at none of the first four numeric clocks. The input \(p\) is zero through the clean and first becomes nonzero at this fifth dirty. The zero commutator makes that fifth diagonal zero. Therefore \(A p\) and \(A(xp)\) in the principal array vanish through the fifth. As in Section 3, the first and second primitives are respectively affine and quadratic times the head at all these dirty rows. At the matched clock \(r\) both primitives are zero because the proper clean row, which has no pure sixth or seventh part, also reads zero. The head at the dirty \(r\) is nonzero. Hence both multiplier polynomials have a factor \(t-1\) after dilation. The affine one is not zero: otherwise the degree-six primitive would vanish at the four dirty nodes where its derivative is also zero, as well as at the origin.

On the three off-\(r\) donors the ratio \(J(xp)/Jp\) is therefore affine. The scaled primitives of \(t(t-1)U\) and \(t^2(t-1)U\) have the common factor \(t^2(t-1)^2\). Use the cleared cubic from Section 2 to normalize them, and divide out this common factor. In the quotient by \(U\), the determinant of the second resulting primitive, the first, and \(t\) times the first is
\[
                       -\frac{(15\eta-1)(20\eta-1)}{21}.
\]
This exact identity is replayed below. Thus \(\eta=1/20\) is required. At that value \(U\) is a fixed cubic, independent of \(r\).

The exact rational head \(tP_*/R_*\), with an affine denominator, and the first primitive with affine factor proportional to \(t-1\), show that \(tD(rt)\) is an affine multiple of the first primitive at those three donors. The determinant of those same three coefficient columns modulo the fixed cubic has products 476 and 284 at the two split primes 1237 and 1361. The cubic leading coefficient and primitive denominators are units there. This is an impossible exact zero in characteristic zero, excluding every fourth-hull pass-cut case. In particular no implicit fourth can precede an exactly-fourth-placed proper clean.

### The fourth dirty is explicit

Here use the actual grade-six inputs \(f(\mathbf c)+\mathbf w\ell(\mathbf c)\), \(f\in x\mathcal P_5\), with the literal ghosts cleared and the affine \(\ell\) chosen to cancel the first three proper dirty inputs. Their \(A\)-images vanish through the fourth. Thus the first-four divided-difference calculation in the [fixed-head cubic proof](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-missing-mask-complete/README.md#1-an-explicit-fourth-row-gives-proportional-divided-differences) applies, now using the actual nonzero rational head values in the denominators. It uses no assumption on a polynomial interpolation of the head for that calculation.

Let \(d=z_4/r\ne0\). In the variable \(t=x/z_4\), the first-four proper hull is proportional to \((t-1)W(t)\), where
\[
 W(t)=(7-\sigma)(6-\sigma)(5-\sigma)t^3
      -12(6-\sigma)(5-\sigma)t^2+36(5-\sigma)t-24 .
\]
The same calculation pays \(\sigma\ne0,1,2,3,5,6,7\). At \(\sigma=4\) the cubic is \(6(t-2)(t^2-2t+2)\), so it cannot have the three distinct real proper donor roots. Thus all denominators in the normalized four-node moments \((2)_j/(2-\sigma)_j\), \(j\le6\), are nonzero. These moments come from the actual masses proportional to \(t_i/(\mathbf w_i[(t-1)W]'(t_i))\) at those first four nodes \(t_i\).

Using \(\mathbf w_iR(z_4t_i)=z_4t_iP(z_4t_i)\), multiplying the masses by \(P(z_4t_i)\) leaves weights proportional to \(R(z_4t_i)/[(t-1)W]'(t_i)\). Those weights annihilate \(1,t\) by the four-node barycentric identity, since \(R\) is affine. Therefore two exact moment equations are
\[
                 \mathcal M(P(rd\,t))=\mathcal M(tP(rd\,t))=0 .
\]
Independently, the proper clean integrates the scalar \(u(u-1)(u-d)d^3 W(u/d)\) in the variable \(u=x/r\). This degree-six polynomial vanishes at every accessible retained input, including the clean diagonal, whether or not \(r\) is also a dirty clock. Therefore
\[
                        \int_0^1u(u-1)(u-d)d^3 W(u/d)\,du=0 .
\]
After clearing the paid denominators (and reducing modulo \(D(r)\)), these three polynomial equations have \(d\)-degrees \(5,5,4\). The two exact resultants in \(d\) involving the first equation have \(\sigma\)-degrees 25 and 20. The first has the exact factor \(\sigma^5(\sigma-3)(\sigma-4)^2(\sigma-5)^3(\sigma-6)^4\), and the second has \((\sigma-5)^3(\sigma-6)^2\), all excluded factors. Removing them leaves degrees 10 and 15. Those quotient degrees are preserved and the two polys are coprime at every fixed split root over 1237 and 1361. The same integral-specialization argument as in Section 3 proves the impossibility in characteristic zero.

Thus the proper clean has at least five actual proper dirty predecessors in the stated singleton chart.

## Replay

The exact fast and direct paths check both primitive conditions and the scalar moment resultants by independent exact paths. No new standalone Lean theorem or unrestricted stage lower bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
