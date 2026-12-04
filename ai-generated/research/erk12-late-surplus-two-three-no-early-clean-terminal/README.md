# The first four nonzero clean stages cannot have abscissa one

**Theorem.** In the real nineteen-stage aligned, late-surplus, full-spread \((2,3)\) case defined below,
\[
               c_5\ne1,\qquad c_7\ne1,\qquad c_9\ne1,\qquad c_{10}\ne1.
\]
These are the first four nonzero *clean* stages in physical order, not the first four stages with a nonzero coefficient or the four smallest abscissae. If 1 is also a nonterminal clean label, there must be an early representative at physical 11 or 12. This does not exclude such a representative, or a matched later copy at 18. It is not an unrestricted stage lower bound.

## Which tableau hypotheses are used?

1. The tableau is real, strictly lower triangular, has 19 stages, satisfies the ordinary rooted-tree order conditions through order 12, and has the **additional row identity** \(\mathbf b^\top A=\mathbf b^\top(I-C)\), where \(C=\operatorname{diag}(A\mathbf1)\). The row identity is a case assumption, not an identity of arbitrary order-12 explicit methods.
2. Write \(E_m\) for the span of numerical Butcher weight vectors through grade \(m\) (grade is one less than tree order) and \(F_m\) for the numerical values of formal inputs through that grade with zero scalar polynomial model. The chart has \(\dim F_5=5,\ \dim F_6=7,\ F_6=F_5+CF_5\). By the [late-surplus rank theorem](../erk12-nineteen-aligned-five-seven-full-spread-late-surplus/README.md), the successive adjoint ranks at grades \(2,3,4,5\) are \(1,2,3,5\), with \(W=L_5=\operatorname{Ann}(E_6)\). Choose the single-escape branch \(\dim(W+WC)=6\). If \(U,K\) are the largest clock-invariant subspaces of \(F_6,W\), respectively, choose \(\dim(F_6/U)=2,\ \dim(W/K)=3\). Both allowed values 15 and 16 of \(\dim E_7\) are included. No sign of an output weight, monotone ordering of the abscissae, or extra zero in \(A\) is postulated.
3. The [original physical inlet](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md) in this case has nonzero scale \(t=c_3\), normalized parameters \(z=c_6/t,\ r=c_8/t,\ x=c_{10}/t\), and early clean abscissae \(0,2t,zt,rt,xt\) at indices \(1,5,7,9,10\). Here \(0,1,2,z,r,x\) are distinct, the calibrated forward marker \(Q(X)=X-\xi\) has nonzero original slope, and the original fits satisfy \(D(r)D(x)M_r E(x)\ne0\). The [formal-root exclusion](../erk12-late-surplus-two-three-formal-root-exclusion/README.md) leaves the irreducible inlet relation \(M_{135}(z,r)=0\). The other original equations used here are \(f_r(z,r,t)=R_3(z,r,t)=0\) and \(A_2(z,r,x)=Z_q(z,r,t,x)=0\). These inlet equations and guards were derived on this rank chart; they are not asserted for arbitrary RK tableaux. The old replay with “two-five” in its path is used solely to construct the polynomials from their fixed formulas. No rank hypothesis from that different case is imported.
4. The [coprimality theorem](../erk12-late-surplus-two-three-coprimality/README.md) gives \(\gcd(F,Q)=1\) for \(F(X)=X D_5(X)\), where \(D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1\). The [rigid census](../erk12-late-surplus-two-three-rigid-final-seven/README.md) then gives seven distinct clean labels through 12 and four later labels, all with nonzero reflected abscissa. The [two-clock filter](../erk12-late-surplus-two-three-two-clock-pole-filter/README.md) imposes two equations on the *same actual* normalized abscissa \(y=c_{11}/t\): the original quadratic charge \(\Upsilon(y)=0\), and the Hermite moment equation \(\mathcal D(y)=0\) of degree at most six. Thus once an original inlet is recovered, a coprime pair excludes it without setting \(c_{12}\) or a free tableau entry.

## Four univariate eliminations

The goal is to test the four physical equalities individually. Write \(H_n\) for the primitive irreducible factor of degree \(n\) *in its own displayed row*, not for a common polynomial across rows. All eliminations are over the integers.

* **\(2t=1\) or \(zt=1\).** In \(\operatorname{Res}_r(f_r,R_3)\) remove the content and \(z^{29}(z-2)^{17}\). The pure \(z\)-factors are \(z-3,3z-5,9z^2-46z+60\). The first two are [previously excluded exactly](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md) and the third has negative discriminant. The other three factors \(N_n(z,t)\) have \(z\)-degrees \(n=3,26,81\). At \(t=1/2\) they yield irreducible \(z\)-factors of those three degrees. At \(z=1/t\), clear the denominators by \(t^n\): the nonzero-scale \(t\)-factors have degrees \(6,30,120\), respectively (the powers of \(t\) removed are \(0,2,7\)). In each triple the first two fields fail the original \(r\)-equations; the third fails the two equations at \(y\).
* **\(rt=1\).** Substitute \(r=1/t\) in \(f_r,R_3\) and clear the minimal univariate denominators separately. Their \(z\)-resultant has factors
  \[
  t^{40}(2t-1)^3(4t-1)^6(5t-2)^{10}(20t^2-14t+3)^6 H_7^2H_{52}H_{162}
  \]
  up to a nonzero integer constant. \(t=0\) is not a scale and \(t=1/2\) would give \(r=2\). At \(t=1/4\) the original two \(z\)-equations have gcd \(z-3\); at \(t=2/5\) they have gcd \(z\). The quadratic factor has negative discriminant. The degree-7 and degree-52 fields fail the original \(z\)-conditions. The degree-162 field fails the two equations at \(y\).
* **\(xt=1\).** Substitute \(x=1/t\), writing \(X_A=t^2 A_2(z,r,1/t)\) and \(X_B=t^3 Z_q(z,r,t,1/t)\). Take the three \(r\)-resultants for pairs of \(f_r,X_A,X_B\). After pure factors have been excluded, these require \(A_{30}=D_{38}=0\), and either \(B_3=0\) or \(B_{16}=0\). Their \((z,t)\)-bidegrees are \((30,26),(38,37),(3,5),(16,28)\). The excluded pure factors are among \(z,z-2,z-3,3z-5,9z^2-46z+60\).
  \[
  \begin{array}{c|l}
    &\operatorname{Res}_z(A_{30},B_n)\text{, up to content}\\\hline
  n=3 & H_{10}H_{24}H_{150}\\
  n=16 & t^{13}(2t-1)^{11}(5t-2)^3 H_{20}^3 H_{35}H_{208}H_{708}.
  \end{array}
  \]
  The proper scale \(t=1/2\) would give \(x=2\); \(t=2/5\) requires \(z=0\) by the characteristic-zero gcd of all three mixed equations. \(H_{10}\) has no real roots. \(H_{24},H_{35}\) admit no original \(r\), and \(H_{150},H_{20},H_{708}\) admit no \(z\). The remaining \(H_{208}\) fails the two equations at \(y\), as shown explicitly below.

**Why the finite-field checks prove characteristic-zero exclusions.** The replay factors each indicated primitive integer polynomial, multiplies all factors back with their multiplicities and compares with the exact resultant. For each irreducible field it chooses one simple place at 101 on the *base number field*; the defining polynomial retains full degree. Extend that valuation to any proposed solution. Whenever another not-yet-integral coordinate must be reduced, one of its original polynomial equations has its full leading degree with unit leading coefficient at that place. Its root is therefore integral. Every admissible residue of that coordinate must be a common zero of the reduced equations. A constant gcd leaves none; the surviving common gcds used for further reconstruction are linear. The stage-11 quadratic retains degree two wherever the Hermite test is used, so that \(y\) too is integral. All divisors in reconstructing the slope, marker and original rows are checked to be units before the final gcd is used. One good place is enough to disprove existence over the full field and all its real conjugates; no tableau coefficient is presumed rational or rounded. The simple residue degrees and failure point for each full field are printed in [the replay transcript](check.expected.txt).

## Two short certificates for \(xt=1\)

In ascending powers, [special-fields.json](special-fields.json) gives the full integer coefficient lists for \(H_{10}\) and \(H_{208}\), independently checked against the exact resultants in the full replay. For \(H_{10}\) a signed Sturm sequence has signs at the endpoints of **\((-\infty,+\infty)\)** given by
\[
  (+,-,+,-,-,-,+,-,-,-,-),\qquad
  (+,+,+,+,-,+,+,+,-,+,-).
\]
There are five sign variations at each end. Thus the entire real line, not just a bounded search window, has zero roots.

For \(H_{208}\), at 101 take its simple root \(t=56\). The three mixed \(z\)-polynomials keep degrees \(30,16,38\) and have gcd \(z+68\), forcing \(z=33\). With \(x=1/t=92\), the *original* \(r\)-equations \(f_r,R_3,A_2,Z_q\) keep degrees \(4,18,4,3\) and have gcd \(r+51\), forcing \(r=50\). The calibrated pole is \(\xi=63\). The actual remaining two equations in \(y\), without any specialization of \(c_{12}\), are
\[
 \Upsilon=1+52y+37y^2,\qquad
 \mathcal D=11+40y+59y^2+38y^3+16y^4+69y^5+17y^6
 \qquad\bmod 101.
\]
Their gcd is one. Full degree of the first polynomial also rules out a lift in which \(y\) has negative valuation.

**Replay.** With python-flint and SymPy installed, run `PYTHONDONTWRITEBYTECODE=1 python3 check.py` to reconstruct and refactor every elimination and compare with `check.expected.txt`. Use `python3 check.py --special` for the rational fibres, Sturm certificate and the degree-208 simple-place obstruction alone. The short mode reconstructs the original small equations and all three mixed \(z\)-equations, but deliberately does not refactor the degree-1038 resultant to relink the two supplied integer coefficient lists. On the reference machine the full cold replay took 171.120 seconds and the short replay 2.662 seconds. This is a separate four-position theorem, not a replay of the general pole-residue sieve.
