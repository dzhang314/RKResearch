# A ground-field test of all regular p7 four-label residues

## Result

The raw gcd is \( (\gamma-2)^4 \). Every factor is excluded by the already-earned pair-versus-third guard, so the saturated gcd is 1. Thus no actual late four-label configuration exists in this normalized rank-two chart. The unrestricted real DIRK14 interval remains 20–21. This is a written proof with an exact arithmetic replay, not a Lean certificate.

## Scope and exact role propagation

Use the proved first four proper weighted reflected labels \(a,b,c,e\) in the late real width-twenty DIRK14 rank-two chart, and the all-places projective ingress at 7. Work after reduction at one such place. The reflected hull is
\[
              1-2Y^7+\theta(1-Y)^6 .
\]
The parameter is a unit. The seven reflected labels have distinct reductions. In particular the actual \(h=c\) is a unit, and \(r=a/h,\ s=b/h,\ x=e/h\) are distinct from one another and from 1. The first two, allowed in either order, satisfy
\[
 r+s=\gamma,\quad rs=V=\gamma^2/(6-\gamma),\qquad
 x=\frac{2(2\gamma-3)(9-7\gamma)}{3(5\gamma-6)(2-\gamma)} .
\]
The ingress pays all three denominators. This calculation does not restrict the residue of \(\theta\) to the prime field. It includes the residue \(\theta=-1\), and may not discard a role with \(e=0\) in residue.

Use \(B=h^7,\ U=h^6\). Both are units. Neither \(B=1\) nor \(B=1/2\) is possible. Frobenius would then give \(h=1\) or \(h=1/2\), respectively. At the first value the reflected hull equals \(-1\); at the second value its first two terms cancel but its final term is nonzero since \(\theta\) is a unit. These are tests of actual roots, not deductions from discarding guard-zero residues.

## Two ground necessary polynomials

For \(T=r,s,x\), cross-multiply the actual hull identities at \(h,hT\), then multiply by \((1-h)(1-hT)\). This is a necessary equation also when a multiplying factor vanishes. In the expanded equation divide by \(h(T-1)\), both units. It gives
\[
 (T-1)^6\bigl[U+B-2B^2+2B(B-1)T\bigr]+(1-B)(1-2B)=0.
\]
For each of the three \(Y_T=1/(T-1)\), this is equivalently
\[
 Y_T^7=\mathcal A\,Y_T+\beta,\qquad
 \mathcal A=\frac{B-U}{(1-B)(1-2B)},\qquad
 \beta=\frac{2B}{1-2B}.
\]
In particular none of the divisions uses the separate characteristic-zero head-ratio normalization factors.

Take pair differences. Since \((Y_i-Y_j)^7=\mathcal A(Y_i-Y_j)\) and all three are distinct, \(\kappa=(Y_x-Y_r)/(Y_s-Y_r)\) satisfies \(\kappa^7=\kappa\) and \(\kappa\ne0,1\). Thus \(\kappa\in\{2,3,4,5,6\}\subset\mathbb F_7\). Interchanging \(r,s\) changes \(\kappa\) to \(1-\kappa\); the symmetric product \(\kappa(1-\kappa)\) has exactly the three possible values \(1,2,5\). Direct pair differences yield
\[
 \mu=\kappa(1-\kappa)
 =-\frac{(x^2-\gamma x+V)(1-\gamma+V)}
         {(x-1)^2(\gamma^2-4V)}.
\]
All these denominators are units by distinctness. This construction exhausts both unordered orientations even when \(r,s\) are conjugate over the residue field of \(\gamma\).

Independently the first two of the same Frobenius equations give
\[
 \eta=1-\gamma+V,\quad \delta=\gamma^2-4V,\quad
 \mathcal A=(\delta/\eta^2)^3,\quad S=(\gamma-2)/\eta,\quad
 \beta=(S^7-\mathcal A S)/2 .
\]
Indeed \(S=Y_r+Y_s\) and \(\mathcal A=(Y_s-Y_r)^6\). These are rational expressions over the single ground parameter. The actual \(\beta+1=(1-2B)^{-1}\ne0\), so
\[
             B=\frac{\beta}{2(1+\beta)},\qquad
             U=B-\mathcal A(1-B)(1-2B),\qquad B^6=U^7 .
\]
The last equality compares \(h^{42}\) with itself. It is necessary without computing \(h\) or extending the field.

For exact coefficient bounds, write \(d=6-\gamma\), \(n_\eta=d(1-\gamma)+\gamma^2\), \(n_\delta=d\gamma^2-4\gamma^2\), and \(x=x_n/x_d\) with its displayed numerator and denominator. If \(R_n=d x_n^2-d\gamma x_n x_d+\gamma^2 x_d^2\), then the cross numerator and denominator are \(-R_n n_\eta\) and \((x_n-x_d)^2d n_\delta\). Each has degree at most eight, giving a degree-at-most-24 product of the three cross equations. Also \(\mathcal A=A_n/n_\eta^6\) with \(A_n=(d n_\delta)^3\), and \(\beta=\beta_n/\beta_d\) with \(\beta_d=n_\eta^7\) and \(\beta_n=((d(\gamma-2))^7-A_n d(\gamma-2))/2\). Hence the chosen \(B_n,B_d\) have degrees at most 14. Put \(U_n=B_nB_d n_\eta^6-A_n(B_d-B_n)(B_d-2B_n)\), degree at most 40, so \(U=U_n/(B_d^2n_\eta^6)\). Clearing compatibility and canceling the already-earned power \(B_d^6\) gives
\[
           B_n^6 B_d^8 n_\eta^{42}-U_n^7=0,
\]
degree at most 280. The code independently forms the seventh powers by Frobenius coefficient dilation and verifies the alternative cleared formula for \(U_n\).

## Exact guard saturation and replay

Every candidate is a root of the unsaturated gcd of the two ground polynomials. The script records that entire gcd before taking any factor out. The guard polynomials are \(d,\gamma,n_\eta,n_\delta,x_d,x_n-x_d,R_n\) from the ingress and distinctness, and \(B_d,B_n,B_d-B_n,B_d-2B_n,U_n\) from the earned unit and noncollision statements for \(B,U\). Each is nonzero at any compatible parameter. In particular none of the numerator terms whose vanishing encodes a possible \(e=0\) is treated as a guard. Repeated exact gcd divisions remove only support on these guards. The product of removed factors with multiplicity is verified both by exact reconstruction and by the independent power-saturation identity \(\gcd(g,K^{\deg g})\), where \(g\) is the raw gcd and \(K\) the product of guards. Each gcd has a verified monic Bézout identity and exact common divisibility. No equal-degree factor split, extension field, sign test, root scan, retries, or other prime are part of this gate.

The replay records all four exact divisions by the same nonvanishing guard factor and the final unit. The unsaturated gcd and removal ledger are preserved in the expected output.

~~~sh
set -euo pipefail
sha256sum -c SHA256SUMS
python3 -B ../../tools/verify-inputs-v1.py . >/dev/null
(ulimit -v 262144; exec timeout --signal=TERM --kill-after=1s 11s python3 -I -B screen.py ..) | diff -u replay.expected.txt -
~~~

Python standard library, ground \(\mathbb F_7\) only, at most 24 saturation removals; the explicit input polynomials are cap 24 and 280.
