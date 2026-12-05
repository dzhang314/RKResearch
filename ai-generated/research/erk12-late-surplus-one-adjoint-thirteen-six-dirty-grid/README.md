# Six dirty clocks with a fixed mixed recipient: all thirteen abscissae lie in a finite algebraic set

**Theorem.** In the real nineteen-stage [thirteen-clock minimal-donor chart](../erk12-late-surplus-one-adjoint-thirteen-clock-mixed-recipients/README.md), suppose six distinct numerical clocks carry a nonzero forward quadratic defect and one mixed recipient is fixed. In physical forward coordinates, let \(t\) be the minimal interior donor, write \(\tau=1-u/2\) for the reflected half clock, and let \(v\) be the nonfixed mixed recipient. Then:

* The fixed mixed recipient is the origin. The first positive clean fixed clock is \(t\). The first and second distinct nonzero clean clocks are \(\tau\), then \(v\).
* The sixth dirty clock \(e\) (beyond the three Gauss labels of \(t\) and the two mixed recipients) occurs among the first three distinct dirty clocks.
* For each of the 25 choices of \((t,u)\), \(v\) satisfies the explicit quadratic (2) below. Once \(v\) and the roles and order of those first three dirty clocks are fixed, \(e\) satisfies a **nonzero** polynomial of degree at most five (at most three if third). The other eleven abscissae are the fixed seven, the three Gauss labels and \(\tau\).

Thus all the possible sets of thirteen abscissae on this subchart form a finite set. This does not prove any such tableau exists, make its coefficients finite, or exclude nineteen stages.

## First remove the cases where the known half clock is dirty

Let \(a\) denote the fixed mixed recipient. The [preceding theorem](../erk12-late-surplus-one-adjoint-thirteen-five-dirty-variable/README.md) proves that the cross product of the two moment rows
\[
 \int_0^t x^j(x-a)(x-v)P(x)\,dx=0,\qquad j=0,1
\]
gives the nonzero quadratic-or-lower dirty amplitude polynomial up to a common scale for every admissible real \(v\); its rank proof uses no five-dirty assumption. Of the three clock labels outside the fixed seven and the Gauss triple, two are nonzero clean labels (one is \(v\)), and just one is purely dirty (\(e\)). These labels include \(\tau\).

If \(\tau=e\), the six dirty clocks are the Gauss triple, \(a,\tau,v\); both \(P\) and their actual incoming-row tests depend on the one variable \(v\). If \(\tau=v\), the amplitude direction is fixed and the only variable is \(e\). In both cases run the preceding exact first-three dirty-row determinant and the exhaustive next-event alternatives: either a first nonzero clean stage or a fourth distinct dirty clock occurs first. The replay obtains gcd one in all **41,000** first-clean and **123,000** fourth-dirty cases, combined. Its authentic upstream procedure deflates forbidden collision and dirty-amplitude factors only in characteristic zero and checks degree preservation at a good place of the degree-eight fixed number field \(K\). No modulus-only saturation or sampling of the free clock is used.

## Two clean clocks leave only the origin and the minimal donor

Now \(\tau\) is purely clean and the only two clean nonfixed clocks are \(\tau,v\). Both precede the first positive clean fixed clock \(w\). Define
\[
 I_j(y)\coloneqq\int_0^y x^jP(x)\,dx,\qquad
 K_P(y)\coloneqq P_0/2+P_1 y/3+P_2y^2/4.                              \tag{1}
\]
The first nonzero clean clock \(b\) satisfies \(K_P(b)=0\) (the actual \(C(P(\mathbf c)-\mathbf d)\) input vanishes on all its predecessors). The three moments at \(w\) use only the two prior clean nonzero labels, giving \(I_3(w)-(\tau+v)I_2(w)+\tau v I_1(w)=0\). Except when \(a=0,w=t\), these equations are incompatible for either order of \(\tau,v\). The replay checks **1,700** good-place gcds after exact deflation as above.

When \(a=0,w=t\), the second equation is identically zero. But if \(v\) were the first clean nonzero clock, then \(I_1(v)=0\) and the original two mixed moments would give \(I_2(t)=vI_1(t)\) and \(I_3(t)=vI_2(t)\). The strictly positive quartic from the preceding mixed-recipient theorem excludes these three equations over the reals. Thus \(\tau\) is first. Put \(m\coloneqq v/t,\ z\coloneqq\tau/t\). The condition \(K_P(\tau)=0\) becomes
\[
 (150z^2-240z+90)m^2+(-180z^2+300z-120)m+45z^2-80z+36=0.            \tag{2}
\]
Indeed \(P(tY)\) is proportional to the polynomial with coefficients \(15m^2-20m+6,\ -5(12m^2-15m+4),\ 5(10m^2-12m+3)\); direct integration verifies the two defining moments. In all 25 cases the quadratic leading coefficient remains nonzero at the good place. Every root is integral there.

## A third dirty predecessor determines the remaining clock up to degree five

The three first distinct dirty abscissae satisfy the original inlet determinant of the preceding theorem. If all three are taken from the Gauss triple, zero and \(v\), its numerator and (2) have gcd one in every one of **1,200** ordered triples (the first cannot be zero). Hence \(e\) is one of the first three. Regard the same numerator as a polynomial in \(e\) over \(K(v)\). Direct inspection bounds its degree by five in the first or second position, and by three in the third: an amplitude \(P(e)\) has degree at most two.

One must also prove that this polynomial is not identically zero at an exceptional quadratic root. For every one of the **1,300** choices of \((t,u)\) and ordered known companions/position, the replay finds a constant at which the inlet numerator is coprime to (2) after good-place reduction. The degree-preserving quadratic and its unit leading coefficient therefore certify that this specialization is nonzero at *every* characteristic-zero quadratic root. A single such specialization proves nonidentity as a polynomial; the true \(e\) is never assumed to equal that constant. This proves the claimed finite algebraic bound.

Run the shared verifier `python3 ../../tools/verify-inputs-v1.py .` at revision `0a2ba11be6c558fc3bb2c641fe80586041818df7`, then `python3 check.py | diff -u check.expected.txt -` with SymPy and python-flint. This is an exact arithmetic certificate and a written proof, not a native Lean result.
