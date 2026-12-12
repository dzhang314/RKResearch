# One repeated-good degree-eleven residue factor: septic type only

This small check applies only to the real
DIRK14 width-20 earlier-ghost, all-live, first-weighted-fourth chart
of the [verified repeated-good split](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-s1-split/RECEIPT.md).
That split finds no singleton role anywhere on the degree-120
square-free multiplicity-six layer \(H\). It keeps both repeated-good
linear factors and the separate zero-clock \(C^{12}\) factor.
No piece, including a proved prime-field case from other work, is
removed here.

The goal is to learn the Frobenius cycle type over the smallest
nonlinear repeated-good parameter field, before choosing a method
for the actual multi-role obstruction. We select and inspect just
one degree-11 parameter factor; there is no role-level test.

## Isolate and retain

In \(\mathbb F_{19}[T]\), compute \(T^{19^{11}}\) modulo \(H\)
by eleven modular Frobenius steps. Use the first step as well
as the last to isolate
\begin{equation}
 f_{11}\coloneqq
 \frac{\gcd(H,T^{19^{11}}-T)}{\gcd(H,T^{19}-T)} .
\end{equation}
The denominator is exactly the degree-two product of the two
linear factors. We use neither as an exclusion. The computed
quotient must be monic of degree 11 and divide \(H\) exactly.
In its own modulus independently check
\(T^{19^{11}}=T\) and \(\gcd(f_{11},T^{19}-T)=1\).
Since 11 is prime, these checks prove irreducibility, not
merely that \(f_{11}\) has no linear factor.

Put \(H_{\rm other}=H/f_{11}\). Check that both linear factors
still divide \(H_{\rm other}\) and that the selected factor is
coprime to it. Output the ascending coefficient arrays and SHA-256
for \(f_{11}\), \(H_{\rm other}\), the complete untested complement
\(C^{12}H_{\rm other}^6\) of degree \(666\), and the full unchanged
retained polynomial \(C^{12}H^6\) of degree \(732\).
Verify that multiplication by \(f_{11}^6\) restores this last
polynomial and that the unchanged degree-4788 simple-good factor
restores the pinned reduced norm after monic normalization.
The selection is only for inspecting a degree-66 mass. It does
not reduce the retained mass. The degree-12 and degree-95
parameter factors stay unsplit.

## Cycle type, without a splitting field

Construct only \(k=\mathbb F_{19}[T]/(f_{11})\), not an extension
to split the hull. For its parameter generator \(t\), form
\[
       W_t(X)=[J_7(X)+tJ_6(X)]/6435
\]
from the exact integer Jacobi generator. It must be monic of
degree seven, with nonzero constant and no repeated factor.
Factor this one septic over \(k\), check exact recombination,
monicity, pairwise coprimality and that each factor occurs once.
For each factor \(v\) of degree \(d\), independently check
\(X^{|k|^d}=X\) modulo \(v\), and coprimality with
\(X^{|k|^j}-X\) for every proper divisor \(j\) of \(d\).
This verifies irreducibility. Check the whole septic separately:
its gcd with \(X^{|k|^j}-X\) has degree equal to the sum of
the verified factor degrees dividing \(j\), for \(1\le j\le7\).
Output the exact monic septic, sorted complete factors and
their coefficient hashes in the fixed degree-11 parameter basis.
All roots of \(f_{11}\) are conjugate over \(\mathbb F_{19}\),
and therefore give the same cycle type; no ordered-real or
characteristic-zero Galois transport is needed.

A factor of degree \(d\) produces a \(d\)-cycle of the hull's
Frobenius action on geometric roots. The separate formal role
budget proved in the split's follow-on says the total
orbit-weighted vanishing order is six at this parameter on
the good grid. A 7-cycle forces every role period to be a
multiple of seven. A 5-cycle forces every role period to be
a multiple of five, since only two labels lie outside it and
a role has four selected labels with only a two-element
unordered pair. Thus neither cycle type is compatible with the
pinned exact multiplicity six. An observed incompatible type
is a **consistency diagnostic**, not a mathematical license to
drop a factor. The script flushes the complete complement and
septic transcript before stopping on any such type. It never
constructs the role permutation, the roots in a larger field,
or the role equations. The existence of a compatible type
does not prove any coefficient lift or imply an exclusion.

## Resource cap

One proposed process capped at **12 seconds**. Outside the
certified worst-case degree-5520 ground reconstruction,
the only parameter modulus used for discovery has degree 120,
followed by one degree-11 parameter field. The independent
septic certificates use at most fourteen modular Frobenius
powers of polynomials of degree at most seven, each with
a 47-bit exponent. Only the one septic is factored. There
is no hull splitting extension, arithmetic over another
parameter factor, role enumeration, derivative of a role
norm, diagonal rank, guard test, or fifth companion in this
entry point. The [exact receipt](RECEIPT.md) records the single
successful authorized pass.

~~~sh
sha256sum -c SHA256SUMS
bash preflight11.sh
~~~
