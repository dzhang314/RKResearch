# Calibrating the moment pencil with the original scale marker

**Theorem.** In the remaining real nineteen-stage full-spread one-adjoint-escape ERK12 chart with head lengths \((2,3)\), the [24 possible projective reductions](../erk12-late-surplus-two-three-chow-clock-pencil/README.md) of \(z=c_6/c_3\) over 65,537 reduce to **16**. If all four inlet clocks are integral, \(\bar z\) is one of ten **prime-field** values, not just an element of the quadratic residue extension. If \(z\) is integral but \(t=c_3\) has a pole, six values remain. Only \(0\) occurs on both lists. The last projective possibility is \(z=\infty\). No class is asserted to lift, and the unrestricted stage bounds do not change.

## A second expression for the same measured quantity

The previous pencil used \(M_r=-B_*(r)/D(r)\). Although the physical denominator is nonzero, its reduction can vanish together with the numerator. To obtain a polynomial that still says something at such a residue, use the independently measured **original** scale equation at \(r=c_8/c_3\). With the [earlier inlet notation](../erk12-late-surplus-two-three-finite-inlet/README.md), set
\[
 S_0\coloneqq z^2P(z-2),\qquad
 L(Y)\coloneqq S_0D_5(2t)+(Y-2)\{8D_5(zt)-z^2P D_5(2t)\}.              \tag{1}
\]
The measured identity is \(rD(r)D_5(tr)S_0=(3/2)(JE)(r)L(r)\). Since \((JE)(r)=B_*(r)-5D(r)B_r(r)\), cancel the original nonzero \(D(r)\), obtaining
\[
              2rS_0D_5(tr)+3\{M_r+5B_r(r)\}L(r)=0.                     \tag{2}
\]
In particular this is **not** a prescription to divide by \(L(r)\). Introduce the polynomial pair
\[
 d\coloneqq3L(r),\qquad
 n\coloneqq-2S_0D_5(tr)-15\frac{B_r(r)}{r}L(r).                          \tag{3}
\]
The displayed quotient is polynomial; \(r n = M_r d\). Thus the pair gives a second homogeneous representation of the same physical value. Even a specialization with \(d=n=0\) remains included in the resulting polynomial identities.

Let \(k=(r-2)(r-z)\) and \(V=1+(r-1)(2z+1-3r)\). Using the genuine definitions \(C_*=K(r)^2/(2M_r)\) and \(\tau=K(r)\{V-5(r-1)C_*\}/M_r\), equation (2) implies
\[
 W\coloneqq2n^2,\qquad W C_*=r k^2dn,\qquad
 W\tau=2kVdn-5r(r-1)k^3d^2.                                             \tag{4}
\]
The right sides are polynomials. In the [twisted-cubic pencil](../erk12-late-surplus-two-three-chow-clock-pencil/README.md), take the two polynomials \(J\{-WKK'-5(WC_*)E_r+5(W\tau)B_r\}\) and \(JE\), substituting the right sides of (4). The four reflected moments of the genuine scalar model still satisfy the same cubic-line incidence. If \(W=0\), all three quantities in (4) vanish on the characteristic-zero tableau, and the determinant is still zero.

In the six alternating minors the variable part of the gcd is exactly \(t(r-2)^2(z-2)^2(z-r)^2\). All its factors are nonzero on the original clock guards. After this cancellation and integer-content normalization, the new determinant has multidegrees \((30,21,48)\) in \((z,r,t)\), with 21,037 terms. Its residue at the simple 1009 generic-inlet probe is 576. No factor depending on a possibly vanishing measured marker has been discarded. The two pencil equations should **not** be interpreted as independent on the open characteristic-zero curve. Their value is that the two polynomial representations impose different useful conditions at its boundary.

## A scale pole forces two low coefficients to disappear

The original coefficient numerators \(U_2,\ldots,U_6\) are independent of \(t\). At an integral \(z\), the [projective inlet proof](../erk12-late-surplus-two-three-projective-inlet-reduction/README.md) and the first pencil show both \(r,x\) are integral. If \(t\) has a pole, the highest-scale coefficient of the first raw moment minor \(q_0\) forces \(\bar U_2=0\): it is \(97{,}574{,}400\,U_2^2\). To identify the next compulsory coefficient, use the other end of the same moment system:
\[
                        -3q_0+14q_1-84q_2=0.                             \tag{5}
\]
The \(t^8,t^7\) terms cancel. The coefficient at \(t^6\) is \(1{,}742{,}400\,U_2U_4-1{,}633{,}500\,U_3^2\). Both square coefficients are nonzero modulo 65,537. Homogenizing (5) in \(t\) therefore gives \(\bar U_3=0\) at the same pole. No assumption that the original shape numerators stay primitive modulo this prime is needed.

## Test the remaining original fibres

For the affine case use both moment-pencil equations and the original projected clock equations \(M_{135},N,f_r,R_3\). Exact gcds on every one of the prior 251 integral-image base values leave the ten linear factors \(z+a\) with
```
a = 0, 6308, 13136, 15236, 22143, 24772, 40760, 52399, 65535, 65536.
```
This excludes the previous \(z=3,5/3\) and the entire remaining irreducible affine quadratic orbit, independently of the tenth clock. At a \(t\)-pole use the highest coefficients of the original two-clock equations, both pencils, and the two newly required zero shape coefficients in the **same** finite \((r,x)\) fibre. The six surviving base points are the roots of
\[
              z(z-4)(z^2+41326z+2004)(z^2+57699z+5998)
                 \quad\text{over }\mathbb F_{65537}.                     \tag{6}
\]
The two quadratic factors are irreducible. The overlap with the affine list is exactly zero. All residue gcds are over the full corresponding fields with splitting at nonunit pivots. The restrictions apply to every place above this prime, not just degree-one valuations; they are not a characteristic-zero exclusion.

Run `python3 check.py` with SymPy and python-flint. The script rebuilds both polynomial tests over the integers and reuses the pinned projective-image reconstruction. It is an exact arithmetic proof, not a native Lean theorem.
