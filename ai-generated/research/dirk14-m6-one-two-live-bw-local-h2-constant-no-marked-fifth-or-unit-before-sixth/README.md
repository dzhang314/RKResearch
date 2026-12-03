# Real DIRK14 M6 (1,2): neither a marked fifth nor a charged zero between fifth and sixth

**Exact scope.** Original real ordinary order-14 DIRK, width 19,
full \(E_{11}\), actual M6 double gain \(E_7\to E_8\),
\((k,z)=(1,2)\), live numerical \(q,bw\), local actual two-carrier
cubic, genuine \(f_5=4\), escaping fourth, zero signed terminal
square quotient, \(h=2\), and nonzero constant \(u=S/J\).
In the actual retained inverse bank:
1. the charged head at the proper clean label \(t\), if
   present, cannot be the fifth distinct nonzero weighted debut;
2. no charged numeric-zero raw occurs between the fifth and
   sixth distinct nonzero weighted debuts.

The two consequences use separate actual contacts. Neither
assumes an actual seventh cut or excludes any later unit.
These are necessary conditions only in this constant chart.

## 1. Reconstruct the genuine fifth with no earlier charged zero

The
[first-four atlas](../dirk14-m6-one-two-live-bw-local-h2-constant-clean-clock-head-first-four-exclusion/README.md)
pays the true first-four ratios, regular histories, canonical
degree-38 finite \(r\) eliminant with its exact removed
factors, and linear \(A\) fibres. Use its normalized first
three \(1,r,s\) (units of first weighted inverse clock)
and its actual fourth \(w\). Let \(Z=1-t\), \(A\) the original
first inverse clock divided by \(Z\), \(f\) the monic quintic
proportional to \(D/(x-t)\), and
\(\rho(x)=\Phi(1) f(1-ZAx)/f(1-ZA)\).
The higher clean chronology guarantees the ordinarily live
nonzero inverse raws through fifth are all regular:
\(t\)'s clean class is excluded through six, literal origin
clean is last, and no other proper clean exists. Signed
same-clock copies of a regular class keep this exact ratio.
The
[fourth-to-fifth unit theorem](../dirk14-m6-one-two-live-bw-local-h2-constant-no-unit-between-fourth-fifth/README.md)
and its early predecessor exclude every charged zero
prior to the fifth. Hence the true E5 formula in the
[actual fifth comparison](../dirk14-m6-one-two-live-bw-local-h2-constant-new-seventh-later-unit-exclusion/README.md)
§2 applies here **without** its new-seventh or cut assumptions;
it uses only the genuine fourth, fifth, and those prior
prefix properties and actual degrees.

To keep the two finite options explicit, put
\(p_4=x(x-1)(x-r)(x-s)\), \(p_5=(x-w)p_4\).
The actual normalized \(W_4,V_0,V_1\) are
\[
 W_4=\Phi+k_4 p_4,\quad k_4=(\rho(w)-\Phi(w))/p_4(w),
 \qquad V_0=x-\ell+k_4(\ell-s),
\]
and \(V_1\) is the cubic fit of \(I p_5/\rho\) on the four
actual weighted labels. The actual E5 vanishes at the
real fifth \(v\):
\[
 E_5=p_5[IW_4-\rho V_0]+(\rho-W_4)[Ip_5-\rho V_1].
\]
If \(v=1/A\), this was the charged \(t\)-head. Evaluation
of the original E5 and its genuine denominators at that
one fixed-marker value is nonzero/unit on the entire
earlier residue and fourth cover, excluding that placement.

For the general fifth the **true** earlier contacts give
an exact degree-five cofactor: all the first four
distinct weighted labels are zeros of \(I W_4-\rho V_0\),
\(\rho-W_4\), \(I p_5-\rho V_1\), and \(p_5\).
The original E5 has degree at most 13 for quintic \(\rho\).
Divide by the square of the monic four-clock hull, which
does not vanish at the actual new fifth. The remaining
degree is at most five. Its leading coefficient is a unit
on every finite fourth fibre; this pays a true monic degree-five
cover of the actual fifth, rather than a low-degree
approximation.

## 2. The independently paid degree-six zero-row condition

Suppose a charged numeric-zero raw occurs after the fifth
and before the sixth distinct weighted nonzero label.
At the five measured proper weighted clocks and through
that actual zero, the input \(\beta p_6\),
\(p_6=(x-v)p_5\), is zero (all prior nonzero weighted
raws occur at these five labels). The real degree-six
error is \(\mathcal R P_4\) after the actual cubic
compensation: the original degree-six discrepancy is in
terminal-zero \(M_7^0=U_r+qP_4\) and its correction
adds only \(\pi Nd\). Here \(\pi q\) is a constant
multiple of the actual charge, not an assumed affine
refund. The nonzero charge at the zero raw and
\(Ip_6(0)=0\) make the constant term of this quartic
error zero. Therefore \(Ip_6/(x\rho)\) must be the
values of a single cubic at all five actual measured
weighted clocks.

Let \(L_v(x)\) be its interpolation through the first
four, using
\([I(xp_5)(x)-vI p_5(x)]/[x\rho(x)]\) there.
Its coefficients are affine in \(v\).
At the actual fifth, this requires
\[
          I(xp_5)(v)-v I p_5(v)-v\rho(v)L_v(v)=0 .
\]
As a polynomial in \(v\) this vanishes at 0 by anchored
primitives and at each of the earlier four by the
definition of interpolation. Exact division by \(p_5(v)\)
leaves a polynomial of degree at most five and
removes nothing at the actual distinct fifth.

The 5581/202751 arithmetic checks the complete earlier
degree-38 and fourth degree-five covers, actual full
leading coefficients, and the genuine divisors on
those covers. The last pure-zero polynomial is a unit
in every full monic fifth algebra; it has degree five
with unit lead and no actual E5 root. Hence neither
the genuine fifth at \(t\) nor the later charged-zero
opening can occur. Direct mode uses independent
coefficient-wise interpolation and the entire
degree-38 quotient through nested quintics, with
multiplication-inverse checks. Standard uses a
factored earlier base and finite-field polynomial
arithmetic in the full actual fourth/fifth algebras.
Both include all guard and multiplicity placements.
No Lean or bound change.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
