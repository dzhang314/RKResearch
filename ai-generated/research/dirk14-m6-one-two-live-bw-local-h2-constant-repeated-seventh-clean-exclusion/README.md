# Real DIRK14 M6 (1,2): sixth-to-seventh repeated proper clean is impossible

**Exact scope.** Original real ordinary DIRK order 14, width 19,
full \(E_{11}\), original M6 double gain \(E_7\to E_8\),
\((k,z)=(1,2)\), live \(q,bw\) numerical pools, actual local
two-carrier cubic, \(f_5=4\), escaping fourth, zero second signed
terminal quotient, and \(h=\deg J=2\) with nonzero constant
\(u=S/J\). The genuine \(q\)-silent ordinarily live proper clean
class \(C_t\) cannot be a **repeat** after the sixth but before
the seventh distinct nonzero weighted retained inverse debut.
This is separate from a genuine new seventh label and from a
repeat after seven nonzero labels. There is no stage bound claim.

## 1. Two actual higher reads fix the remaining pair

The [sixth-cardinal theorem](../dirk14-m6-one-two-live-bw-local-saturated-h2-constant-sixth-cardinal-exclusion/README.md)
excludes the proper clean through six. If its class repeats a
prior numeric label in the next gap, the only prior ordinarily
live class at the same numeric \(t\) is the charged head.
The [first-four head theorem](../dirk14-m6-one-two-live-bw-local-h2-constant-clean-clock-head-first-four-exclusion/README.md)
forces that charged head at \(t\) to be the **fifth or sixth**
distinct weighted nonzero debut. The two are not merged or
sorted. Let \(Z=1-t\ne0\), and write the six preceding
ordinary-live nonzero inverse numeric values in units of \(Z\)
as
\[
             A,\ rA,\ sA,\ U,\ 1,\ V
\]
as a set with the first four positions ordered exactly as
written (the last two can be \(1,V\) or \(V,1\)).
Here \(s=-r(r+1)/(r^2-4r+1)\) from the actual charged-third
relation. Put \(Q_3(y)=(y-A)(y-rA)(y-sA)\),
\(Q_4(y)=(y-1)Q_3(y)\), and
\(Q_6(y)=Q_4(y)(y^2-e y+b')\) with \(e=U+V,b'=UV\).

The true weighted inputs \(yQ_6\) and \(y^2Q_6\)
vanish through this actual physical repeat, including all
earlier zero-clock or other repeated weighted rows.
Thus their actual advances at the clean row are zero.
Use the [original higher moment bridge](../dirk14-m6-one-two-live-bw-local-h2-constant-clean-higher-lobatto-moments/README.md)
unscaled, including its nonzero degree-seven and degree-eight
defects \(\varepsilon_7,\varepsilon_8\).
The clean row is the projection of the actual \(b\cdot A C_t\)
measure there: the correction is proportional to \(\pi Nd\),
zero on this clean class, and the true pair is retained by its
earlier forward representative. Set
\(c_7=\varepsilon_7/(\beta_t Z^8)\) and
\(c_8=\varepsilon_8/(\beta_t Z^9)\);
\(J_i=\int_0^1 y^i Q_4(y)\,dy\).
In degree 8 the coefficient of degree 7 in the original
monic input is \(-Z(1+A(1+r+s)+e)\).
Thus the two real exact reads are
\[
 \begin{split}
 J_3-eJ_2+b'J_1+c_7&=0,\\
 J_4-eJ_3+b'J_2+c_8-[1+A(1+r+s)+e]c_7&=0 .
 \end{split}
\]
They give an actual two-by-two linear system for \(e,b'\).
Its determinant \(J_1(J_3+c_7)-J_2^2\)
is checked to be a unit on all complete finite earlier
fibres, so it is nonzero at every actual characteristic-zero
assignment. No real division or infinite solution was
assumed before this test. The genuine fourth \(U\) then
solves the reconstructed monic \(y^2-e y+b'\).

## 2. The fourth has its original, separately paid E4 contact

There is no charged numeric-zero raw before the fourth
by the [early inverse zero theorem](../dirk14-m6-one-two-live-bw-local-two-carrier-constant-no-early-inverse-zero/README.md).
The first three proper weighted ratios and every earlier
raw copy have the genuine regular profile, and any earlier
unweighted raw is charge-silent, as paid in the first-four
theorem. Thus the fourth has genuine E4 with \(w_4=U/A\),
\(\rho=\Phi(1) f(1-ZU)/f(1-ZA)\),
where \(\Phi=I[x(x-1)(x-r)]\) and \(f\) is the
monic fixed quintic proportional to \(D/(x-t)\).
This is the actual test of the first-four proof §3,
using the literal degree-four comparison explained also
in [the noninterposed E4 proof](../dirk14-m6-one-two-live-bw-local-saturated-affine-noninterposed-fifth-clean-exclusion/README.md)
§2, and does not require a fifth or sixth tap shape.

The earlier \(r,A\) atlas is exactly the first-four proof
§§4–5: the original two paid regular-ratio polynomials,
characteristic-zero factors \(r^{15}(r-1)^7(r-2)^5(r-\tfrac12)^5\),
normalized remaining degree 38, and true linear \(A\)
fibre transported at each place with full leading guard.
No extra \(r\) removal is done. The places 5581 and 202751
both contain the six fixed simple proper reductions;
the exact direct and standard modes rebuild every
coefficient and every \(A\) fibre. With the new unit
two-by-two fit, its monic quadratic keeps every possible
actual fourth \(U\) integral, with no choice of embedding.
The fourth denominators (the actual early hull and
regular profile units) hold at every residual quadratic
root. The genuine E4 is coprime to that quadratic in all
six fixed choices and 228 earlier residue degrees at each
place. Thus an actual fourth would reduce to an impossible
value. The two distinct fifth/sixth orderings of the head at
\(t\) yield exactly the same necessary hull and never share
a physical weight.

The standard backend uses factored finite fields, monic
quadratic tests, and genuine E4 gcd. The direct backend
uses stdlib determinant interpolation, the whole degree-38
quotient for the linear \(A\) and two-by-two Cramer fit,
and multiplication determinants in the entire nested
monic quadratic algebra for the actual undivided E4.
It does not delegate arithmetic to the standard solver.
Both verify the same finite lifts and require no Lean.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
