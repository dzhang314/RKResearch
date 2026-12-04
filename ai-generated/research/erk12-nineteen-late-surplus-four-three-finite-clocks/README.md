# The actual nonneutral late-surplus four/three inlet has only finitely many clock triples

**Theorem.** In the real ordinary order-twelve nineteen-stage aligned
full-spread \((f_5,f_6)=(5,7)\) chart with a single adjoint clock
escape, \(r=4,q=3\), the physical reflected half clock \(t\) belongs
to an explicit set of at most **420 algebraic real candidates**.
Moreover, with the unique fixed complementary cubic normalized as
monic, the ordered tuple
\[
        (t,A,B_*,T,\lambda)
\]
has at most **1,240 candidate real values** across all choices of the
fixed cubic. Here \(A,B_*\) are the first two distinct new physical
reflected score labels of the compensated row after 0, the half and
its double; \(T\ne0\) is the normalized square coupling; \(\lambda\)
is the genuine doubled-fibre read coefficient. The number 1,240 bounds
**tuples**, not methods, and all counts are upper bounds, not counts
of surviving real solutions. Neither \(t>0\) nor signed individual
positivity is needed.

By the [actual low-grade and reciprocal inlet](../erk12-nineteen-late-surplus-three-adjoint-inlet/README.md),
the forward cubic head escapes, the marker is a fixed cubic times its
complement, and the chart is nonneutral. Work now in **physical
reflected** coordinates \(x=1-c\). Among the five distinct interior
fixed roots of \(D(x)=132x^5-330x^4+300x^3-120x^2+20x-1\),
let \(u,v\) be the two proper constant failures (unordered).
Let \(\pi(x)\) be the monic product over the other three interior
roots. Thus \(\pi(0)\ne0\). The other two constant failures are
the endpoints. Degrees and root locations here refer to \(\pi\),
not to numerical stages; a stage can repeat a clock arbitrarily.
In the preceding normalized coordinates \(a=A/t,\ b=B_*/t\);
\(t,A,B_*,2t,0\) are all distinct except that no assertion on
the relative order of their numerical values is intended.

## 1. Where the cubic ratio actually holds

The original [square](../erk12-nineteen-nonneutral-four-three-escaping-square/README.md#2-the-original-local-square-supplies-at-least-nine-roots)
and [fixed compensated-row formula](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md#3-exact-rank-saturation-and-supported-comparison-row)
imply that \(b_{\rm ord}\pi(x)-Tg\), as a functional on
\(\mathcal H=K^\perp\), kills all local pure features and has a
nonzero fixed constant component only at the two proper failures
\(u,v\) and the two endpoints. The nonzero constant \(T\) absorbs
both original scalar normalizations, including the scale of \(g\)
using \(t\). At physical reflected 1 the score on the local
carrier is exactly \(\omega_{\rm orig}\pi(1)e_{\rm orig}\),
since the entire local pure room vanishes at the literal forward
origin. These facts can also be seen directly by substituting
\(F=QP\) in the nonneutral compensated-row formula and reflecting
the coordinate; \(P(1-x)\) is a nonzero scalar times \(\pi(x)\).
At a fibre that is not \(0,u,v\), the localized compensated row
therefore belongs to \(K\), after subtracting this literal-origin
term if necessary.

The reverse normalization uses \(B=v_{\rm ord}+2d_{\rm back}\).
At each nonspecial site \(x\notin\{0,u,v,2t\}\) the preceding
localized identity gives \(B_i\pi(x)=Tg_i\) before the literal
origin. Indeed \(K\) has no local direction off its original
\(d_{\rm back}\) support and the doubled clock. On that support,
if different from the double, its sole direction is \(d_{\rm back}\).
The first such read has \(B=g=0,\ d_{\rm back}\ne0\), before the
literal origin, so the coefficient of that direction for the
corrected score is zero. Thus no hidden \(d_{\rm back}\) error
remains even if this original clock equals one of the measured
ordinary labels. All four measured inlets (half, doubled pair, first
two new labels) precede the literal origin: at least two further
distinct compensated nonzero scored labels are required by the
degree-eleven scalar moments after the initial four distinct labels.

Call an inlet **regular** when its physical clock is not \(u,v\).
The zero terminal clock is absent from the four measurements.
At the double \(x=2t\), if regular then \(\pi(2t)\ne0\): otherwise
the localized compensated identity would put \(g^{2t}\) in
\(K^{2t}\), contrary to the previously earned independent doubled
\(g\)- and invariant-feature reads. A root of \(\pi\) is never
the endpoint that would carry the pinned term. Comparing the
normalized extra row at its first doubled \(g\) and its exceptional
repeat gives \(\lambda=T/\pi(2t)\). More precisely
\(B^{2t}-(T/\pi(2t))g^{2t}-\eta e_{\rm orig}\in K^{2t}\)
with only the allowed pinned endpoint correction. If the original
\(d_{\rm back}\) shares this clock, zero on the first \(d_{\rm back}\)
pivot removes its extra component exactly as in the inlet theorem;
the next two independent local reads determine \(\lambda\).

The measured original ratios therefore imply
\[
 \begin{array}{ll}
 t\text{ regular}:& T=-4\pi(t),\\
 2t\text{ regular}:&\lambda=T/\pi(2t),\\
 X=A\text{ or }B_*\text{ regular}:&
         4t^3\pi(X)=T X^2(X-2t).
 \end{array}                                                       \tag{2}
\]
In every case, including a nonregular double, the unconditional
original reciprocal law remains
\[
               \lambda+2=\dfrac{t}{A-2t}+\dfrac{t}{B_*-2t}.       \tag{3}
\]

## 2. Count the physical half clocks

For fixed \(u,v\), if either \(t\) or \(2t\) equals \(u\) or \(v\)
there are at most four values. Otherwise both are regular; write
\[
 L(t)=2\pi(2t)-4\pi(t),\qquad
 H_t(X)=t^3\pi(X)+\pi(t)X^2(X-2t).
\]
Here \(H_t(0)=t^3\pi(0)\ne0\), \(H_t(t)=0\), and \(H_t(2t)\ne0\).

* **Both new clocks regular.** The distinct numbers \(t,A,B_*\)
  are roots of the nonzero polynomial \(H_t\) of degree at most
  three. Its logarithmic derivative at \(2t\) consequently equals
  \(1/t+1/(2t-A)+1/(2t-B_*)\). Substitution of (2),(3) and the
  actual derivative of \(H_t\) cancels its \(\pi(t)\) term and
  gives
  \[
                         t\pi'(2t)+\pi(2t)=0 .
  \]
  Its leading coefficient at \(t^3\) is \(20\) since \(\pi\) is
  monic, so there are at most three possibilities.
* **Both new clocks are failures.** They must be the different
  \(u,v\). Clearing only the nonzero actual denominators in (3)
  gives
  \[
   L(t)(u-2t)(v-2t)-t\pi(2t)(u+v-4t)=0 .
  \]
  Its degree is at most five and its constant coefficient
  \(-2\pi(0)uv\) is nonzero.
* **Exactly one is a failure \(z\in\{u,v\}\).** With \(X\) the other
  new clock, (3) gives
  \[
   D_z=L(t)(z-2t)-t\pi(2t),\quad
   (X-2t)D_z=t\pi(2t)(z-2t),\quad
   X/t=Z_z/D_z,\quad Z_z=2D_z+\pi(2t)(z-2t).
  \]
  The middle right side is nonzero, hence \(D_z\ne0\).
  In (2) for the regular \(X\) substitute \(X=t Z_z/D_z\).
  Writing \(\pi(x)=x^3+p_2x^2+p_1x+p_0\), the resulting numerator
  is
  \[
  (tZ_z)^3+p_2(tZ_z)^2D_z+p_1(tZ_z)D_z^2+p_0D_z^3
    +\pi(t)Z_z^2(Z_z-2D_z)=0.
  \]
  Its degree is at most 15 since \(\deg D_z,\deg Z_z\le4\).
  It is not identically zero: at \(t=0\), \(D_z=-2\pi(0)z\ne0\)
  and \(Z_z/D_z=3/2\), so its constant term is
  \(D_z(0)^3[-\pi(0)/8]\ne0\).

This gives at most \(4+3+5+2\cdot15=42\) half clocks for each
of the ten fixed pairs \(u,v\). All coefficients are algebraic.

## 3. The other measured clocks and scalar couplings are finite too

When \(t\) is regular, \(T\) is already fixed. Every regular new
clock is among the at most two other roots of \(H_t\), since \(t\)
is a known root and the polynomial is not zero. For a nonregular
double \(2t\) there are at most two choices of \(t\); the ordered
pair \(A,B_*\) then comes from at most four labels (the two other
roots and \(u,v\)), at most twelve ordered distinct pairs.
There are therefore at most 24 such tuples. When \(t,2t\) are
both regular, the preceding three cases give respectively at most
\(3\cdot2=6\) ordered tuples, \(5\cdot2=10\) ordered tuples, and
\(2\cdot15\cdot2=60\) ordered tuples (in the last case the other
clock is already rationally reconstructed). Equation (3) always
fixes \(\lambda\).

If \(t\) itself is one of \(u,v\), its double is regular: there
is no pair of distinct **interior** fixed roots in ratio two.
The only doubled nonzero pair in the closed Lobatto rule was
\(1/2,1\), with endpoint 1 not a member of \(\{u,v\}\).
In a valid tableau \(\pi(2t)\ne0\) by §1.
Put \(p(y)=\pi(ty)\) and \(H(y)=p(y)-Ty^2(y-2)/4\).
This nonzero degree-at-most-three polynomial has \(H(0)=p(0)\ne0\)
and \(H(2)=p(2)\ne0\).

If both new clocks are regular, \(a=A/t,b=B_*/t\) are distinct roots
of \(H\). Its logarithmic derivative at 2, minus the contributions
from \(a,b\) using (3), is exactly
\[
    \frac{p'(2)-T}{p(2)}
       -\left(\frac1{2-a}+\frac1{2-b}\right)
           =\frac{p'(2)}{p(2)}+2 .
\]
If this is zero the degree is two (not less, by the two distinct
roots), so vanishing of the leading cubic coefficient fixes
\(T=4t^3\). If nonzero, the degree is three and the unique remaining
root, with multiplicity, is
\(y_*=2-1/(p'(2)/p(2)+2)\). It cannot be 2 since \(H(2)\ne0\),
or 0 since \(H(0)\ne0\). Thus \(T=4p(y_*)/[y_*^2(y_*-2)]\)
is fixed. In either case at most six ordered pairs can be taken
from the roots of \(H\), with no presumed squarefreeness.

If one new clock is a failure, its value is the **other** of \(u,v\)
since both new clocks differ from \(t\). Write its normalized value
\(a=z/t\), the other \(b\). There cannot be two different new failure
clocks in this case. Equations (2),(3) give the nonzero cubic test
\[
       4p(b)=p(2)b^2\bigl[(b-2)/(a-2)+1-2(b-2)\bigr].
\]
The constant term on the left is \(4p(0)\ne0\); thus there are at
most three \(b\)'s and at most six ordered pairs including the
swap. \(T\) is determined by (2) at that regular \(b\).
These two \(t\)-failure cases contribute at most \(2(6+6)=24\)
tuples. The total per fixed pair is at most
\(24+6+10+60+24=124\), proving the stated overall bounds.
No tuple is being promoted to a method or claimed to pass the
remaining original order equations.

The checks below clear the displayed rational reconstructions,
verify the logarithmic derivative reductions and the exceptional
constant terms for a general monic cubic. This is written
mathematics, not a native Lean certificate.
