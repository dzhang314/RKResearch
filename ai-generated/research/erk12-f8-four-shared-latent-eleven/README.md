# Exact real 20-stage order eleven with a seven-old independent quartic transmission

Keep the seven actual old coordinates and genuinely
shared \(p,p,t,r\) of the
[exact order-ten entrance](../erk12-f8-four-shared-latent-ten).
The ten distinct scalar clocks and their positive
weights, old primitive, and cubic decoder are
unchanged. In particular the actual old cubic
inputs span six of seven physical coordinates;
the honest latent covector \(\mu\) annihilates
them and has independent, nonzero action over
the true fourth excesses. The forward head now
uses a new exact parameter of the
[guarded dense-five F8 family](../erk12-twenty-f8-dense-five-regular),
not the parameter-three anchor.

With eleven raw scalar rows, three actual
signed old-pair fusions and both literal
forward endpoint fusions the physical count is
\(8+6+11-3-2=20\).
The resulting ordinary order is **exactly eleven**.
It is not an order-twelve upper bound.

## One genuine scalar compatibility at the forward horizon

Write \(U=K P_4\), \(K=X(X-1)\), for the genuine
size-six/prime-size-seven forward span, and \(H\)
for its genuine three-dimensional size-six span.
After the four early shared raw scalar rows
\(p,p,t,r\), denote the five other live
nonendpoints by \(u_1,\ldots,u_5\) in reverse
chronology and write \(x_i=1-y_i\) for all
actual primal scalar clocks.
On the old three-dimensional fourth
excess space \(V\), the actual donor read at
\(u_j\) is
\[
     D_j(\sigma)=\sigma(u_j)
                      -Z_1(u_j)\sigma(p)-Z_2(u_j)\sigma(t),
\]
where \(Z_1,Z_2\) are the fixed paid cubic
profiles from the earlier literal entrance.
This formula uses the true live fourth error;
it does not turn the extra \(\mu\) into a
nominal quadrature value.

The exact \(H\)-weighted next primitive equations
are linear in the strict scalar innovations and the
five available latent taps. The augmented actual
map \(W\mapsto(\sigma,\mu(W))\) has rank four, so
the \(\mu\) payment is a separate three-dimensional
linear block. On \(H\times V\), the first three
\(D_j\) are independent, and the three receiving
\(H\) evaluations at \(u_3,u_4,u_5\) are
independent at the selected parameter.
The column space is thus eight-dimensional:
receiver \(u_3\) sees only \(D_1,D_2\);
receivers \(u_4,u_5\) can use all three; the
earlier one-dimensional contribution at \(u_2\)
is already in these eight directions.
The one missing dual is the product of the true
line of \(h\in H\) vanishing at \(1-u_4,1-u_5\)
and the true line of \(\sigma\in V\) killed by
\(D_1,D_2\). The exact residual on those lines is
\(\int_0^1 h(X)I_{1-X}\sigma\,dX\), since the
two polynomials' product is covered by the
actual degree-eleven scalar rule.

Choose a true nonzero \(\sigma_*\) on that old
donor line. Put
\[
 f_0(X)=K(X)(X-(1-u_4))(X-(1-u_5)),\quad
 A=\int_0^1 f_0(X) I_{1-X}\sigma_*\,dX,\quad
 B=\int_0^1 X f_0(X) I_{1-X}\sigma_*\,dX .
\]
The actual nonzero solution for the forward line
is \(h_*=f_0(B-AX)\). The exact scalar condition
is now \(h_*\in H\), with no other unverified
rank condition assumed. In the guarded family,
\(H=\ker\Lambda_\theta\) on \(K P_3\),
\[
 \Lambda_\theta(h)=h\!\left(\frac{v}{\theta}\right)
       -\frac{v^3(3v^2-15v+20)}{16}
             h\!\left(\frac2\theta\right),\qquad
 v=\frac{\theta(12\theta^2-45\theta+40)}
                 {15(\theta-2)^2}.
\]

## Exact real embedding and original guards

Use the original real quadratic scalar field of the
[positive ten-site rule](../erk12-f8-triple-shared-rankdrop-eleven).
Clearing the numerator of \(\Lambda_\theta(h_*)\)
and removing only factors in the explicit guarded
set \(\theta,\theta-2,v,v-2\) gives a monic
degree-eleven polynomial over that quadratic field.
Its rational norm has degree 22, with a degree-two
factor squared and one irreducible degree-eighteen
factor. The selected real root is uniquely isolated
in
\[
                 (19290/13397,\ 11483/7975).
\]
The two exact signs in the original quadratic
embedding are opposite; the degree-two factor has
no root there, and the degree-eighteen factor has
one. The sign oracle is rational squared comparison,
not an evaluation tolerance. In the exact
degree-eighteen root field, the scalar quadratic
generator is recovered by \(-P_0(\theta)/P_1(\theta)\)
if the degree-eleven polynomial is \(P_0+\sqrt{\Delta}P_1\);
the nonzero denominator and \(\Delta\) relation
are actually checked. The unique bracket and
original sign crossing fix the positive scalar
embedding.

The builder evaluates each original opening pivot
and denominator in this exact field, both literal
endpoint evaluations and terminal primitive,
all through-five original forward sources, and
the genuine forward ranks three/five. It checks
\(h_*\) belongs to the actual H formed from the
twenty original size-six rooted defects.
The physical first-three donor rank and the last-three
\(H\) receiving rank are rechecked in that field.
Thus the affine rank eleven and the exact read solve
are not consequences attributed merely to the
univariate numerator.

## Complete physical checks

With that parameter, the actual fifteen-column
affine system has rank eleven and is consistent.
The literal compensated builder uses its solution,
including genuine new \(\mu\) taps, and checks the
four shared observed rows, every original lower
word and all H-weighted fourth-input next primitives
on the exact reverse matrix. It verifies all original
transpose entries needed for the three negative-old
fusions and both literal endpoint fusions.
The resulting 20 surviving physical rows remain
strict and pairwise distinct, and the two rough
\(p\) copies still have their actual causal interaction.

Independently the literal leaf-graft recursion checks
**all 3,047 original rooted conditions through
eleven** in the exact degree-eighteen field.
The first size-twelve failure is
~~~text
[[][][][][][[][][][][]]]
~~~
with exact nonzero normalized error
(approximately \(-7.43236919777\times10^{-5}\)).
The full recurrence does not infer those conditions
from the smaller affine system. A separate
fixed-fibre early gate can exclude order twelve for
this scalar/old choice without excluding moving meshes.

## Replay

Use Python 3, SymPy, and python-flint for the
literal degree-eighteen arithmetic. Set
RK_RESEARCH_DIR to the canonical repository research
directory and, if necessary, RK_SEVEN_OLD_PACKET
to the frozen sibling order-ten folder. The old input
source and forward rational family are pinned.

~~~sh
set -o pipefail
SYMPY_GROUND_TYPES=flint python3 -B physical11.py --proof-only | cmp - proof.log
SYMPY_GROUND_TYPES=flint python3 -B physical11.py | cmp - physical11.log
sha256sum -c MANIFEST.sha256
~~~

The first command checks the exact root, original
affine payments, and folds. The second additionally
executes the complete literal all-tree check, which can
take several minutes.
