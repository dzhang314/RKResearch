# Exact order eleven for the diffuse old-fifth-print DIRK fold

Retain the exact real quartic, scalar rule, old physical rows,
and actual fifth and sixth printed values of the
[separate exact order-ten witness](../dirk14-half-trapezoid-diffuse-fifth-print-order10/README.md).
Change the literal new raw rows and seventh correction. This
gives a distinct real **20-stage ordinary DIRK of exact order
eleven** with nonzero measured old fifth print. All previously
paid linear, square, and mixed order-fourteen printed identities
are retained. This is a waypoint and does not improve a
known stage upper bound at any order.

## Actual size-eight residual space

Use $Z(v)=v_n-ED(v_o)$ and the previous genuine size-seven
zero-model vectors $\mathbf d,\mathbf e$. The latter has
three physical measured old entries and all eight new entries,
and agrees with the measured fifth print after subtracting
the inherited dirty deviations. Set
\[
 \mathbf u=ED(\mathbf d_o),\quad
 \mathbf v=ED(c\mathbf d_o),\quad
 \mathbf R_5=Z(\mathbf e),\quad
 \mathbf P_5=Z(X\mathbf e),\quad
 \mathbf R_6=\mathbf k_6-ED(\boldsymbol\rho_6^o).
\]
Here $\mathbf P_5$ is a vector, not the scalar polynomial
space. The exact sufficient residual bounds are
\[
 \begin{aligned}
 Z_7&\subset\operatorname{span}(\mathbf u,\mathbf R_5),\\
 Z_8&\subset\operatorname{span}
  (\mathbf u,\mathbf v,\mathbf R_5,\mathbf P_5,\mathbf R_6,
       Z(A\mathbf d),Z(A\mathbf e)).
 \end{aligned}
\]
Indeed the shallow size-eight profiles with children
through five remain pure on measured rows. Their inherited
dirty differences are in $F_6+\operatorname{span}(\mathbf d,
c\mathbf d)$ on the unchanged old first nine (and zero
at the additional old copies). A size-six child with a leaf
adds the clock-pad residuals of the genuine size-seven
discrepancies. The remaining shape is a unary size-seven
child; decompose the input into its original scalar
$c^6$ direction, $F_6$, $\mathbf d$ and $\mathbf e$.
The literal seventh-stage scalar input gives $\mathbf R_6$;
the two last directions give their actual unary residuals.
The measured $F_6$ actions are zero, and its original old
unary discrepancy is still in $F_6+\mathbb R\mathbf d$.
The independent exact replay also checks all original
grade-seven and grade-eight residual tests.

## One actual affine solve

Start the zero reverse origin and the actual first
proper trapezoid. Fit $\mathbf H=\mathbf D_2$ with its
forced first proper entry and zero origin coordinate.
The six-coordinate tail solve pays orthogonality to
the five static vectors
$\mathbf u,\mathbf v,\mathbf R_5,\mathbf P_5,\mathbf R_6$,
and assigns a prescribed nonzero pairing to the actual
size-nine residual used below to prove strict order.
All actual row primitives through degree two are then
prescribed by $\mathbf D_0=\mathbf D_1=0$ and this
$\mathbf H$. No old coefficients change.

There are fifteen literal causal row nulls for these
three features: in later reverse row $i$ use each one
of its actual donors $j\ge3$, and cancel the first
three powers on the available first three donors.
Include the eight genuine new seventh values as
independent affine controls. With $\mathbf H,\mathbf k_5,
\mathbf k_6$ fixed, the twelve equations are:

- Two original $\mathbf D_3$ pairings with $\mathbf u,\mathbf R_5$.
- Two actual $\mathbf H$ pairings with
  $Z(A\mathbf d)$ and $Z(A\mathbf e)$.
- Two original grade-fourteen mixed printed reads
  $\rho_5 A\mathbf d$ and $\rho_5 A\mathbf e$.
- The six complete seventh-print moments.

For example, the unknown part of a true unary residual
is $N Z(v)+\mathbf k_7[c^7]D(v_o)$; multiplying by the
fixed $\mathbf H$ is affine in both the row nulls and
the seventh print. The true mixed output uses the
fixed measured $\rho_5$ instead. The exact coefficient
and augmented ranks are both twelve. Each solved row
retains all earlier actual reads; the physical tableau
is reconstructed from $N=M^\mathsf T$ in reverse
coordinates, then both new indices are reversed.
The original fifth and sixth prints are unchanged, and
the full replay checks all three printed vectors, their
true linear and square moments, and the mixed reads
$\rho_5\rho_6$, $\rho_5 A\mathbf d$, $\rho_5 A\rho_5$
in the actual coefficients.

## Ordinary order and its next failure

The construction pays
\[
 \mathbf D_0=\mathbf D_1=0,\qquad
 \mathbf D_2\perp Z_8,\qquad \mathbf D_3\perp Z_7 .
\]
The measured profiles are pure through six, with
their first actual fifth correction appearing in a
primitive of a size-six child. For a genuine stage
input of size $m\ge6$ under a root of size at most
eleven, the other children are through five and
give pure polynomial factors. Expand those factors
in $X$. The weighted unary comparison error is
$\mathbf D_j^\mathsf T Z(v)$ after the true printed
moments and scalar integration by parts. If $m=6$,
then $Z(v)=0$. For $m=7$ the only possible nonzero
raw tests are $\mathbf D_2,\mathbf D_3$; for $m=8$
only $\mathbf D_2$ is needed in addition to the zero
defects. Larger inputs use only the zero defects.
Thus the comparison holds and reduces the heavy
child to smaller children by induction, proving actual
ordinary order eleven. The independent literal replay
checks all **3,047** original weights through eleven.

For a root with two leaves and actual size-nine
child $c^5A(c^2)$ the order-twelve target is
$b^\mathsf T c^2 A(c^5 A(c^2))=1/324$. This stage
child equals $c^8/3+c^2\mathbf d$ and its new value
is pure. Its true residual was used in the $\mathbf H$
tail solve with pairing $+10^{-9}$. The actual root
difference is precisely that value, also verified
by direct field arithmetic. The full ordinary order
is exactly eleven. The previously paid small-child
families at orders thirteen and fourteen are retained
because only their complete fifth linear/square
moments are used; the replay checks their weights as
well.

## Replay

Python/SymPy with the immutable diffuse order-ten
predecessor and original old bank. All rooted arithmetic
is exact in the selected real quartic field.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py --all-trees | diff -u expected.txt -
```
