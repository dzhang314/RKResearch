# Real DIRK14 γ=0: projected fifth and sixth overlap positions, and the saturated escaping conclusion

**Scope.** Real original ordinary order-14 DIRK width 19,
full \(E_{11}\), genuine \(M_5\) double gain, \((k,z)=(2,2)\),
\(f_5=4\), nonzero numerical \(q\)-pools, \(\gamma=0\),
and escaping \(F_4\ne U_f\).
In the actual
[causal projected bank](../dirk14-m5-nonzero-pool-gamma-zero-projected-third/README.md)
the fifth and sixth proper overlap positions are impossible.
Together with the exact earlier results, this excludes
the whole stated zero-\(\gamma\) saturated escaping cell.
The invariant fourth, the unsaturated fifth and all
other original rank shapes are outside this theorem.
The real unrestricted stage interval remains 19–21.

## 1. The quadratic debit fits the full grade caps here

Use only the genuine scalar model and both quadratic
headed advances from §1 of the causal projection
paper. The scalar debit \(-p(\theta)D_2\) has
degree at most two. In the
[projected fourth proof](../dirk14-m5-nonzero-pool-gamma-zero-projected-fourth/README.md),
let \(p_4=y\prod_{i=1}^4(y-x_i)\) for the actual
first four proper ordinary clocks. There it also
vanished at \(\theta\); this extra property is
**not needed** for the two scalar advances.
Indeed \(p_4\) has degree five and its shift \(yp_4\)
has degree six, so their intrinsic headed degrees
are respectively at most two and three from true
\(M_6,M_7^0\). The genuinely quadratic debit fits
inside both bounds even if \(p_4(\theta)\ne0\).
The constant-\(W'\) update from the first proper
ordinary row is still causal and does not alter
these bounds. Thus the two actual residual
polynomials \(U,V\) still have degrees two and
three and on the first four ordinary rows obey
\[
 U(x_i)=-B_i Jp_4(x_i),\qquad
 V(x_i)=-B_i J[yp_4](x_i).
\]
Here all the fixed primitive and ratio guards
are the same as in that proof.
Neither the projected \(\theta\) itself nor any
other new ordinary clock has been inserted in the
previous ordinary inputs.

It follows verbatim from its divided-difference
argument that **at most one numeric signed-only
head** can lie before the fifth ordinary receiver,
at any real clock. If one occurs, the quadratic
\(U\) has the fixed companion root \(\mu\).
The companion depends only on the first four
actual ordinary clocks, not on \(\theta\).
The repeated-root case is retained.
On the actual ordinary prefixes through fifth,
the early \(W'\)-live signed-only inputs are killed
by the single factor \(Y-\xi\) at that head's
true clock \(\xi\). If none occurs, those prefixes
already support both pure quadratic headed fits
of the pinned late proof.

## 2. The same exact finite fibre in the two remaining positions

For a real earlier head the fixed condition
\(U(\mu)=0\) remains affine in the true two
parameters and determines \(\eta\) in terms of
\(\sigma\). The exact nonzero coefficient and
all denominators are replayed for \(\theta=x_5,x_6\),
not inferred from the fourth case.
After substitution write
\(U=(y-\mu)(\ell(\sigma)y+t(\sigma))\),
with \(\ell\xi+t=0\) and actual \(\ell\ne0\).
The genuine headed advance of \((Y-\xi)W'\)
is still quadratic; its earlier inputs through
the first five proper ordinary receivers can still
be matched by the same anchor interpolation because
every preceding signed-only head is killed.
For the two index sets of that proof the actual
cleared equations are
\(H_m=\ell G_m+tF_m=0,\ m=4,5\).

The **real** degree proofs and forbidden factors
are unchanged: \(\ell x_1+t\) is fixed by \(B_1=1\);
the other scalar-source summands keep that constant
\(B_1\) in their products. Thus \(\deg H_m\le m\).
At every exact root of \(B_i\) for \(i=2,3,4\),
its source factor \(\ell x_i+t\) is zero by
\(U(x_i)=-B_i Jp_4(x_i)\) and \(\mu\ne x_i\);
all other summands contain \(B_i\) themselves.
This proves the real divisibility by \(B_2B_3B_4\),
whose three simple roots are checked distinct.
The quotient degrees are at most one and two,
and the replay's padded Sylvester determinant
is nonzero for all 720 full proper orders
at both complete split places, **in each of
the fifth and sixth positions**.
This excludes the single-head case.
In the no-head case the three fixed cleared
numerators of §3 of the
[pinned late polynomial proof](../dirk14-m5-zero-pool-grid-escape-late-theta-exclusion/README.md)
are paid exactly by the true first-five ordinary
interpolants. The pinned simultaneous elimination
has no legal real solution for either position.
We do not use its argument that signed-only
heads have fixed coordinates.

## 3. Exact original-cell dispatch

In the original zero-\(\gamma\) saturated escaping
cell, the
[disjoint theorem](../dirk14-m5-nonzero-pool-gamma-zero-disjoint-exclusion/README.md)
excludes \(f_4=3\) and pointwise disjointness.
The
[off-grid transfer](../dirk14-m5-nonzero-pool-gamma-zero-offgrid-overlap-exclusion/README.md)
leaves only fixed-grid overlap. The
[literal overlap](../dirk14-m5-nonzero-pool-gamma-zero-fixed-literal-reduction/README.md)
and [actual early theta](../dirk14-m5-nonzero-pool-gamma-zero-early-theta/README.md)
then force proper \(\tau\), \(\theta\) among the first
three actual reflected proper ordinary clocks, and
all three nonmasked local ordinary-zero classes
strictly later than the third.
The causal projection moves its ordinary coordinate
to the earliest of these, preserving both endpoint
coordinates, so its projected proper position is
one of \(3,4,5,6\).
The projected third and fourth theorems close
the first two; §§1–2 close fifth and sixth.
No hypothesis of a new grade-nine flag, signed-only
fixed-grid support, or positive individual physical
weights is used in this dispatch.

~~~sh
bash replay.sh
lean -j1 M5GammaZeroProjectedLater.lean
sha256sum -c SHA256SUMS
~~~

RK_M5_INPUT_ROOTS resolves the direct mathematical
and arithmetic manifests. The new two-position replay
uses precisely the previously verified polynomial
profile and cleared univariate algorithm, with
independent integer/Bareiss and optional FLINT
checks after the true degree/factor proof above.
The portable module checks the finite grade debit
and chronology list; the original tableau binding
is mathematical.
