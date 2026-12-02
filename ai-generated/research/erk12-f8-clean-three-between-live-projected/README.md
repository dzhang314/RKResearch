# Third-sensor transverse mesh and a separate missing causal read

This concerns the real three-between chronology
\(p_1,s,u,w,p_2,t,r\) of the
[exact release reduction](../erk12-f8-clean-three-between-release).
It proves a **local manifold of five projected equations**
and certifies one exact off-boundary sample.
The sample fails the genuinely independent own-\(w\) \(\chi\)
direction. No full higher prefix or ordinary method is claimed.
The [separate six-equation fixture](../erk12-f8-clean-three-between-full-six)
pays the missing condition at a different exact point.

## Exact boundary and transverse derivative

Starting from the
[previous exact two-reader mesh](../erk12-f8-clean-moving-two-shared-root),
set the new \(w=t_{\rm old}\) and \(t=r_{\rm old}\) in physical units;
choose the new \(r\) to be any of its three other quartic sites.
Keep its actual \(p,s,u\) and set the new pooled tap
\(\epsilon=p\gets w\) to zero.
The exact scalar rule is unchanged. The live two-by-two monic
completion yields the same remaining real two nodes because they
already satisfy both nodal moments.
At zero new tap the early highest three equations are identical.
The two original projected \(w\) equations are the old first-\(t\)
pair, since the compensated \(Z,H\) depend only on the true \(p,s,u\)
action frame. The new projected \(t\) compatibility is exactly the
old next-pair determinant. No future \(p_2\) split is inferred.
The actual new \(t\gets w\) is the prior root's nonzero tap.

The verifier checks a nonzero actual \((w,t)\) donor determinant
and all six five-column minors of the five true projected equations
at each of these three roots. With \(u_{\rm phys}\) as gauge,
the implicit derivative of the **actual** \(\epsilon\) lies strictly
between \(-4.735\) and \(-4.734\), by direct outward six-column
implicit differentiation. Thus real strict \(\epsilon\ne0\) points
of this projected system actually exist; this is not a numerical
degree count. All three tests are at exact pinned boundary inputs.

## Exact off-boundary sample, with its omitted real condition audited

Fix the rational \(u_{\rm phys}=-53/500\).
The five original equations have a unique exact zero in the
recorded cube of radius \(10^{-88}\); outward center displacement
is \(<10^{-125}\) and contraction \(<10^{-44}\).
The actual pooled \(\epsilon\) lies in \((-.003193,-.003192)\).
All physical masses \(|b_i|>.029\), mixed signs are present, and
true scalar separations exceed \(.0167\).
The actual two independent earlier \((w,t)\) directions at \(r\)
have nonzero determinant and both physical raw taps are live.

The literal old row reconstruction pays every true \(\ker\chi\)
test at \(w,t,r\). At \(t,r\) both real \(p\) predecessors are
available and the complementary \(\chi\) splits may be solved.
However \(w\) is before \(p_2\); there is no such independent tap
at \(w\). The fixed \(p_1\) amplitude from the original lower
moments makes its complementary error strictly nonzero,
confirmed by an independent original clock/primitive traversal:
all eight true length-four words beginning with \(L\) give
positive nonzero \(S\)-residual there in the stated normalization.
The two \(p\) rows are nevertheless separately cubic-clean with
nonzero authentic fourth contrast.
This is a rigorous separation of the five-equation fixture from
the complete six-equation early prefix, not a conclusion about
all nearby points of the projected mesh curve.

The formula for the missing sixth read is derived in the
[separate six-equation packet](../erk12-f8-clean-three-between-full-six).
Here it is also evaluated against the true literal rows;
the interval separation is a failure proof, not an attempt to
infer an equality from a small residual.

## Replay

Python 3 and python-flint. The anchor derivative uses the
hash-pinned previous two-reader sibling, or RK_TWO_SHARED_PACKET.
The off-boundary physical check is standalone.

~~~sh
set -o pipefail
python3 -B anchor.py | cmp - anchor.log
python3 -B physical.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
