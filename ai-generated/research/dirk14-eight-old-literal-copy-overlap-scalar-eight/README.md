# Exact quintic scalar attachment to all eight shared-copy rows

This is a simultaneous **96-read causal reverse prefix
and live signed scalar geometry** at width twenty.
It uses the
[actual eighth causal row](../dirk14-eight-old-literal-copy-overlap-eight/README.md)
on its guarded real branch. It is not the older fixed
seven-row scalar attachment. Four reverse rows remain;
there is no full ordinary order or DIRK bound claim.

## Exterior scaling with an exact highest contact moment

Let \(Y_i,h_i\) be the six actual live off-copy proper
contacts now fixed by the eight rows, and let \(L_Y\)
be their monic hull. Use \(U=1\) and put
\[
                    m_j=\sum_i \frac{-Y_i^{j+1}}
                                             {h_i L_Y'(Y_i)}
                    \qquad(0\le j\le5).
\]
In the original real quadratic tower the value \(m_5\)
has an outward guard near \(-73.069142510712\);
it is strictly nonzero. Choose the explicit exterior
scale \(s=-10^9\), with \(X_i=sY_i\). The shared old/new
copy is at \(X=s\), the old origin at \(X=1\), and the
new reverse terminal at \(X=0\).
All six actual prescribed contacts have \(X_i<s\).

On \([0,1]\) use the positive reference weight
\(W_s=X(1-X)(X-s)\). The true moment functional on
\(P_5\) at the prescribed \(X_i\) is
\[
             \int_0^1 W_s T X^j=s^{j-4}m_j\qquad(0\le j\le5).
\]
The normalization follows from
\(L_X'(X_i)=s^5 L_Y'(Y_i)\).
The Gram matrix uniquely determines the quintic
\(T\), with all six equations verified exactly in the
selected coefficient tower.
After dividing the Gram and these moments by \(-s\)
and letting \(s\) tend to negative infinity, the first
five right-hand sides vanish and the last tends to
\(-m_5\ne0\). Thus the limiting quintic is a nonzero
multiple of the degree-five orthogonal polynomial for
\(X(1-X)\), which has five simple interior roots.
This explains the large exterior choice without a fit.
The replay separately certifies the actual leading
coefficient \(\gamma\ne0\), five nonoverlapping sign
brackets on \(T/\gamma\) at the finite scale, and
nonzero derivative on each selected root box.
The actual roots lie near \(0.0849,0.2656,0.5,0.7344,0.9151\).

## Physical weights and compatible old bank

The least quintic root is the remaining old reflected
copy \(x_{\rm old}\); the other four are the unsolved
new proper labels. Form the degree-fourteen monic
scalar hull
\[
             \Omega=X(X-1)(X-s)L_X T/\gamma .
\]
The fourteen exact cardinal-integral weights are exact
on \(P_{13}\). All fourteen are strictly live, and
the shared \(X=s\) weight is split equally into a
live old and a live new share, making fifteen live
physical weights. No positivity claim on these weights
is made.

With \(B=(X-1)(X-s)(X-x_{\rm old})\) and \(K\) the
hull of the ten off-copy proper new labels, testing
the exact moment equations by \(L_X/(X-X_i)\) gives
\[
                      (b_L h)_i=\frac{1}{\gamma B(X_i)K'(X_i)}
\]
at each of the six earned off-copy rows. This is the
actual amplitude shape compatible with all 96 reads.
The formula also sets the required, not yet causally
realized, amplitudes at the four filler rows.

The original eight-old bank uses the literal scale
\(a=1-s\), second copy \(b=1-x_{\rm old}\), and guarded
ratio \(b/a\). All old pole factors and the actual
copy/integration row identities are checked with the
original matrix and decoder. The earliest forward new
slot can be assigned the largest filler root, where
the original size-six restore divisor is strictly
nonzero. No change of this column would touch the
eight paid reverse rows.

A ninth actual row is not implicit in this construction.
At seven off-copy contacts the density degree would
drop to four and would require two further independent
weighted moment equations, in addition to the new
actual causal high gates.

With SymPy and python-flint, run:

    python3 -B attach.py | diff - replay.txt
    sha256sum -c SHA256SUMS

Requires the seven/eight causal packets, their quadratic
arithmetic predecessor, and the original eight-old bank JSON.
Exact moments are checked before outward interval root and
physical denominator guards.
