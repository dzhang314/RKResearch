# An eighth actual causal row in the shared-copy chart

This independently extends the
[seven-row shared-copy reverse chart](../dirk14-eight-old-literal-copy-overlap-seven/README.md).
It is not a completed order-fourteen tableau.
It does not append a row to the independently fixed
[seven-contact scalar fixture](../dirk14-eight-old-literal-copy-overlap-scalar/README.md);
the eighth amplitude requires its own scalar attachment.

## Two genuine local marks and the guarded real root

Let \(u\) be the certified seventh clock, and prescribe
the eighth as \(v=5/2\), strictly different from all
previous labels. On the new row write \(k\) for its tap
at \(u\), and \(d\) for its diagonal. The earlier six
taps are recovered using the degree-five scalar
interpolation on the six preceding nodes other than
\(u\). If their cardinals are \(L_i\), put
\[
 \mathcal{T}(f)=\lambda[Y^3]f+P(v)[Y^4]f+C(v)[Y^5]f .
\]
The earlier taps are exactly
\[
                 a_i=JL_i(v)+h\,\mathcal{T}(L_i)
                                      -k L_i(u)-d L_i(v).
\]
Since \(a_1=6h\) at this ordinary proper row, this equation
fixes \(h\) affine in \(k,d\), with its denominator checked.

Interpolate \(h,Yh\) on those six nodes by \(p_0,p_1\), and
write \(h_u\) for the actual seventh amplitude.
For \(j=0,1\) the literal respective residuals are
\[
 E_j=Jp_j(v)+h(\mathcal{T}(p_j)-q_j(v))
       +k(u^jh_u-p_j(u))+d(v^jh-p_j(v)),
       \qquad (q_0,q_1)=(Q,R).
\]
The exact expression \(E_1-vE_0\) is affine in \(k,d\)
because the two diagonal terms involving \(dh\) cancel.
Its coefficient of \(k\) is independently guarded in
the original seventh quadratic. Solve for \(k\) and
then the original \(E_0=0\) is a genuine quadratic in
\(d\), with nonzero leading coefficient and strictly
positive discriminant. Use the plus-radical embedding
specified by the replay:
\[
       d\simeq0.1362097581,\quad
       h\simeq0.1711679955,\quad
       k\simeq3.2279486300 .
\]
These are three live values on the same certified real
branch. Substituting into the eight physical rows and
checking each original equation in the two-quadratic
tower, rather than just a resultant, gives all **96**
scalar and marked reads printed in the predecessor's
notation. The top-read ratio polynomials are
reinterpolated at the six distinct live off-copy contacts
with \(U=1\), and each has genuine degree five.
This interpolation is an actual check of the existing
rows, not a claim about the next row.

Four causal rows remain. In particular at row nine the
three remaining tap coordinates after the low scalar
interpolation satisfy four affine constraints (one high
scalar and three diagonal-eliminated marked combinations)
and a genuine remaining marked quadratic. They are not
paid by the eighth-row calculation. There is no new
stage bound, full tableau, or ordinary order claim.

With SymPy and python-flint, check this directory with

    python3 -B replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS

Requires the sibling seven-row prefix and the small
quadratic arithmetic library from the paid-high reverse
packet. The selected real checks use outward Arb bounds;
all literal read equalities are coefficient identities.
