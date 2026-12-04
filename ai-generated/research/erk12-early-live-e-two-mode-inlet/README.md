# An active early repeated abscissa for the ERK12 construction search

This is an eleven-row strictly explicit partial construction, not an
ordinary order-12 tableau. The ten-row prefix realizes both fourth and
fifth Beta functionals on every rooted tree through order six. The
eleven-row extension realizes fourth Beta through order seven, with a
nonzero weight at each of two stages sharing the abscissa \(2h\).

For a rooted tree \(t\) of order \(n\), the order condition for the
\(m\)-th Beta functional with coefficient row \(\mathbf q^T\) is
\[
 \mathbf q^T\boldsymbol\Phi_t(A)=\frac{n!}{(n+m)!\,t!}.
\]
The replay uses both this condition on the original weight vectors and
the equivalent condition on the vectors normalized by \(t!/n\).

## Real construction

The first six rows have two independent discrepancy directions for
the primitive of a size-five input. The script constructs the next
four rows from the polynomial primitive and its derivative
corrections. The seventh row is literally the padded combination
\((2A_{4,:}+A_{5,:})/3\) at the early repeated abscissa \(2h\).
The two fourth- and fifth-Beta rows have support on physical stages
\(1,7,8,9,10\). They are obtained from cardinal integration and the
shared size-five correction. The polynomial equation for \(h\) has
degree ten. The rational endpoints in the code have opposite signs,
so there is a real root in the stated interval. Every division in
its rational polynomial quotient is by a unit; the identities
therefore specialize at that root. The interval also certifies the
nonzero weights and distinct abscissae used in the construction.

Split the seventh component of the fourth-Beta row equally between
stage seven and stage eleven. Choose the new strict row so that the
fourth-Beta row multiplied by \(A\) equals the old fifth-Beta row,
padded by a final zero. This is a direct linear solve with the new
nonzero component as pivot. The new row has abscissa \(2h\).
Its weight vector agrees with stage seven through order six, and for
the nonunary trees of order seven. It differs on the unary extension
of the order-six bush. Stage seven itself differs from the weighted
average of stages four and five at order seven on the tree with
two three-vertex chains attached to its root. Those are distinct
directions for the next step. No eighth-order Beta condition on eleven stages is
asserted.

## Replay

Run with Python 3 and python-flint 0.9.0.

    sha256sum -c MANIFEST.sha256
    python -B verify.py | cmp - verify.log

## Unit twelfth-stage extension

There is also a third-Beta row on twelve strict stages through
order eight. On the old stages take the fourth-Beta components
multiplied by \(4/(1-c_i)\); none of the old abscissae equals 1.
Use the remaining constant moment to fix the new component, and
solve the new strict row so that \(\mathbf q^T A\) equals the
previous fourth-Beta row padded by zero. The new abscissa is 1 and
its component is nonzero. The independent recursions each check
all 200 rooted trees through order eight. This does not establish
ordinary order eight or order twelve for an output tableau.

    python -B extend.py | cmp - extend.log
