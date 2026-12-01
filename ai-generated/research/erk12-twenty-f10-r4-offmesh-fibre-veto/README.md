# Exact order-twelve veto on the certified off-mesh scalar fibre

This is separate from the positive
[20-stage exact order-eleven witness](../erk12-twenty-f10-r4-eight-offmesh-eleven/README.md).
Keep its exact real scalar common root, off-mesh compensation
\(I_aJ=0\), and forward source space. Allow **every** causal
coefficient in the scalar reverse rows and **any** four-row
strict old reverse bank that reproduces actual words through
length two with a quadratic decoder and has full **actual**
cubic-and-clock-prefixed excess span
\[
                            B_4=Y\mathcal P_3 .
\]
The literal endpoint folds and normalized negative-copy
folds are retained. Four chronological arrangements are
covered: the witnessed order, swapping its first two sites,
swapping its last two, or both. These preserve the three
exact scalar consistency equations. This is a scoped exact
order-twelve exclusion, not a statement about other roots,
different excess ranks, or the minimum width.

## The genuine paired fourth-word obstruction

Use \(h,U,C_h,\delta,\mathcal L_h\) as in the witness.
The earlier scalar conditions
\(\mathcal E_U(B_4)=0\) are necessary order-twelve conditions
from the true size-six/nonunary size-seven/hidden-unary
sources and actual clock-prefixed words. In particular
the hidden size-seven unary discrepancy comes from a
size-six combination with exactly zero lower source.
The additional \(\mathcal E_h(Y^5)=0\) is also necessary:
apply the actual root with a size-six \(h\)-source and
five leaves. Its reverse word is the pure clock
\(X^5\), with monic or antimonic degree-five old excess
vanishing at the literal decoder origin. Subtracting
the previous degree-at-most-four gates gives the claimed
fifth moment. All named shape operations have total
size at most twelve.

Now take any actual length-three reverse word \(W\).
For a size-six source, use its genuine **unary** parent and
then put the clock operation first at the next parent.
At total size twelve, the two possible contributing
sources are the size-six one in context \(L X W\)
and its unary size-seven parent in context \(XW\).
A later source after that first added leaf has size at
least nine and has a reverse context of length at most two,
hence no defect. This skipping of the potential size-eight
unary ancestor is why a leading clock is stipulated.
All these are genuine rooted tests (and linear combinations
give \(Y=1-X\)). There is no product of two errors
through size twelve.

The scalar **value** of \(XW\) is true, since it is a clock
multiple of a true length-three scalar word. Let its actual
old degree-four excess be \(\sigma_4\). Its scalar
primitive defect is \(\delta(\sigma_4)\).
The next old primitive excess \(\sigma_5\) has degree
at most five and vanishes at reverse origin because
evaluation there is the literal old first row (it agrees
on the genuine \(1,c,c^2,e\) basis). Thus
\(\mathcal E_h(\sigma_5)=0\) by the five already paid
moments. The size-seven parent discrepancy minus
\(I_Xh\) belongs to \(U\), by the actual \(I_aJ=0\) and
both endpoints, so its difference term is already paid.
The same weighted transpose cancellation as at order
eleven leaves exactly
\[
                   C_h\cdot\delta(\sigma_4)=0 .
\]
The order-eleven test also forces this on the actual
length-three excesses. With the stated true full \(B_4\)
rank it follows that
\[
        \mathcal L_h(Y)=\mathcal L_h(Y^2)
                       =\mathcal L_h(Y^3)=\mathcal L_h(Y^4)=0.    \tag{1}
\]
This uses the **actual** paired root expansion, not an
independently imposed high reverse simplifying condition.

## A nonzero affine determinant at the actual fibre

For each of the four chronological arrangements, the 17
necessary scalar equations have an actual 14-by-14 minor
with the remaining free coefficient \(\theta=\Gamma_{2,0}\)
in zero-based interior numbering. The three left consistency
conditions of the witness are symmetric under the first-two
swap and do not involve the last-two order. They thus pay
every RHS on the same exact root. Consequently every
candidate \(\Gamma\) lies on the same checked affine line for
its corresponding ordering. Because \(C_h\)'s five paid
moments fix the row on the five possible donor columns,
\(C_h\) is independent of \(\theta\). Thus
\[
      \mathcal L_h(Y)=a_0+a_1\theta,\qquad
      \mathcal L_h(Y^2)=b_0+b_1\theta .
\]
Their determinant \(a_0b_1-b_0a_1\) is strictly nonzero
on the exact isolated common root in every arrangement.
The outward intervals, in zero-based sorted-clock order,
are:

| Scalar chronology | Strict determinant enclosure |
| --- | --- |
| \(4,5,1,0,2,3\) | \((2.22,2.23)\cdot10^{-8}\) |
| \(5,4,1,0,2,3\) | \((-8.41,-8.40)\cdot10^{-8}\) |
| \(4,5,1,0,3,2\) | \((-4.15,-4.14)\cdot10^{-10}\) |
| \(5,4,1,0,3,2\) | \((-1.15,-1.14)\cdot10^{-9}\) |

Already the first two conditions of (1) cannot hold.
Thus changing the old quadratic root, the old masses,
or the remaining scalar tap within this actual rank
class cannot repair the witnessed order-twelve failure.
The witnessed size-twelve tree with four leaves and a
unary parent of a size-six bush is an instance of this
\(L XW\) paired gate (all remaining operations clocks);
the full-rank veto concerns the entire paired span, not
only that one shape.

Run `python3 -B verify.py && sha256sum -c MANIFEST.sha256`.
The replay cold-isolates the original nine-variable real
root from the witness, then independently reconstructs
each chronological minor and its two affine reads with
outward Arb arithmetic. The endpoint receipt and the
separation from order twelve of the one fixed positive
tableau are not being reused as proofs of this broader
fixed-fibre rank veto.
