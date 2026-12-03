# A genuine raw-mass parameter, and a different mass split that is a gauge

At the exact
[unbalanced strict nineteen-stage order-ten tableau](../erk12-f15-unbalanced-two-feed-nineteen-ten),
all eight of its original coupled equations can be preserved
while varying the literal weight \(\lambda_b\).
The derivative of the actual unpaid \(C_4\) is
strictly positive, between \(7.72\) and \(7.73\) times
\(10^{-10}\), at \(\lambda_b=1/11\).
Also \(\tau'\in(-.011,-.010)\) and the actual physical
gap \((b-h)'\in(-.00186,-.00185)\). So the
perturbation changes real clock geometry and a
genuine elementary-weight condition. This is a
local degree of freedom, **not** an order-eleven
root or a no-root claim on a whole mass interval.

The replay starts with the pinned original eight-equation
outward root. With \(\lambda_b\) as the ninth independent
input, it encloses the entire Jacobian across that root
box, checks that the first eight-variable Jacobian is
invertible, and solves the original implicit derivative
system \(x'=-D_xF^{-1}D_{\lambda_b}F\) outward.
The standard real implicit-function theorem gives the
local branch; all existing open physical and pivot guards
persist. This is not the derivative of a substituted
one-condition numerical fit.

## The raw \(w\)-pool split is not a second such parameter

If all other scalar data are fixed, changing only the
raw \(w\) mass from \(\lambda_w\) to \(\lambda'_w\ne0\)
(and subtracting the change from its own old pool) is a
triangular similarity of the original physical rows.
Write \(\theta=\lambda_w/\lambda'_w\).
The change of basis \(S\) fixes every row except
the raw \(w\), where it replaces \(e_{\rm raw,w}\)
by \(\theta e_{\rm raw,w}+(1-\theta)e_{\rm old,w}\).
Its inverse uses \(\theta^{-1}\) in the same row.

Indeed the old \(w\) is the true primitive \(I_wD\),
and the raw \(w\) differs from it by exactly the two
literal feeds times the raw-minus-decoder differences.
Changing the mass divides each incoming raw feed by
the same new raw \(w\) mass, so it scales this row
difference by \(\theta\). The terminal row has
raw \(w\) coefficient
\(\lambda_w(1-w)/\lambda_1\); after the inverse change
its raw coefficient is divided by \(\theta\), and the
complement moves into the literal old \(w\) unit row
because \(\operatorname{ev}_wD=e_{\rm old,w}\).
No other receiver follows the raw \(w\) in this
chart. Thus \(A'=SAS^{-1}\) and the mass split is
exactly \(b'^{\mathsf T}=b^{\mathsf T}S^{-1}\).
The scalar clock vector is fixed since its two
affected entries were equal.

On the actual rooted profiles through size twelve,
this similarity preserves the elementary weights.
The two \(w\) coordinates have identical literal
profiles on every input through size six. In the
rooted recurrence for sizes at most twelve, at
most one child can have size at least six
(two such children already use thirteen vertices
including the root). On the other child factors
\(A\Phi_u\) agrees between the two \(w\) rows
because adjoining a unary root to a child of size
at most five stays within size six. Hence taking
the product of the actual child factors commutes
with the affine two-coordinate row change.
A rooted induction gives \(\Phi'_t=S\Phi_t\) through
size twelve, and transformed output weights cancel
\(S\). This argument uses the actual chronology
and the true decoder unit evaluation, not similarity
invariance of arbitrary B-series.

## Replay

Python 3 and python-flint. Set RK_RESEARCH_DIR
for out-of-tree runs to the canonical research
directory with the pinned order-ten method.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B sensitivity.py | cmp - sensitivity.log
