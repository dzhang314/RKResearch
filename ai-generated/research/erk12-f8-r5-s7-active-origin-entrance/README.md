# A truthful two-horizon F8/R5/S7 real entrance, exact ordinary ten

This is a literal 20-stage strict real control for the new
two-horizon R5 architecture, **not** an order-twelve upper
bound. There are eight actual dense-five forward rows, a
five-row old reverse bank with separate true horizons \(r,m\),
and seven scalar rows including a genuinely active origin.
The count is \(8+10+7-5=20\) by exactly five old negative
folds, with no forward fold and no assumed repeated physical
state. Only ordinary order ten is proved.

Let \(J_j\) be the monic orthogonal polynomials for
\(Y\,dY\) on \([0,1]\). Choose the exact scalar branch of
\[
 \frac{J_5(r)J_6(3r/2)-J_6(r)J_5(3r/2)}{r}=0
\]
at \(r\simeq0.44307374842506\). The true degree-ten
polynomial and both bracket signs are computed with exact
rational arithmetic. The derivative does not vanish
on the final outward bracket. Write \(m=3r/2\)
and \(Q_*=J_6-[J_6(r)/J_5(r)]J_5\).
Both actual \(r,m\) are roots, by literal algebra and
a live \(J_5(r)\). The other four roots are independently
isolated by opposite outward signs. The true scalar
sites, in sorted order, are \((0,y_1,y_2,r,m,y_5,y_6)\).
They are all distinct, and all original cardinal weights
are positive. Division by \(YQ_*\) and its
weight-\(Y\) orthogonality to \(P_4\) proves exactness
through degree eleven.

Use \(0,a=y_1,b=y_5,r,m\) as the old chronology.
The first four rows are the actual strict RK3 bank
with last primitive \(I_r D_4\), on its true
four-column low frame \((1,Y,Y^2,e)\) with
\(e=LY-Y^2/2\). The endpoint coefficients pay their
degree-two cardinal moments and \(L_r e=0\)
by explicit choice of the first rough tap.
Append the true row \(I_mD_4\).
The new quadratic decoder \(D_5\) is actual interpolation
of the original old values at \(0,r,m\), not a nominal
replacement for arbitrary row data.
Its difference from \(D_4\), padded with zero on the fifth
coordinate, is a scalar multiple of \(Y(Y-r)\) on every
input: they agree on the same \(0,r\) components.
Since \(m=3r/2\) gives \(I_m[Y(Y-r)]=0\),
the fifth row is literally \(I_mD_5\).
All original old words through two have their proper
decoder, and every actual cubic has its nominal values
at both \(r,m\). Indeed a leading primitive at either
site integrates the previous true low word via \(D_4\),
and a leading clock multiplies its known value.
Thus the actual cubic deficit is the single line
\(B=Y(Y-r)(Y-m)\). A literal word census checks
all these original low elementary states independently.

Scale the pinned canonical dense-five \(F_8\) by
\(d=1/2\) with its degree-\(j\) decoder divided by \(d^j\).
True forward honesty through five, and all 20 size-six
source deficits in \(X(X-d)P_3\), are independently
checked before assembly. All scalar \(x=1-y\) avoid
\(0,d\), including the actual reverse origin.
Use scalar chronology
\[
                (y_2,0,y_1,r,m,y_5,y_6).
\]
Put \(R_i=[\lambda_i x_i(x_i-d)Q'(y_i)]^{-1}\) on all
seven true sites including origin. Let \(p=y_2\)
be the actual first scalar, with \(I_pB,B(p)\ne0\).
Prescribe the literal cubic primitive defect
\(\delta_i=-I_p B\,R_i/R_p\), starting automatically at
the first. At every other scalar row choose its true
tap on \(p\) to attain that exact value.
The third raw receiver also taps the actual origin
with coefficient \(1/10\); since \(B(0)=0\), this
does not change the previous cubic test but sends its
nonzero actual origin discrepancy to the next primitive.
The transposed physical coefficient is about
\(0.585535495891\), outward separated from zero.

The signed old negative columns and their scalar matches
have identical normalized incidence under the weighted
transpose, since the scalar innovation adds \(\Gamma/\lambda\)
to the positive old column and subtracts it from the negative.
Their forward attachments also agree at the same primal
clock. Folding the five later negative rows into their
earlier scalar counterparts adds the actual columns and
output weights. The replay materializes each intermediate
row, checks strictness and all five equality enclosures,
and separates every pair of the remaining 20 physical
rows. Exact fold equality follows from the normalized
coefficient formula, not interval overlap.

**Equality through ten.** At most one erroneous child
of size at least six can occur; for order at most ten
a length-three context of a genuine size-six forward
source is the maximal reverse deficit. Shorter reverse
words are honest. Its possible cubic response is the
single \(R\) line, orthogonal to
\(\lambda X(X-d)P_5\) by comparing exact leading
coefficients in seven-node interpolation. This includes
every original size-six source. All other nominal
contributions cancel by exact quadrature and Fubini
after the true signed transpose. Hence all ordinary
order-ten rooted equalities hold.
An independent literal leaf-graft enumeration verifies
the enclosures for all 1,205 conditions through ten,
and separates the first size-eleven failed shape
~~~text
[[][][][][[][][][][]]]
~~~
with normalized residual \(0.000157871306090668\ldots>0\).
This is a diagnostic lower-order entrance only;
no higher-order or unrestricted stage claim is made.

## Replay

Python 3 and python-flint. Set RK_RESEARCH_DIR for a
scratch replay outside the canonical research tree.

~~~sh
set -o pipefail
PYTHONDONTWRITEBYTECODE=1 python3 active.py | cmp - active.log
sha256sum -c MANIFEST.sha256
~~~
