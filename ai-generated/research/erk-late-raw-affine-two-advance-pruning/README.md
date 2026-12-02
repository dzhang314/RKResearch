# Delayed-error pruning with two genuine advance refunds

**Reusable result.** Let \(A,b\) be any strict explicit Runge–Kutta
tableau over a commutative unital ring. Use rooted grade equal to
size minus one. At some physical stage \(j\), let the actual
row \(r\) have the form
\[
                     r=e_j^{\mathsf T}
                        -\sum_{i<j}\alpha_i e_i^{\mathsf T},
                       \qquad \sum_{i<j}\alpha_i=1 .
\]
Suppose \(r\) annihilates every actual Butcher weight vector
through grade \(k\), and \(b_j=0\). Redirect the outgoing taps of
\(j\) to its earlier proxy as indicated by the coefficients, then
delete \(j\). The retained rooted vectors agree through grade
\(k+1\); their first two possible error spaces are stated below.
In particular the deletion preserves all elementary weights
through order \(k+4\) if
\[
                      bAe_j=bA^2e_j=bCAe_j=0 .
\]
It preserves them through order \(k+3\) with just \(bAe_j=0\).
This does not assume any same-clock peers are individually equal
or any higher order for the shortened tableau.

**Application.** In any aligned real order-twelve tableau
\(bA=bY,\ Y=I-C,\ C=\operatorname{diag}(A\mathbf1)\), a
physical raw \(j\) admitting such an original earlier proxy
through \(E_8\) can be deleted if the actual second adjoint
\(h=2bYA-bY^2\) has \(h_j=0\).
In the residual protected solitary \((r,q)=(5,3)\) rank-sixteen
stage-fifteen chart, this applies to the other redundant
\(j=16\) or \(17\). It forces \(b_j\ne0\) or \(h_j\ne0\).
If \(\dim E_9=17\) there, \(j\) must be actually scored.

## 1. Exact construction and numerical error spans

Let \(\pi\) restrict columns to the retained ordered indices.
Let \(\iota\) fill the deleted coordinate by the actual proxy
\(\sum_{i<j}\alpha_i x_i\), leaving the other values intact.
Then \(\pi\iota=I\), \(\iota\pi=I-e_j r\), and
\(\iota\mathbf1=\mathbf1\).
The shorter matrix and score row are
\[
                            A'=\pi A\iota,\qquad b'=b\iota .
\]
They are a genuine strict tableau: the old column \(j\)
only fed later rows, and every redirected tap now goes
to an index strictly before \(j\), hence before the same
receiver. Since \(\iota\mathbf1=\mathbf1\), the actual
new clock is \(c'=\pi c\), \(c=A\mathbf1\); put
\(C'=\operatorname{diag}(c')\).
The raw condition gives \(b'\pi=b\) exactly.

Write \(t=\pi A e_j\), supported on actual indices
after \(j\), with their retained positions. For any
original full column \(x\), the strict advance relation is
\[
                     A'\pi x=\pi A x-t\,r x .                   \tag{1}
\]
Let \(\varepsilon(u)=\Phi_{u}(A')-\pi\Phi_{u}(A)\)
be the error for the genuine rooted tree \(u\).
A unary extension has the exact recursion
\[
              \varepsilon([u])=A'\varepsilon(u)
                                      -t\,r\Phi_{u}(A)
\]
by (1). A rooted sum acts by entrywise multiplication,
and \(\pi\) commutes exactly with that multiplication.
A grade-zero factor is the constant and can be omitted
from any product argument.

These recursions give the following precise windows.

* Through grade \(k+1\) all errors are zero. At a unary
  root the child is within grade \(k\), so its genuine
  original \(r\)-read is zero, and its own error is zero
  by induction. At a nontrivial rooted sum all factors
  have smaller grade and are exact. This includes grade
  nine in the stated application.
* At grade \(k+2\) an extension of a grade-\((k+1)\)
  child introduces at most a scalar multiple of \(t\).
  Every nontrivial product still has factors exact
  through grade \(k+1\), so introduces no error.
* At grade \(k+3\) a unary root has a child error in
  \(\text{span}(t)\) and a new direct error in
  \(\text{span}(t)\) from its arbitrary original
  \(r\)-read, giving the span of \(t,A't\).
  At a nontrivial rooted sum the only possible inexact
  factor has grade \(k+2\), with the other factor of
  grade one. The latter is the actual unchanged
  retained clock \(c'\), so the error is in
  \(\mathbb R C't\). Products of factors of grade
  at most \(k+1\) are exact. Thus there is no unaccounted
  product of two inexact factors.

In a general ring the scalar multiples and spans
above are taken over that ring. Since \(t\) is supported
strictly after \(j\), its earlier proxy read is zero and
\[
               \iota t=Ae_j,\qquad \iota C't=CAe_j .
\]
Consequently the actual final reads are
\[
                 b't=bAe_j,\qquad b'A't=bA^2e_j,\qquad
                 b'C't=bCAe_j ,
\]
using \(b\iota\pi=b\) at the middle equality.
Thus the stated weighted hypotheses kill exactly the
possible errors in the two extra windows. Together
with \(b'\pi=b\) this proves every elementary-weight
claim on the actual shorter tableau. No claim of
numerical equality in the two high windows is needed.

## 2. Original aligned order-twelve consequence

In the real aligned situation with \(b_j=0\),
\[
        bAe_j=0,\qquad bA^2e_j=\tfrac12 h_j,\qquad
        bCAe_j=-\tfrac12 h_j .
\]
Indeed \(bA^2=bYA\), \(bY^2e_j=0\), and
\(bCA=bA-bYA\). With \(k=8\), all grade-ten and
grade-eleven errors from §1 are therefore invisible
at the original weights whenever \(h_j=0\).
With \(k=9\), only the first error window is needed
for order twelve, so the raw \(bA\) refund alone suffices.

For the
[solitary five-head physical chronology](../erk12-nineteen-five-head-solitary-failure-chronology/README.md#2-exact-late-index-consequences-for-the-solitary-case)
with \(q=3,\ \dim E_8=16,\ j_4=15\), the fourth
and fifth fixed failures and the literal unit are
independent increments of the actual local feature
carrier \(\mathcal H=K^\perp\); there are exactly two
later redundant stages, physical18 and one \(j\)
of 16 or 17. Redundancy of \(j\) means its actual
\(\mathcal H\) coordinate read is a linear combination
of earlier reads on the same clock, because the
carrier decomposes by the original clock fibres.
The resulting \(r\) is in \(K\); its coefficients
sum to one since \(\mathbf1\in\mathcal H\).
Now \(K\subset\operatorname{Ann}(E_8)\) at rank
sixteen, from the actual two-clock-mark spread.
Consequently \(b_j=h_j=0\) would give a genuine
eighteen-stage order-twelve tableau, contradicting
the [real nineteen-stage floor](../erk12-eighteen-real-coverage-join/PROOF.md).
In particular, if \(h\) is at a single numerical
clock different from this redundant stage's clock,
the redundant stage cannot be raw.

If the actual \(E_9\) has rank seventeen, it is
exactly \(\mathcal H\), because the genuine third
clock spread of \(E_6\) lies in \(E_9\) and has
annihilator \(K\) at \(q=3\). Thus \(r\) kills
\(E_9\) and any raw \(j\) would be removable by the
one-refund window. This leaves a scored \(j\) or,
at rank eighteen through grade nine, a raw
\(j\) with \(h_j\ne0\). Neither residual case is
excluded by this pruning argument.

This is written rooted induction; no native theorem,
new arithmetic receipt, or change to the general
real **19–21** interval is claimed.
