# The nonlocalized incomplete ordinary image has only one or two nonorigin raw positions

**Theorem.** In the aligned real nineteen-stage
ordinary ERK12 full-spread two-escape single-clock
core chart, retain the notation of the
[single-clock core cubic structure](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-cubic/README.md),
and suppose
\[
 Bd=0,\qquad Bv=\beta h+\alpha g,\qquad
 Bw=\eta h+gT_2(c)+\mu\sigma,\qquad
                 \alpha\mu\ne0 .
\]
Here \(B=\operatorname{diag}(b)\), \(g=hA\).
Then necessarily
\[
                      d=d_2e_2 ,
\]
and the set of nonorigin physical positions
with zero ordinary weight consists of literal
stage2 alone, or stage2 and exactly one further
\(h\)-active position. The latter has \(d=0\).
No other nonorigin zero ordinary weight is possible.

If \(h_1=0\), then literal origin is also living,
with \(b_1=1/42\), and \(e_1\in E_6\) has
genuine scalar model \(-(1-X)D_5(X)\).
Thus in this origin-silent orientation
the entire ordinary diagonal \(B\) has precisely
one or two zero entries.
If \(h_1\ne0\), the forward \(h\)-clock
is zero, \(\beta=0\), and \(g\) is identically
zero at every \(h\)-active position.

These are exact necessities on the stated
incomplete image, not a full chart exclusion.
The unrestricted real ERK12 interval remains
**19--20**.
Written exact rank and scalar moment proof,
not a native Lean certificate.

## Proof

The actual flags are
\[
 F_6=\mathbb Rd+vP_3+wP_1,\qquad
 W=\mathbb Rh+gP_2+\mathbb R\sigma,\qquad
 W+WC=\mathbb Rh+gP_3+\sigma P_1 ,
\]
all direct sums, where \(P_j\)
denotes scalar polynomials of degree at most \(j\).
Also \(U=\mathbb Rd\), and
\(h\odot d=g\odot d=0\) from the
[localized cubic census](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-localized-census/README.md),
including its initial universal \(g\odot d=0\) proof.

Since \(\alpha\mu\ne0\),
the four images of \(vP_3\) are
independent modulo \(h\):
they carry the four independent
\(gP_3\) directions.
The two images of \(wP_1\)
are independent of these and
of \(h\), because their nonzero
\(\sigma P_1\)-components are
independent in the actual full
\(W+WC\) flag.
The ordinary image of \(d\)
is zero by assumption.
Thus \(BF_6\) has rank six
and its kernel in \(F_6\)
is exactly \(\mathbb Rd\).

Let \(\mathcal R\) be the
coordinate plane of all
nonorigin physical sites
with \(b_i=0\).
Any column in \(E_6\cap\mathcal R\)
is genuinely pure: its scalar
model is anchored at zero
and all its ordinary moments
through degree five vanish.
Writing the degree-at-most-six
model as \(XR(X)\), the
positive Gram
\(\int_0^1 XR^2=0\)
forces the scalar model zero.
Hence
\[
                    E_6\cap\mathcal R=\mathbb Rd
\]
and has dimension one.

Now evaluate the actual two
ordinary row products at
every raw coordinate:
\[
       g_i=-\frac{\beta}{\alpha}h_i,\qquad
       \sigma_i=-\frac{\eta h_i+g_iT_2(c_i)}{\mu}.
\]
Since \(h\) is localized
at a single numerical clock,
the restriction of every
\(W\)-row to \(\mathcal R\)
is proportional to \(h|_\mathcal R\).
In particular that restriction
has rank zero if \(h|_\mathcal R=0\),
and rank one otherwise,
since \(h\in W\).
As \(E_6=\operatorname{Ann}W\),
the exact dimension of this
raw plane is therefore
\[
     \dim\mathcal R=1+\epsilon,\qquad
     \epsilon=\begin{cases}
       1,&\text{some nonorigin raw site has }h_i\ne0,\\
       0,&\text{otherwise}.
     \end{cases}
\]
Every nonzero \(d\)-coordinate
is nonorigin, raw and
\(h\)-silent. There is at
least literal stage2, since
\(c_2\ne0\) and \(d_2=-c_2^2/2\).
If \(\epsilon=1\), at least
one distinct \(h\)-active
raw coordinate must be counted
as well, and only two total
are available. Thus in both
cases \(d\) is supported
only on physical2.
The only possible extra
nonorigin raw site is
the single \(h\)-active one.
This proves the exact
nonorigin classification.

To treat literal origin,
the same ordinary image
calculation for \(F_5\)
gives rank four, and
\[
                        W=(BF_5)^{\mathsf T}+\mathbb Rh
\]
because the \(vP_2\) images
give the three independent
\(gP_2\) directions modulo \(h\)
and \(Bw\) supplies the
independent fifth complement.
Pure \(F_5\)-columns all
vanish at literal origin.
If \(h_1=0\), therefore,
\(W\) has zero origin
column, so \(e_1\in E_6\).
Exactly the same true
endpoint-model argument of the
[full-image reflected transpose theorem](../erk-weighted-reflected-transpose-order-criterion/README.md)
applies to this axis:
its scalar model \(p_0\in P_6\)
has \(p_0(0)=1\), \(p_0(1)=0\)
(the latter because the actual
\(F_6\)-columns are terminal-zero),
and its moments
\(\int X^j p_0=0\) for
\(1\le j\le5\) by the
origin's clock zero.
Thus \(p_0=-(1-X)D_5\)
from the unique fixed
\(X(1-X)\)-orthogonal factor,
and \(b_1=\int p_0=1/42\).
No inverse of a raw ordinary
weight was used.

If instead \(h_1\ne0\),
its forward support clock
is \(a=c_1=0\).
The actual localized product
\(h\odot v=\chi h\)
has constant amplitude
\(\chi=-\beta(1-a)^2\)
from the core theorem.
Since \(v_1=0\), it gives
\(\chi=0\), hence \(\beta=0\).
Then \(Bv=\alpha g\).
At every \(h\)-active
position the actual
\(v\)-read is \(\chi=0\),
so its \(g\)-read is zero
as well.
This gives the final
origin-active restriction.

No assertion that the
origin-active case can
be eliminated follows
from this rank proof.
