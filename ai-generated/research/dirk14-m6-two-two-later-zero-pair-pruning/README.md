# Real DIRK14 M6: an actual grade-seven duplicate cannot have a later zero-weight, zero-M5 raw

**Exact result.** Take an original real ordinary lower triangular
19-stage order-14 RK tableau in the original full-\(E_{11}\)
\(M_6\) gain. Suppose \(i<j\) are two physical forward raws
with \(e_i^{\mathsf T}-e_j^{\mathsf T}\in U_r\), and that
\(b_j=0\) and every actual \(M_5\) covector is zero at
raw \(j\). Then a literal ordinary 18-stage order-14
tableau can be extracted, contradiction. In particular
for \(k=z=2\) with \(q,bw\) numerical pools live, this
excludes a later zero ordinary weight on an actual
reverse-axis duplicate pair off the \(d\)-support
in the saturated case, or at an escaping fourth.
It does not remove a live later raw, a zero earlier
raw, a nonclass block, or the entire \((2,2)\) cell.

## 1. Every paid short one-hole context kills the invisible raw

Use the [original full flags](../dirk14-width-nineteen-full-eleven-dispatch/README.md).
Use grade \(n-1\) for the stage elementary vector
of an \(n\)-vertex rooted tree. Let \(E_a\) be the
actual stage-vector space through grade \(a\),
\(F_a\) its anchored pure defects, and
\(M_a=\operatorname{Ann}E_{13-a}\).
In particular \(U_r\subset M_6=\operatorname{Ann}E_7\).
For scalar clock polynomials \(P_a(c)\) put
\[
                         {\cal L}_a=bP_a(c)+M_a .
\]
For the elementary degree bookkeeping at \(a=0\)
take \(M_0=\operatorname{Ann}E_{13}=0\).
For \(a+r\le5\) one has
\[
     E_r\cdot{\cal L}_a\ \subseteq {\cal L}_{a+r},
       \qquad A^{\mathsf T}{\cal L}_a\ \subseteq{\cal L}_{a+1}
       \quad(a+1\le5).
\]
These right-hand spaces refer to the original
covectors. The first inclusion uses the actual
rooted product \(E_r E_{13-a-r}\subset E_{13-a}\);
and \(bP_a F_r\) belongs to \(M_{a+r}\) by
the true total-grade 13 pairing with one pure
factor. More explicitly, each actual defect
has zero scalar model; multiplying it by the
other genuine scalar and rooted factors at
that total grade still gives zero scalar model,
hence zero ordinary read. The remaining
ordinary scalar product lies in \(bP_{a+r}\).
The second inclusion for \(M_a\) follows by
duality from \(A E_{12-a}\subset E_{13-a}\).
For the ordinary scalar part it is exactly
the true integration-by-parts identity
\[
     A^{\mathsf T}(b p(c))
       -b\!\left(\int_{c}^{1}p(t)\,dt\right)\in M_{a+1}.
\]
One can check it by pairing with \(E_{12-a}\):
the genuine scalar models give ordinary
integration by parts, and the pure tests
vanish at the stated total grade. This
does not use a higher projected strip.

A one-hole context with ordinary read starts
at \(b\), descends by transposed \(A\)-advances
and coordinatewise multiplications by actual
sibling factors. Each advance costs one;
each weight factor costs its true stage
grade (already including any child-edge
advance). By the two inclusions all such
ordinary-read covectors of cost at most
five lie in \(bP_5(c)+M_5\), since
the filtration is nested. They vanish at
the **literal raw \(j\)** under the claimed
hypotheses. This includes an \(A^{\mathsf T}\)
step at the final outer edge into the hole;
it is not a claim about cost six.

## 2. A true physical column substitution preserves every elementary weight

Set \(e=e_i^{\mathsf T}-e_j^{\mathsf T}\).
On the full coordinates form
\[
             \widehat A=A(I+e_j e),\qquad \widehat b=b .
\]
This sends the original column \(j\) to the
earlier column \(i\) and sets column \(j\) to
zero. Because \(i<j\) and \(A\) is lower
triangular, \(\widehat A\) is lower
triangular as well. The matrix \(e_j e\)
here is an outer product, not a new stage
coordinate or a reverse projection.
The literal row \(j\) can now be dropped
without changing any elementary weight:
no retained stage depends on its zero
column and \(b_j=0\).

It remains to check that \(\widehat A\)
keeps all original elementary weights
through order 14. Since \(e\) kills
\(E_7\), the stage vectors agree through
grade eight: every child factor at those
grades has an original input of grade at
most seven, so the new edge term
\(A e_j e(\Phi)\) is zero, and induction
preserves the scalar and all other factors.
In comparing any stage vector of grade
at most 13, a rooted product therefore
has room for at most one changed child
factor, since a changed factor costs at
least nine. Thus one can expand each
difference along a single path using
only original sibling vectors and
\[
 \widehat A\,\widehat\Phi-A\Phi
       =A(\widehat\Phi-\Phi)+A e_j\,e(\widehat\Phi).
\]
An outermost substitution term has
the fixed vector \(A e_j\) multiplied
by the scalar \(e(\widehat\Phi)\).
That scalar is zero on child grades
at most seven; otherwise its child
cost is at least eight. The ordinary
context including this last \(A\)
has cost at most \(13-8=5\).
Its actual coefficient on \(e_j\)
is therefore zero by §1. Any deeper
changes inside the child need not be
estimated. Thus all differences in the
ordinary read vanish through order 14.
Deleting the zero column and weight
gives the promised real ordinary
18-stage tableau, contradicting the
[unconditional ordered-field floor](../../lean/DIRK-ORDER-FOURTEEN.md).

## 3. The literal check in the remaining M6 (2,2) cell

In original \(k=z=2\), let \(d\) be the
actual local cubic and \(r=q+\alpha e_0\)
the actual \(M_4\) head, with \(e_0\)
an independent reverse axis. The true
[original reverse flags](../dirk14-m6-original-low-core-exits/README.md)
give \(M_4=\mathbb R d+\mathbb R r\) and
\(M_5=\mathbb R d+rP_1(c)\).
At \(f_5=4\), \(w,Cw\in F_5\), so
\(bw,bCw\in M_5\). Comparing the
pooled \(q\)-coefficients of those
two real products on the at least
eleven nonzero \(q\) pools proves
\(bw=\lambda r+\gamma d\), since the
affine \(r\)-multiplier remains affine
after multiplication by \(c\).
Here \(\lambda\ne0\) from live
ordinary \(bw\) pools. At an escaping
fourth instead use the actual
\(X=w+u\in F_4\) with \(bX\in M_4\);
its ordinary pools equal those of
\(bw\) since \(bu\in U_r\) by the
[shared Gram result](../dirk14-m6-two-two-live-bw-gram-formal-clean-profile/README.md)
and the actual clock-local core.
Thus \(bX=\lambda r+\gamma d\) with
\(\lambda\ne0\) in that case too.

If \(j\) lies off the physical support
of \(d\), either identity gives
\(r_j=0\) from \(b_j=d_j=0\).
It follows that all of \(M_5\)
is zero at \(j\). Hence a literal
difference of two physical raw
selectors in \(U_r\) cannot have
that later ordinary-zero raw.
For a separate two-carrier \(e_0\)
axis this means its later member is
ordinary-live in these charts;
its earlier member may still be
zero. It also applies at a shared
reverse clock if the physical
\(d_j=0\) and the actual difference
is present. No full class algebra,
coordinate positivity, or
higher-grade agreement than \(E_7\)
is needed.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

Both modes independently check the context
degree ledger and a literal synthetic lower
triangular substitution at its exact order
cutoff (agreement through 14, first tall
failure at 15). The synthetic matrix is not
an order-14 tableau. The mathematical
deletion and original case interfaces are
proved above. No Lean compiler is used.
