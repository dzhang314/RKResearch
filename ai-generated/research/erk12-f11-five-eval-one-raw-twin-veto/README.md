# One repeated off-evaluation raw clock cannot repair the F11 attachment

Use the same [physical five-evaluation F11 attachment](../erk12-f11-five-eval-distinct-live-order12-veto)
on any of the four exact dense-six real eleven-stage heads
at any nonzero common dilation. All eight raw ordinary
weights are individually nonzero. The raw clocks have exactly
one two-stage common clock \(q\) and six other distinct clocks,
all avoiding the five literal old evaluation sites.
The two physical twins, in either chronology, may differ
in all actual taps and actuator entries. Their pooled ordinary
weight may be zero. The old weights and strict raw block are
otherwise arbitrary as in the original attachment.

**No tableau in this chart has ordinary order twelve.**
The proof uses the original fibre products, rather than assuming
a physical row is determined by its projected scalar label.
The actual twin rows only become equal at the end of the
proof. More repeats, retained old contacts, and zero individual
raw weights are outside this result.

## 1. Exact projection with one physical twin

Use \(K_5\) for the five old evaluation sites and
\(\ell_s=K_5/((X-s)K_5'(s))\) for the cardinal of each
old bad primitive site \(s=a,b\). Write \(N\) for the monic
polynomial of the **seven distinct raw labels** and
\(w_x=\sum_{i:\,c_i=x}\lambda_i\) for the observed ordinary
raw mass at label \(x\). Here \(\lambda_i\) is the weight
on the original physical raw row. The original low rooted
rank and actuator arguments do not require distinct labels:
the old output is supported at the five literal evaluations,
the scalar rule with weights \(w_x,b_s\) is exact through
degree eleven, and
\[
       \sum_x x^m\alpha_{x,s}=b_s s^m,\qquad
       \alpha_{x,s}=\sum_{i:\,c_i=x}\lambda_i U_{i,s},
                       \quad 0\le m\le5 .
\]
These are the original six pure actuator moments. Interpolating
on seven different labels gives
\[
      P_s(x)=(x-s)N'(x)\alpha_{x,s},\quad
                    P_s\in P_1,\quad P_s(s)=-b_s N(s).    \tag{1}
\]
In fact subtracting consecutive pure moments bounds the
degree by one; the pure constant moment then gives the
evaluation at \(s\). Even \(w_q=0\) **does not** set
\(\alpha_{q,s}=0\).

For an actual covector \(v\) satisfying the rooted eligible
tests of cost \(k=1,2,3\), put \(j=k-1\). The tests are
\[
          v E(K_5P_{5-j})=0,\qquad
          v(s^m E\ell_s+C^m U_s)=0
                               \quad(0\le m\le4-j).
                                                               \tag{2}
\]
All come from genuine safe or single-size-six-child rooted
sources through size \(12-k\), as in the prerequisite proof.
Use the two distinct physical sums
\[
     v_x^\#=\sum_{i:\,c_i=x}v_i,\qquad
     \gamma_{x,s}=\sum_{i:\,c_i=x}v_i U_{i,s}.
\]
In particular the physical products on the two twins are
added **after multiplication**, not inferred from the
ordinary pooled weight \(w_q\). The first part of (2) gives
\(v_x^\#=p(x)/(K_5(x)N'(x))\) with \(p\in P_j\).
Let \(Z_s\in P_6\) interpolate the genuine difference products
\[
                    Z_s(x)=(x-s)N'(x)\gamma_{x,s}.
\]
Subtract consecutive marks in (2):
\(\sum_x Z_s(x)x^m/N'(x)=0\), \(0\le m\le3-j\).
Leading interpolation gives \(\deg Z_s\le2+j\).
Its actual zero mark uses
\(vU_s=-Z_s(s)/N(s)\) and
\(vE\ell_s=-p(s)/(K_5'(s)N(s))\); hence
\[
                       Z_s(s)=-p(s)/K_5'(s).             \tag{3}
\]
These steps used neither a nonzero \(w_q\) nor equality of
the actuator entries at the twins.

Put \(G(x)=w_x K_5(x)N'(x)\) on the label set and
\(Y_s(X)=(X-q)Z_s(X)\). At each of the six singleton nodes,
\(G(x)Z_s(x)=p(x)P_s(x)\) by the two physical product
definitions. Therefore **at all seven labels**, including
the actual twin label,
\[
                 G(x)Y_s(x)=(x-q)p(x)P_s(x).             \tag{4}
\]
This identity does not divide by \(G(q)\), which is zero
when \(w_q=0\). Applying the exact scalar rule to \(K_5Y_sX^m\),
\(0\le m\le3-j\), gives sums of
\((x-q)p(x)P_s(x)x^m/N'(x)\), which are zero by leading
interpolation: the numerator degree is at most five.
The tested polynomial has degree at most eleven.
Using (1), (3), (4) gives
\[
 \int_0^1\ell_s Y_s
    = b_s(s-q)Z_s(s)
       -\frac{(s-q)p(s)P_s(s)}{K_5'(s)N(s)}=0 .
\]
Together, these give
\[
             Y_s\perp (K_5/(X-s))P_{4-j}.                \tag{5}
\]
If \(p\ne0\) and \(P_s\ne0\), \(Y_s\ne0\), since \(pP_s\)
cannot vanish at all six singleton labels. If \(P_s=0\),
\(Z_s\) vanishes at all six singletons and thus is zero
as a polynomial, giving \(p(s)=0\) by (3).
If \(p=0\), both \(Z_s=0\) by the same six singletons.
Then both original \(\gamma_{q,s}=0\), without dividing by
either twin product. If the anti-twin part of \(v\) is
nonzero, it has coefficients \(\xi,-\xi\) on the two
rows, and therefore their two actual actuator entries
must each be equal.

There is a sharper version once the two actuators **are**
equal on the physical twins. Then the identity
\(G(x)Z_s(x)=p(x)P_s(x)\) holds also at \(q\), since
both \(\gamma_{q,s}=v_q^\# U_{q,s}\) and
\(\alpha_{q,s}=w_q U_{q,s}\). It holds even at \(w_q=0\).
Using \(Z_s\) in place of \(Y_s\), the smaller degree
pays one more moment directly:
\[
      \int_0^1 K_5Z_sP_{4-j}=0,\qquad \int_0^1\ell_s Z_s=0,
      \qquad Z_s\perp (K_5/(X-s))P_{5-j}.                \tag{6}
\]
The numerator \(pP_s X^m\) still has degree at most five
for \(m\le4-j\), and the true integrated degree is at
most eleven.

## 2. Paid determinant consequences

The prior first and two-site marked resultants are nonzero
on all four exact heads, uniformly over the real dilation.
The following consequences of (5), (6) use them with
their actual polynomial hypotheses.

* At cost one, \(p\) is constant. A nonzero \(p\) has some
  \(P_s\ne0\), giving \(Y_s\in P_3\) orthogonal to
  \((K_5/(X-s))P_4\). This forces the two noncommon first
  determinants zero at once. Thus \(p=0\).
* At cost two with equal twin actuator entries, the same
  argument applies to \(Z_s\in P_3\) by (6); if both
  \(P_s\) vanish, the affine \(p\) has both roots \(a,b\)
  and is already zero.
* At cost two with a physical terminal singleton at 1 and
  \(v\) zero there, or with twin clock \(q=1\), each
  \(Y_s(1)=0\). At cost three with equal actuator entries,
  a physical terminal singleton at 1, and \(v\) zero there,
  each \(Z_s(1)=0\) and \(p(1)=0\).
  In either case the respective polynomial \(Q\) (either
  \(Y_s\) or \(Z_s\)) is in \(P_4\), is divisible by \(X-1\),
  and is orthogonal to \((K_5/(X-s))P_3\), forcing the
  marked determinant at each active \(P_s\). If both \(P_s\)
  vanish, the affine \(p\), or quadratic \(p\) vanishing at 1,
  would have too many distinct roots. Thus nonzero \(p\)
  produces at least one active \(P_s\).

For the potentially inactive other site \(t\) in the last
case, we have \(p(t)=0\) and \(b_t=0\).
For the same nonzero \(Q\) let \(H\in P_6\) interpolate
\[
              w_x(K_5/(X-t))(x)N'(x)Q(x)
\]
over all seven labels. Then \((X-t)H-[X^6]H N\) equals,
respectively, \((X-q)pP_s\) or \(pP_s\) on the seven nodes.
Both sides have degree at most six, so equality is exact
and evaluates at \(t\) to \([X^6]H=0\).
This coefficient is \(\int (K_5/(X-t))Q\) by the scalar
rule and \(b_t=0\). The known \(K_5P_2\) moments give
the missing marked determinant. Thus both marked
determinants vanish, contrary to the prior noncommon
resultant. This proves \(p=0\) in the third bullet as well.
This argument permits a zero pooled twin mass throughout.

## 3. Physical chronology and the actual strict fusion

Write \(T=1-X\), \(B\) for the actual strict raw block, and
\(\delta_j=\lambda T^jB-\lambda T^{j+1}/(j+1)\) for
\(j=0,1\). The true marked unary output equations imply
that these annihilate the actual \(f_\tau=E h_\tau+e_\tau\)
for all \(7\le|\tau|\le11-j\), not just eligible ones.
Here \(h_\tau\) is the nominal minus old decoded polynomial
and \(e_\tau\) the true raw derivative deviation. Briefly,
the exact unary identity is
\[
 f_{[\tau]}=B f_\tau+F(h_{[\tau]}-Ih_\tau),\qquad
 F(h)=Eh+\sum_s U_s h(s).
\]
At a bad old site the bracket value is the actual primitive
discrepancy on the child. It vanishes at the other three
true old sites. Through order twelve the marked scalar
rule and pure actuator moments turn the other terms into
their continuous integral, and
\(\int T^j Ih=\int T^{j+1}h/(j+1)\).
The two original marked output equalities then give
\(\delta_j f_\tau=0\). Equivalently the marks are finite
linear combinations of actual leaf additions; the old
ordinary output sees only literal evaluation sites.

By the cost-one result, \(\delta_0\) is supported in the
anti-twin direction. Suppose a nonzero \(\delta_j\) is
supported there. It forces both twin actuator values equal
by section 1. The function \(F(h)\) now has equal entries
at the two raw twins for every polynomial \(h\). The true
unary identity and \(\delta_j f_{[\tau]}=0\) show that
\[
      L=B_{\mathrm{earlier},:}-B_{\mathrm{later},:}
\]
annihilates the eligible \(f_\tau\) through size \(10-j\).
Thus \(L\) satisfies (2) with cost \(j+2\).
This reasoning uses the original unary child, before
any pooling of its physical reads.

There are three physical terminal cases.

* **A terminal singleton.** Its nonzero weight and
  \(\delta_0=0\) there force clock 1. The cost-two
  singleton-terminal consequence shows \(\delta_1\)
  is anti-twin. It is nonzero: the physical penultimate
  donor has a different clock and live weight, and its
  only possible receiver is the zero-reflected-clock
  terminal. Now \(L\) passes cost three and is zero at
  the raw terminal by strictness of the two earlier
  rows. The equal-actuator cost-three consequence shows
  \(L\) is anti-twin.
* **The terminal is a twin with \(q\ne1\).** Here
  \(\delta_0\) at the terminal is
  \(-\lambda_{\rm terminal}(1-q)\ne0\). It is anti-twin,
  so the actual twin actuators agree and \(L\) passes
  cost two. The sharper equal-actuator result makes \(L\)
  anti-twin.
* **The terminal is a twin with \(q=1\).** The marked
  cost-two consequence using \(Y_s(1)=0\) makes
  \(\delta_1\) anti-twin; its terminal entry is zero,
  so both twin entries are zero. But the latest other live
  donor cannot have clock 1 and every later receiver is
  at the twin clock 1. Its actual \(\lambda TB\) is zero
  and its canonical \(\lambda T^2/2\) nonzero, a contradiction.

In the first two cases, \(L\) has zero entry at the **later**
twin: this is a strictly forbidden later read in the earlier
row and the diagonal zero of the later row. As \(L\) is
anti-twin, its earlier twin entry is therefore also zero, and
\(L=0\) on the entire raw block. So both padded original
incoming rows are equal, since their physical clocks, both
actuator entries, and all their raw taps are equal.
They can be merged literally: delete the later duplicate,
add its output mass to the earlier twin, and add all reads
of the deleted stage to reads of the earlier one. These
changes preserve explicit chronology and every elementary
weight by the rooted recursion. This would be an eighteen-stage
real order-twelve ERK, contrary to the
[separately established real floor](../erk12-eighteen-real-coverage-join/PROOF.md).

## Replay

The packet pins the original exact determinants and
independently exercises the original fibre product with
nonzero individual weights but zero pooled twin weight,
including a nonzero pure actuator mass there. It also
checks the degree ledger, inactive-site polynomial
evaluation, and literal transfer of both reads and output mass
through all 7,813 rooted shapes in a rational merge control.
That small control is not an order-twelve tableau.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

Use Python 3 and SymPy, and set RK_RESEARCH_DIR for an
out-of-tree replay. This is a written scoped result, not a
global bound or native Lean theorem.
