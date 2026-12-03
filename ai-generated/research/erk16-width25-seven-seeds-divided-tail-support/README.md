# The divided quartic contrast charges actual late missing-seed stages

Let an original strictly explicit 25-stage tableau have
ordinary order sixteen over a field with \(16!\ne0\).
Assume \(f_7=7,\ f_8=10\) in rooted grades, seven
numerical reflected seed labels, original blind rank
four, six distinct true contrast labels, nine nonzero
signed \(yb\)-pools, and true contrast at the physical
origin. Assume the actual reflected fit \(Q\) is
quartic. This is a statement about literal original
support, not a complete mixed-pencil exclusion.

## 1. The divided fitted rows and the original port

The
[original rank-four physical chart](../erk16-width25-seven-seeds-rank-four-six-physical-leak/README.md)
earns the actual full \(E_8\) band, the paired
quartic/tertiary fit \((Q,P)\), and the saturated
physical layout of fourteen seed rows, four blind rows,
six distinct contrast rows and terminal. The three
noncontrast nonzero \(yb\)-pools have numerical
labels at roots of \(Q\). They are all seed-only.
At each such label the true pointwise relation
\(y_i b_iQ(y_i)=d_iP(y_i)\) on a physical seed row
with \(d_i\ne0\) also gives \(P=0\) at that label.
Consequently after one common scaling the actual
fit has the form
\[
      Q=M_3(Y)(Y-\xi),\qquad P=\kappa M_3(Y),
\]
with \(M_3\) the monic product of the three missing
labels. Allow \(\kappa=0\) and allow \(\xi\) to
equal a missing label. The actual divided contrast
is
\[
                          L=yb(y-\xi)-\kappa d.
\]
At every original nonmissing site \(L\) has support
exactly where the true \(V=M_3(y)L\) does, since
\(M_3\ne0\) there. Its only possible additional
support is at physical seed rows of those three
missing labels. In particular neither the terminal
nor any blind row is an added source.

The
[paid full-\(E_8\) reverse identity](../erk16-paid-physical-weak-ingress/README.md)
applies to these **divided polynomial inputs**.
At any original true contrast receiver \(i\),
\(d_i=0\) and \(b_i\ne0\), and for every
polynomial \(R\) of degree at most four,
\[
      \bigl(A^{\mathsf T}(R(y)L)\bigr)_i
                     =b_i I_{0,y_i}\bigl(Y R(Y)(Y-\xi)\bigr).
\]
Indeed the two input degrees are
\(\deg(YR(Y)(Y-\xi))\le6\) and
\(\deg(\kappa R)\le4\), exactly the original
reverse/seed transfer budget. The identity uses
these degrees and the full annihilator,
not a premise that the divided pair is still
a genuine fitted pair at the missing seed rows.

## 2. The precise late support claims

Let \(a,b\) be the last and prior actual true
contrast labels, at distinct physical rows
and outside \(\{0,1\}\). For a contrast mark
\(c\), let \(J_c\) be the set of missing numerical
labels with at least one **nonzero physical**
\(L\)-entry at a stage strictly after that
mark. In particular \(J_a\subseteq J_b\).

At the last mark \(a\), let
\(P_a(Y)=\prod_{\alpha\in J_a}(Y-\alpha)\).
This mask kills every actual divided-contrast
source later than \(a\), including any repeated
physical seed copies. Hence all of the following
primitive conditions are genuinely zero:
\[
       I_{0,a}\bigl(Y^{k+1}P_a(Y)(Y-\xi)\bigr)=0,
                      \qquad 0\le k\le4-|J_a|.
\]
If \(|J_a|\le1\), then the number of these
moments exceeds the degree of the nonzero monic
\(P_a(Y)(Y-\xi)\). The \(Y\)-weighted Cauchy
Gram on \([0,a]\), dilated by \(a\ne0\),
makes that impossible. Thus \(|J_a|\ge2\).

If \(|J_b|=2\), then \(J_a=J_b\) has size
two. At the prior mark \(b\), multiply
the same \(P_a\) by \(Y-a\) to kill the
only later true contrast, in addition to the
same two later missing labels. With one more
power \(Y^k\), \(k=0,1\), the mask is still
degree at most four. This gives the two
masked cubic moments of \(P_a(Y)(Y-\xi)\)
at \(b\), in addition to its three unmasked
moments at \(a\). The paid cubic gate of
the reverse-port source, Section 4, excludes
this for distinct nonzero \(a,b\). Therefore
\[
                         |J_b|=3,\qquad |J_a|\ge2 .
\]
Each of the three labels has an actual nonzero
\(L\)-entry after \(b\); none has been counted
from a possibly zero pooled weight or from a
mere numerical clock coincidence. Including
the later true contrast and the terminal
gives physical position at most twenty for
the prior true contrast. The latest has
physical position at most twenty-two.
If \(\kappa=0\), these nonzero support claims
also imply that \(\xi\) is not one of the
three missing numerical roots, since \(L\)
would vanish identically on that fibre.

If \(|J_a|=2\), then the two later missing
labels and \(\xi\) are \(a\) times the three
distinct roots of the monic \(Y\)-weighted
cubic at one, proportional to
\[
                         35X^3-60X^2+30X-4 .
\]
This follows from the first three actual
unmasked moments at \(a\). The remaining
missing label has some nonzero physical
\(L\)-source between the prior and last
true contrast, since it is after \(b\) but
not after \(a\). This paragraph only
identifies that case; it does not infer
anything from a numerical ordering of
the abscissae.
