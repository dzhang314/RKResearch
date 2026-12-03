# Complete rank-four five-contrast dispatch in the seventh-seven chart

Let an original strictly explicit 25-stage tableau have ordinary
order sixteen over a characteristic-zero field or a field of
characteristic \(103\). Suppose \(f_7=7,\ f_8=10\) in rooted
grade (rooted size minus one), with exactly seven numerical
reflected seed labels and original nonorigin blind rank four.
Then the actual quartic fit cannot have exactly five numerical
contrasts. This dispatch treats repeated physical contrast labels,
a dead, seed, or contrast origin, and one extra original live
zero-seed row. It does not treat six or seven contrast labels or
give an unrestricted stage floor.

## 1. The original budget and the eight-pool exit

Write \(y=1-c,\ C=\operatorname{diag}(c)\),
\(d=2A^{\mathsf T}(yb)-y^2b\), and let \(o,t\) be the
physical origin and terminal. The
[full-eighth census](../erk16-width25-full-eighth-lower-middle-census/README.md)
earns \(f_5=5,f_6=6\), the original full \(E_8\) band,
the live zero-seed terminal at \(y_t=0\), the actual base
pair \((Q,P)\) with \(Q\ne0\) and degree bounds \((4,3)\), and
its true contrast
\(V=ybQ(y)-dP(y)\). The true \(F_5\) pair and its first
clock mark are those supplied by the single pure advance.
Write \(\mathcal H\) for the four-dimensional compensated
nonorigin blind carrier.

There are \(m\ge14\) physical seed rows, since each of their
seven signed numerical \(d\)-pools is zero. Five distinct
contrast labels require at least five physical rows;
\(m+4+5+1_t\le25\) gives \(m\in\{14,15\}\).
The [original clock-span rank](../erk16-width25-seven-seeds-seventh-seven-blind-outside/README.md)
gives \(\dim(F_7+CF_7)=8\), with seed restriction of rank
\(\min(5,s)\) for \(s\) the number of seed labels with \(Q\ne0\).
Its seed kernel lies in \(\mathcal H\), so \(s\ge4\), leaving
at most three numerical seed labels at roots of \(Q\).

Let \(M\) denote the five true numerical contrast labels.
At all of them \(Q\ne0\). Except at these labels, a nonzero
signed \(yb\)-pool forces \(Q=0\): sum the true fit over the
seed rows of that fibre, use their zero signed \(d\)-pool,
and note that any zero-seed off-contrast live contribution
has \(Q=0\) by the definition of \(V\). A nonzero pool
supported only by seed rows therefore occupies one of at
most three such seed labels.

There are at least eight nonzero \(yb\)-pools by the paid
anchored scalar Cauchy Gram. If \(m=15\), the count
\(15+4+5+1=25\) forces five distinct physical contrasts,
with no extra living zero-seed or dead-origin row.
If \(m=14\), a sixth physical contrast row or a dead
physical origin uses the only remaining position.
In any of these saturated cases there are at most five
nonzero pools from \(M\) and at most three other ones, so
there are exactly eight and every label in \(M\) is among
them. This logic also forces a nonzero pooled weight at a
repeated contrast label, without merging its physical rows.

In the only other case \(m=14\), there are five distinct
physical contrasts and one original extra row. Any such
row not already accounted for as origin, seed, contrast,
blind, or terminal must have \(d=0,\ yb\ne0,\ Q(y)=0\);
the original origin itself may be this type if it is live,
zero-seed, and not in contrast. At the five distinct contrast
labels, each unique off-seed contribution is nonzero and the
seed contribution is zero since \(Q\ne0\). Thus all five
labels in \(M\) are still nonzero pools. This case has at most
nine pools: outside \(M\), at most three seed-only pools and
one further numerical pool can come from the one extra live
row. More generally, there are at most four such labels
because they are distinct roots of \(Q\).

In **every eight-pool case**, the monic pool hull is
\(J_8+uJ_7\) for weight \(Y\), by the original paid \(yb\)
moments. Its three noncontrast labels are three distinct
roots of \(Q\). Take \(a,b\) to be the latest true contrast
and the previous *different* true contrast in strict
physical order. They are distinct nonzero roots of the
hull. The two last reverse primitives at \(a\) and the
prior \(Y-a\)-masked read at \(b\) are paid by the
[actual \(E_8\) reverse port](../erk16-paid-physical-weak-ingress/README.md).
The mask kills every later true contrast even if there are
physical repeats at \(a\). Thus precisely
\[
 I_{0,a}(YQ)=I_{0,a}(Y^2Q)=I_{0,b}(Y(Y-a)Q)=0
\]
hold at the two original marks. The three missing roots
divide both \(Q\) and the hull after removing \(a,b\).
Apply the compact **scalar** statement of the
[characteristic-103 packet](../erk16-width25-seven-seeds-rank-four-five-dead-origin-103/README.md)
and its
[characteristic-zero lift](../erk16-width25-seven-seeds-rank-four-five-dead-origin-charzero/README.md).
Their scalar proofs require no premise that the physical
origin is dead. The displayed bridge earns their input
also in the \(m=15\) and repeated cases.

## 2. Nine pools and a nonzero \(Q(1)\)

Nine pools force \(m=14\), five distinct physical contrasts,
and an extra live off-contrast zero-seed row, not an extra
dead origin. All four distinct noncontrast pool labels
are roots of \(Q\), so \(Q\) has exact degree four and
those are all its roots. If \(Q(1)\ne0\), the physical
origin cannot be seed since the actual pure lift vanishes
there; it cannot be dead by the physical budget. As
\(y_o=1\), it is live and \(V_o=y_ob_oQ(1)\ne0\).
Thus it is the true first contrast. Its four other true
contrast labels are distinct and outside \(\{0,1\}\).

Write \(Z_4\) for the monic factor on these four labels.
The degree-nine monic pool hull is proportional to
\((Y-1)QZ_4\). The original \(yb\) moments therefore
give the six scalar equations
\[
           I_{0,1}(Y(1-Y)QZ_4Y^j)=0,\qquad 0\le j\le5.
\]
The two latest reverse stops are at the true distinct
nonendpoint labels, with the same three equations as
in Section 1. These are exactly the scalar hypotheses of
the
[reverse-only \(103\) exit](../erk16-width25-five-contrast-reverse-only-103/README.md)
and its
[exact characteristic-zero version](../erk16-width25-five-contrast-reverse-only-charzero/README.md).
Their earlier physical seed hypotheses are not used here.

## 3. Nine pools and \(Q(1)=0\): pad a polynomial, not a stage

Now the noncontrast pool labels are exactly \(1\) and
three distinct internal labels \(z_1,z_2,z_3\) outside
\(\{0,1\}\). Write \(Q=(1-Y)L\); all three \(z_i\) divide
the actual cubic \(L\). Remove the endpoint \(1\) from the
nine-pool hull. The resulting monic \(F\) is of degree
eight and belongs to the beta pencil
\(\operatorname{span}(J_6,J_7,YJ_7)\) for weight \(Y(1-Y)\),
by the first six paid beta moments. Its roots are the five
actual contrasts and these three \(z_i\).
For the scalar moment test only, put
\[
                   Z_6(Y)=(Y-z_3)\prod_{\alpha\in M}(Y-\alpha).
\]
It is a degree-six polynomial having all five true contrast
roots and one additional root of \(L\); it is not a new
contrast row or a replacement chronology. The other two
\(z_i\) still divide \(L\) and are outside the two actual
latest contrast labels.

We earn the first-forward determinant on the **same**
quartic \(Q\). Let \(U=F_5\cap\mathcal H=F_6\cap\mathcal H\),
the invariant rank-three kernel of the true single fifth
clock advance. The actual \(F_5\) lift \(w\) of \(Q\) has
\(Cw\in F_5\): the \(YQ\) lift differs from \(yw\in F_6\)
by a vector in \(U\). Hence \(C^2w\in F_6\).
Let \(\lambda\) be the forward clock eigenvalue on the
one-dimensional \(\mathcal H/U\). Put
\(q(X)=Q(1-X)\) and \(\theta=q(c)-w\). Then \(\theta\)
vanishes on all seed rows by the actual trace. At the
extra live zero-seed row, \(q(c)=0\) because its numerical
clock is a root of \(Q\); \(w=0\) there because \(w\in F_5
\subset F_7\) vanishes at every live zero-seed coordinate
by the original \(E_8\) axis pairing. If that row is the
physical origin, the same zero also follows from
\(q(0)=Q(1)=0\) and pure anchoring. The physical origin
cannot be an earlier true contrast here, since \(Q(1)=0\).
Thus after subtracting the terminal-compensated
representative of the blind reads of \(\theta\), the
only possibly supported rows are the true contrasts and
the terminal.

The masks \(X-\lambda\) and \(X(X-\lambda)\) send that
blind representative to \(U\), whose actual advance
is in \(F_6\) and vanishes at the true live zero-seed
receivers. At the first true contrast all other possible
supported rows are later. The primitive corrections after
these two masks lie in \(F_7\) since \(w,Cw\in F_5\),
\(C^2w\in F_6\) and \(\deg q\le4\); they also vanish at
that receiver. In reflected notation \(D_j(x)=
I_{x,1}(Y^jQ)\), this gives
\(D_0D_2-D_1^2=0\) at the first true contrast clock,
with no division by \(D_0\) or assumption on the
extra stage's physical position.

We can now apply only the four **scalar** forms of the
[nine-pool seed-origin proof](../erk16-width25-seven-seeds-rank-four-six-contrast-nine-pools-seed-origin/README.md):

* The original last and prior contrast clocks \(a,b\)
  are outside \(\{0,1\}\), distinct, and satisfy its three
  reverse rows on \(L\). The divided beta hull contains
  \(z_1,z_2\), giving both missing-root resultant coefficients.
* The padded \(Z_6\) vanishes wherever the original \(V\)
  is nonzero. The original contrast-moment law, tested
  with \(Z_6Y^j\) of degree at most ten, therefore gives
  all five \(I_{0,1}(Y(1-Y)LZ_6Y^j)=0\), \(0\le j\le4\).
  This is exactly the Hankel determinant \(\Delta\),
  since division of \(Z_6\) by the last two actual
  roots has degree four.
* The first true contrast is neither \(a\) nor \(b\)
  and is not the endpoint. Its forward determinant,
  after the same exact endpoint factor, gives the
  remaining resultant \(G\).

All local rank-loss, independent outer evaluations and the
both-\(J_7\)-roots case are included by that same scalar proof.
No six-physical-contrast, seed-origin, or nonexistent stage
hypothesis is invoked in this scalar transfer. Hence nine
pools fail in both domains as well.
