# Actual first-five taps close the full-cyclic length-four ERK12 width-nineteen chart

**Result.** Consider real strict width nineteen, ordinary rooted
order twelve, true \(f_5=5,f_6=6\), nonaligned \(\ell=bA-b(I-C)\ne0\),
and full cyclic \(W=L_5=\ell P_5\). Then the actual forward head
length \(r=4\) is impossible. The two possible quartic ranks are
closed separately. This uses original rows 2–5, not the first five
living scores or rows of a shortened tableau. The surviving full
cyclic cases have \(r=2\) or \(r=3\). Other cyclic ranks, noncyclic
adjoints, and the unrestricted real **19–21** interval are not
resolved by this result.

Use grade equal to rooted size minus one. From the
[literal raw-core theorem](../erk12-nineteen-minimal-sixth-cyclic-core/README.md)
the only surviving \(r=4\) case has
\[
      U=\mathbb R e_2,\quad b_2=\ell_2=0,\quad
      d=Ac-c^2/2=d_2e_2,\quad f_3=2,\quad
      F_5=U+wP_3,\quad F_6=U+wP_4 .
\]
Gauge \(w_2=0\); also \(w_1=0\) by pure anchoring.
There are at least six distinct effective head labels and
at least seven \(\ell\)-active labels. No local row lies
in \(W\), and every physical head read is \(\ell\)-active
as established in that theorem.

A pair of **literally identical actual incoming rows**
at different physical positions is impossible. Their
values agree at all rooted grades by the original row
formula, and the later can be deleted by pooling its
weight and redirecting any descendant use to the earlier
row. Strictness is preserved, because the earlier row
precedes every descendant of the omitted row. This would
give an original ordinary order-twelve tableau on
eighteen stages, contrary to the already proved real floor.
No mere clock equality is used for this deletion test.

The true \(c_2\ne0\) follows. Off row 2 the exact
quadratic defect is zero, so
\(A_{32}c_2=c_3^2/2\). If \(c_3=0\), then
\(A_{32}=A_{31}=0\), a literal duplicate of origin.
Let \(v=Ad\); thus \(v_3=A_{32}d_2\ne0\), while
\(v_2=0\). Therefore \(F_3=\langle d,v\rangle\).
Its two genuine clock shifts through grade five
imply \(v=wR(c)\) for a nonzero affine-or-constant
\(R\); there is no \(U\)-term since \(v_2=0\).
Also
\[
                         \ell\odot v=\ell P(c),\qquad\deg P\le4.
\]
Indeed both \(\ell\odot v,\ell\odot Cv\) are in \(W\)
by the genuine grade-one row test times the actual
grade-three/four column times \(E_6\).
Comparing their single shift on at least seven
\(\ell\)-labels removes the degree-five term.
Thus all actual \(\ell\)-active reads of \(v\)
are \(P(c_i)\), including whenever raw.
In particular two nonzero \(v\)-reads at the same
clock cannot differ.

## 1. Quartic rank three: the first five actual rows

Normalize \(c_2=1\) **only for the following homogeneous
actual low-stage equations** by dividing the tableau
and clocks by the original \(c_2\). This preserves
the numerical span of every true pure profile, since
each rooted homogeneous discrepancy is scaled by a
unit. No ordinary order of the rescaled tableau or
rescaled first backward row is asserted. In this
paragraph put \(f=Ae_2\) for the rescaled matrix, so
\(d=-e_2/2\) and \(f\) is proportional to \(v\).
Let \(t=c_3\ne0\), \(s=c_4\).

Since \(F_3=\langle d,f\rangle\), the true cubic
primitive residual calibrated at physical 2 and 3 is
\[
     Ac^2-c^3/3=(2/3)d+(1-2t/3)f,\qquad f_3=t^2/2.
\]
At physical 4 the exact quadratic and cubic rows then
give
\[
              f_4^{\rm read}=\frac{s^2(3t-2s)}{2t},
               \qquad A_{43}=\frac{s^2(s-t)}{t^2}.           \tag{1}
\]
Here \(f_i^{\rm read}\) denotes the coordinate of
the vector \(f\), not a pure rank. The possibilities
\(s=0\) or \(s=t\) give literal duplicate rows:
substitute (1) and use the actual row sum to fix \(A_{41}\).
Thus \(s\ne0,t\).

If \(f_4^{\rm read}=0\), then \(s=3t/2\) and the
true \(Af\) is nonzero at physical 4.
The pure span of \(d,f,Af\) already has rank three
on the first four rows, so it is exactly the
quartic room \(F_4\). The genuine \(Cf-tf\)
vanishes on those rows, and therefore vanishes
everywhere. This would confine \(v\) to only one
clock, whereas \(v=wR\) with at least six head
labels has at least five nonzero labels. Hence
\(D=3t-2s\ne0\) and physical 4 reads the second
donor with a nonzero coefficient.

Now \(F_4=\langle d,f,Cf\rangle\) by (1) and the
different nonzero clocks \(t,s\). Calibration at
physical 2,3,4 gives the exact lower-bank identities
\[
 Af=\alpha(C-t)f,\quad
 Ac^3-c^4/4=\tfrac12 d+
       [1-t^2/2+\theta(C-t)]f,\quad
 \alpha=t/D,\quad\theta=-\alpha(s-t)/2.                         \tag{2}
\]
For example at physical 4 the \(Af\) read is
\(A_{43} f_3=s^2(s-t)/2\), giving the displayed
\(\alpha\). The cubic primitive residual divided
by \(f_4^{\rm read}\) differs from \(1-t^2/2\)
there by \(-t(s-t)^2/(2D)\), giving \(\theta\).
The row-2 coefficient is fixed by its literal
single-step defect. Thus (2) holds on all actual
rows by the true three-dimensional quartic bank.

Let \(x=c_5\) and \(a=A_{52}\). On the literal first
four donor rows the two identities
\[
 \begin{aligned}
 c^3&=(t+s)c^2-tsc+(1-t)(1-s)e_2,\\
 f&=s c+\frac{t-2s}{2t}c^2
                -\left(s+\frac{t-2s}{2t}\right)e_2
 \end{aligned}
\]
hold, by direct substitution from (1); repeated
clock \(1\) among the other stages is allowed.
Apply them at the fifth receiver using (2) and the
genuine quadratic/cubic primitive both present there.
Writing
\[
 B=t(2s-t)/6,\quad
 G(x)=x^2/4-(t+s)x/3+ts/2,\quad
 H(x)=s/2+(t-2s)x/(6t),
\]
gives
\[
 [B-\theta(x-t)]a=x^2G(x),\qquad
 [\alpha(x-t)+(t+s)/3]a=x^2H(x).                              \tag{3}
\]
For \(x\ne0\), eliminate \(a\). The exact factor
is \(-\alpha (x-t)(x-s)^2/4\), checked by
[CyclicR4Taps.lean](CyclicR4Taps.lean) and
[replay.py](replay.py), so \(x=t\) or \(s\).

At \(x=0\) at least one left coefficient in (3)
is nonzero, namely among
\(ts(5t-4s)/(6D)\) and \(s(t-2s)/(3D)\);
thus \(a=0\). At \(x=t\) the two values
\(B,(t+s)/3\) cannot both vanish, so \(a=f_3\),
by the same equation at row 3. At \(x=s\) the
two coefficients are
\(st(2t-s)/(6D)\) and \(2s(2t-s)/(3D)\),
so \(a=f_4^{\rm read}\) unless \(s=2t\).
For fixed \(a\), the first two scalar moment
equations determine \(A_{53},A_{54}\) uniquely,
since the donor moment determinant is \(ts(s-t)\ne0\);
the row sum fixes \(A_{51}\).
The three described alternatives are therefore
literal duplicates of origin, row 3, or row 4
respectively. This is a test on incoming
coefficients and does not equate stages merely
because their clocks coincide.

The only possible nonduplicate is
\(c_5=s=2t\), with \(a\ne f_4^{\rm read}=-2t^2\).
The first two moment equations then give
\[
                      A_{54}=\frac{a+2t^2}{6t}\ne0 .
\]
But the equal-clock \(v\) condition at the start
of the proof is a numerical conclusion in the
**original** tableau. Since \(f_4^{\rm read}\ne0\)
and \(a\ne f_4^{\rm read}\), it forces \(a=0\)
at row 5 (otherwise both nonzero \(v\)-reads are
\(\ell\)-active and equal). The same \(R(s)\)
is nonzero, because \(v_4\ne0\), so \(w_5=0\).
Now the true grade-five pure \(A(C-t)f\) at
physical 5 reads \(A_{54}(s-t)f_4^{\rm read}\ne0\):
rows 1,2 have \(f=0\) and the third is killed by
the clock factor. This contradicts that every
true \(F_5=U+wP_3\) read at stage 5 is zero.
This completely closes the rank-three branch;
it never uses a rank-four grade-five assumption
from the earlier single-defect paper.

## 2. Quartic rank four: genuine cubic or less fit

Now \(F_4=U+wP_2\) by one true clock-shift comparison
and the exact rank. The actual \(v^2\in F_6\)
has a head coefficient \(S_4\) of degree at most
four and no mask term (since \(v_2=0\)).
On every nonzero w-site, \(v=wR=P(c)\);
divide the identity for \(v^2\) by \(w\) there
to get \(S_4=P R\). The compared degree is at
most five on at least six head labels, so it holds
polynomially. If \(R\) is nonconstant,
\(\deg P\le3\). If \(R\) is constant, \(w\) is
itself genuine grade three, and \(w,Cw,C^2w\)
are all in the actual \(F_4\). The two true
\(\ell\) marks therefore strip the degree-five
coefficient of \(\ell\odot w\) to degree at most
three. Again \(\deg P\le3\), as \(v\) is then
a nonzero constant multiple of \(w\).

At any active \(\ell\)-label where \(P\ne0\),
all such sites have \(v=P(c)\ne0\), hence
\(R\ne0\) and \(w=P/R\) has the same nonzero
read on them. The full \(W\) has no localized
row, so this is a single \(\ell\)-active
physical site at that label.
There is at least one such label, since \(v_3\ne0\).
The actual \(\ell P_{10}\) scalar moments then
force at least twelve distinct \(\ell\)-active
labels: otherwise every separate pool would
vanish, including that singleton. At most
three active labels are roots of \(P\).
Therefore there are at least nine genuine
head labels, since any active nonzero \(v\)
is also head-active. This count retains arbitrary
zero weights and raw clock copies.

If \(P(0)=0\), use \(P(c)-v\) and its first two
marked inputs, clearing the literal raw mask
by true grade-five \(U\). The three inputs
cost at most five, agree with zero on all
head reads, and vanish at clock zero after
this correction. True grade-five scalar
separation forces a first nonzero actual
contrast at an offmask, offhead \(x\ne0\).
Through grade six the receiving row is pure-silent.
The three actual primitive equations there give
\(\int_0^x X^j P(X)\,dX=0\) for \(j=0,1,2\).
Writing \(P=XQ\) gives the impossible positive
Gram \(\int_0^x X Q(X)^2\,dX=0\) (rescale by
\(x\ne0\), whose square is positive).

If \(P(0)\ne0\), the literal origin is
\(\ell\)-silent, since \(v_1=0\). Thus
\(e_1\in E_6\) by \(W\), with the actual
\(X\,dX\)-Jacobi model \(P_*\) described in
the [earlier low-head proof](../erk12-nineteen-minimal-sixth-cyclic-core/README.md#4-a-genuinely-fitted-cubic-or-less-head).
Its numerical equation on every head is
\(P_*(c_i)=w_i Q_4(c_i)\) (choose the sign
of \(Q_4\) in this relation).
Hence \(P_* R=P Q_4\) polynomially, since
degrees are at most seven and there are at
least nine head labels.
If \(R\) is constant or coprime to \(P\), this
makes \(P\mid P_*\) and the genuine factor-read
is \(v\). Also use \(v\) if \(R\) divides both
\(P,Q_4\). In the remaining case \(R\mid P\),
\(R\nmid Q_4\), put \(P_0=P/R\). It divides
\(P_*\) and is the exact head-read \(w\):
at the root of \(R\), use \(P_*=wQ_4=P_0Q_4\)
with \(Q_4\ne0\) to check the same actual
read. This prevents a missed repeated or raw
same-clock exceptional site. The resulting
factor has degree at most three, and its
genuine pure read has both first and second
\(C\)-marks in \(F_5\) (grade-three \(v\) or
the true \(wP_3\subset F_5\)).

Clear the two contrasts for that factor,
with the first and second clock marks, on
the actual raw mask through \(U\).
At the first true nonzero contrast \(x\ne0\)
the row is offmask/offhead, so it is a
nonzero root of \(P_*\) not of the selected
factor. The two actual zero predecessor
inputs force the two zero scalar primitives
of the marked factor at \(x\), contradictory
by the
[exact fixed and variable Jacobi gate](../erk12-eighteen-tight-reverse-all-live/README.md#two-paid-primitives-of-an-actual-factor-of-the-origin-model).
This excludes rank four as well.

The comparison is entirely on original physical
rows, with exact inherited scalar gates. The
stock module and direct replay check the new
cleared fifth-tap factor and its edge cases, not
a complete native tableau statement.
