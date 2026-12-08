# An exact sufficient criterion for order preservation by the weighted reflected transpose

**Theorem.** Let a real ordinary Runge--Kutta
tableau \((A,b)\) have order at least \(p\)
in the full rooted-tree order-condition sense,
with \(c=A\mathbf1\), \(C=\operatorname{diag}(c)\),
\(Y=I-C\), and every \(b_i\ne0\).
Use the convention that grade is rooted
order minus one. Let \(E_j,F_j\) be its
actual numerical and pure spaces through
grade \(j\), and \(B=\operatorname{diag}(b)\).
Assume the first adjoint is aligned,
\[
                          b^{\mathsf T}A=b^{\mathsf T}Y,
\]
and assume the following exact ordinary-product
equalities for its low pure spaces:
\[
         (BF_j)^{\mathsf T}=\operatorname{Ann}E_{p-1-j},
          \qquad 1\le j\le\left\lfloor\frac{p-1}{2}\right\rfloor.
                                                                    \tag{1}
\]
Here rows on the left are the transposes of
all columns \(Bu\) with \(u\in F_j\).

Define
\[
                           A^\dagger=B^{-1}A^{\mathsf T}B.
\]
Then the weighted transpose tableau
\((A^\dagger,b)\) itself has ordinary rooted
order at least \(p\). Its **actual** abscissa
is \(A^\dagger\mathbf1=\mathbf1-c\).
If \(A\) was strict lower triangular,
reversing the physical stage order of
\((A^\dagger,b)\) produces a strict lower
triangular tableau of the same stage count
and order. Its first adjoint is aligned too.

This is a sufficient criterion, not the
claim that arbitrary weighted transposes
preserve nonlinear order.

**Application.** In the real aligned full-spread
nineteen-stage ordinary ERK12 two-escape
single-clock core chart, retain the branch
\(\lambda\ne0,\ \alpha\ne0,\ \mu\ne0\)
of the
[single-clock core cubic structure](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-cubic/README.md),
where
\[
 Bd=\lambda h,\quad Bv=\alpha g+\beta h,\quad
 Bw=\eta h+gT_2(c)+\mu\sigma,\quad g=hA.
\]
Then all nineteen ordinary weights are
nonzero and (1) holds for \(p=12\).
The reflected transpose is again a
strict nineteen-stage ordinary ERK12
tableau after reversing its stages.
Identifying its numerical coordinates
with the original indices before that
reversal, its genuine low pure spaces
through grades five and six, its
numerical \(E_6\), and its fifth
annihilator \(W\) are exactly the
original ones. In particular it remains
in the same aligned full-spread
\((f_5,f_6)=(5,7)\), two-escape,
single-clock core chart.
It has
\[
 \begin{split}
 d^\dagger&=d/(2\lambda),&
 v^\dagger&=v/(2\alpha),\\
 h^\dagger&=2\lambda h,&
 g^\dagger&=2\alpha g .
 \end{split}                                                       \tag{2}
\]
It inherits the real width-eighteen
no-duplicate floor in its own strict
physical order. This gives a second
genuine first-five cubic reserve at
the opposite end of the actual
tableau, rather than only a paid
linear-word comparison.

The application is a scoped
structural result, not a width-nineteen
or other unrestricted lower-bound
improvement. The real ERK12 interval
remains **19--20**.
Written exact tree induction and
linear algebra; no native Lean
certificate is asserted.

## 1. Scalar models, original payment, and the actual row sums

For a rooted tree \(t\), define its
exact scalar polynomial \(q_t(X)\)
recursively by
\[
 q_\bullet=1,\qquad
 q_{[t]}=Jq_t,\qquad
 q_{t\#u}=q_tq_u,\qquad
 Jf(X)=\int_0^Xf(x)\,dx .
\]
Thus \(q_t\) has degree at most
\(\operatorname{grade}(t)\).
Use the usual actual weight-vector
recursion with \(A\) in place of
\(J\) and componentwise products
for the rooted sum.
For an actual formal linear
combination of grade at most
\(j\), its scalar model means
the same linear combination of
the \(q_t\).
A pure column has a representation
with scalar model zero.

Ordinary order \(p\) gives
\[
                       b^{\mathsf T}\Phi_t(A)=\int_0^1q_t(X)\,dX
\]
for every tree of grade at most
\(p-1\), and by linearity the
same identity for each such
formal combination.
In particular, for any represented
columns \(u\in E_i,v\in E_j\)
with \(i+j\le p-1\),
their ordinary componentwise
product has scalar model the
product of the chosen scalar
models, and its pairing with \(b\)
is the integral of that product.
Clock marking raises the grade
by at most one, as does extension.
These statements use only the
original rooted order;
no scalar-model uniqueness is
assumed above a separating grade.

By alignment and invertibility of
\(B\),
\[
             A^\dagger\mathbf1
         = B^{-1}A^{\mathsf T}b
         = B^{-1}(b^{\mathsf T}Y)^{\mathsf T}
         =\mathbf1-c .
\]
Thus the reflected variable \(Y\)
is the **actual** numerical
abscissa of \(A^\dagger\), not
an independently assigned reference
clock. Conversely
\[
            b^{\mathsf T}A^\dagger
       =\mathbf1^{\mathsf T} A^{\mathsf T}B
       =c^{\mathsf T}B
       =b^{\mathsf T}C,
\]
which is its own first-adjoint
alignment because its abscissa is
\(\mathbf1-c\).
Reversing indices, when necessary,
only transports these identities
by a permutation.

## 2. A true reflected primitive defect

Write \(P_j\) for scalar
polynomials of degree at most \(j\).
For any \(f\in P_{k-1}\), \(k\ge1\),
consider the reflected candidate
defect
\[
               z_f=A^\dagger f(\mathbf1-c)-(Jf)(\mathbf1-c).
\]
Then the weighted row
\((Bz_f)^{\mathsf T}\) annihilates
\(E_{p-1-k}\) whenever \(k\le p-1\).
Indeed test against any represented
\(u\in E_{p-1-k}\) with scalar
model \(q_u(X)\).
Using \(B A^\dagger=A^{\mathsf T}B\),
the first numerical pairing is
\[
 (A^\dagger f(Y))^{\mathsf T}B u
                        =f(Y)^{\mathsf T}B A u .
\]
The actual test on the right
has total grade at most
\((k-1)+1+(p-1-k)=p-1\),
so it equals
\(\int_0^1 f(1-X)Jq_u(X)\,dX\)
by the original order.
The other numerical pairing
has total grade at most
\(k+(p-1-k)=p-1\)
and equals
\(\int_0^1(Jf)(1-X)q_u(X)\,dX\).
The two integrals are equal
by integration by parts:
the derivative of
\((Jf)(1-X)\) is
\(-f(1-X)\), and the
boundary term vanishes
because \(Jq_u(0)=Jf(0)=0\).
Thus the asserted row
annihilation is exact.

## 3. Full rooted induction, including branching products

For every rooted tree \(t\)
of grade \(j\le p-1\), define
\[
                D_t=\Phi_t(A^\dagger)-q_t(\mathbf1-c).
\]
We prove
\[
                   (BD_t)^{\mathsf T}
                        \in\operatorname{Ann} E_{p-1-j}.       \tag{3}
\]
This is stronger than just
the final ordinary order
condition. For the leaf
the defect is zero.

For extension, if the child
has grade \(j-1\),
the new defect is
\[
                    D_{[t]}=A^\dagger D_t+z_{q_t}.
\]
The weighted row of
the first term is the
weighted child row times
\(A\). Its annihilation
follows because
\(A E_{p-1-j}\subset
E_{p-j}\), the space
annihilated by that child
row in the induction
hypothesis.
The second term is
the true reflected
primitive defect of §2.
This proves (3) for
extension.

For the rooted sum
\(t\#u\) with grades
\(j_1,j_2\) and
\(j_1+j_2=j\le p-1\),
expand the actual
componentwise product:
\[
 D_{t\#u}
  =D_t\,q_u(\mathbf1-c)
     +q_t(\mathbf1-c)\,D_u+D_t\,D_u .
\]
Here products denote
componentwise products.
For either term with a
scalar polynomial factor,
its degree is at most the
other child's grade.
Multiplying a test from
\(E_{p-1-j}\) by that
polynomial therefore
puts it in the original
annihilated space of the
remaining child's weighted
row by induction. Both
terms satisfy (3).

For the cross term,
at least one of
\(j_1,j_2\) is at most
\(\lfloor(p-1)/2\rfloor\).
If one is zero its
defect is zero.
Otherwise apply (1)
to the lower-grade
child, say \(u\):
the induction gives
\((BD_u)^{\mathsf T}\)
in the right side of
(1) of grade \(j_2\).
Invertibility of \(B\)
makes \(D_u\) a
genuine original pure
column in \(F_{j_2}\),
and hence in \(E_{j_2}\).
This is the step that
is **not available for
an arbitrary weighted
transpose**.
For every original
\(z\in E_{p-1-j}\),
the componentwise
product \(D_u z\)
is in \(E_{p-1-j_1}\).
The other child's
weighted row annihilates
this space, so
\((BD_t)^{\mathsf T}(D_u z)=0\).
Because \(B\) is
diagonal, this is
precisely the weighted
pairing of the cross
term against \(z\).
Thus the cross term
also satisfies (3).

Every rooted tree is
constructed by extension
and rooted sum, so this
proves the induction
for all trees through
grade \(p-1\), including
arbitrary nonlinear
branching.

In particular, testing
(3) against \(\mathbf1\)
gives
\[
                         b^{\mathsf T}D_t=0 .
\]
The original scalar
quadrature gives
\[
 b^{\mathsf T}q_t(\mathbf1-c)
      =\int_0^1 q_t(1-X)\,dX
      =\int_0^1 q_t(X)\,dX .
\]
Thus \(b^{\mathsf T}\Phi_t(A^\dagger)\)
satisfies every ordinary
rooted order condition
through \(p\).
This completes the full
order proof.

## 4. The current core branch meets the sufficient criterion

Return to the stated
width-nineteen ERK12
chart.
By the single-clock
core structure,
\(\lambda\ne0\)
implies \(\beta=0\).
The diagonal images
of the true forward
space
\(F_5=\mathbb Rd+vP_2+\mathbb Rw\)
are
\[
                     \lambda h,\quad
                     \alpha gP_2,\quad
                     Bw .
\]
All occupy the
independent true flag
\(W=\mathbb Rh+gP_2+\mathbb R\sigma\),
with nonzero \(\mu\)
for the last direction.
Hence \((BF_5)^{\mathsf T}=W\)
has full rank five.
Full spread and commutation
of \(B,C\) give
\(BF_6=W+CW\) up to
transposes, of rank seven.
In particular \(B\)
is injective on the
actual \(F_6\).

If a nonorigin ordinary
weight vanished, its
coordinate axis would
annihilate \(W=(BF_5)^{\mathsf T}\)
and hence lie in \(E_6\).
Its scalar model is
anchored at zero by
the actual origin read,
and all ordinary
moments through five
vanish because the
axis is raw.
The usual positive
\(X\,dX\) Gram makes
it genuinely pure.
This contradicts
injectivity of \(B\)
on \(F_6\).
Thus all nonorigin
weights are nonzero.

Likewise every pure
\(F_5\)-column has
zero origin read, so
\(W\) annihilates the
literal origin axis
\(e_1\), whether or
not \(b_1\) is zero.
It belongs to \(E_6\).
Write its actual
scalar model as
\(p_0\in P_6\), with
\(p_0(0)=1\) by
the origin anchor.
It has \(p_0(1)=0\)
because every actual
\(F_6\)-column is
terminal-zero and
literal terminal
has actual clock 1.
Thus \(p_0=(1-X)R\),
\(\deg R\le5\).
For \(j=1,\dots,5\),
the pairing of
\(e_1 c^{\odot j}\)
with \(b\) is zero,
hence \(\int_0^1 X^j(1-X)R=0\).
The unique such degree
at most five polynomial
\(R\), normalized
by \(R(0)=1\), is
\(-D_5\) by the
fixed \(X(1-X)\)-orthogonality.
Thus
\[
                  p_0=-(1-X)D_5(X),\qquad b_1=1/42
\]
from its fixed scalar
integral. In particular
the ordinary origin
weight is nonzero.
This earns invertibility
of the whole diagonal
\(B\).

The exact two-escape
annihilator flag gives
\[
 \operatorname{Ann}E_{10}=0,\quad
 \operatorname{Ann}E_9=\mathbb Rh,\quad
 \operatorname{Ann}E_8=\langle h,g\rangle,\quad
 \operatorname{Ann}E_7=\langle h,g,gC\rangle,\quad
 \operatorname{Ann}E_6=W .
\]
By the actual forward
core flag and
\(\lambda,\alpha,\mu\ne0\),
these are precisely
the images of
\(F_1,F_2,F_3,F_4,F_5\)
respectively under
the ordinary \(B\)-map.
This proves criterion
(1) for every needed
index through five.
The general theorem
therefore gives
ordinary order twelve
for the reflected
transpose.

## 5. The reflected tableau lies in the same actual chart

Keeping original indices
before the reversal,
direct computation using
the actual reflected
row sums and alignment
gives
\[
 \begin{split}
 d^\dagger
   &=A^\dagger(\mathbf1-c)
                     -(\mathbf1-c)^{\odot2}/2
     =B^{-1}h^{\mathsf T}/2
     =d/(2\lambda),\\
 v^\dagger
   &=A^\dagger d^\dagger
     =B^{-1}g^{\mathsf T}/2
     =v/(2\alpha),\\
 h^\dagger
   &=2b^{\mathsf T}C A^\dagger-b^{\mathsf T}C^2
     =2(Bd)^{\mathsf T}=2\lambda h,\\
 g^\dagger
   &=h^\dagger A^\dagger
     =2(Bv)^{\mathsf T}=2\alpha g .
 \end{split}
\]
Thus its \(h^\dagger\)
has one numerical
clock, with the
reflected abscissa.

By the induction (3)
and equality (1),
every reflected pure
column of grade
\(j\le5\) belongs
to the original
\(F_j\): extend
(3) linearly to a
formal reflected
combination of
scalar model zero,
then use invertible
\(B\) and (1).
Conversely \(d^\dagger,v^\dagger\)
and the actual
clock marks of
\(v^\dagger\) give
the same original
spaces through
grade four and
the first four
independent directions
in grade five.

The fifth direction
is earned by the
original
[single-clock resonance](../erk12-nineteen-aligned-fifth-single-clock-resonance/README.md).
Its true fifth-grade
row \(R=g(C-a_1I)A\)
up to a nonzero
scale and reflection
of the polynomial
variable is outside
\(\mathbb Rh+gP_2\):
the earlier local
lower feature reads
are zero on it,
whereas the actual
resonance break
is nonzero.
The corresponding
\(B^{-1}R^{\mathsf T}\)
is, up to the same
scale, the genuine
reflected pure
advance
\(A^\dagger((C-a_1I) B^{-1}g^{\mathsf T})\).
Its grade is at most
five because
\(B^{-1}g^{\mathsf T}=2v^\dagger\)
is a true pure
grade-three column.
Since \(B^{-1}W^{\mathsf T}=F_5\),
this gives the
missing fifth
direction of the
original \(F_5\).
Thus reflected
\(F_5^\dagger=F_5\).

Its reflected sixth
clock spread is
\(F_5^\dagger+YF_5^\dagger
 =F_5+CF_5=F_6\),
of rank seven.
Since the reflected
tableau is now
ordinary order twelve
with \(B\) invertible,
its own genuine
\(BF_5^\dagger\)
annihilates
\(E_6^\dagger\).
The former has
rank five, so
\(\dim E_6^\dagger\le14\).
Scalar separation
through grade six
over the reals gives
\(\dim E_6^\dagger=7+\dim F_6^\dagger\).
Hence \(F_6^\dagger\)
has rank at most
seven. It contains
the original rank-seven
spread, so is
exactly \(F_6\).
The actual scalar
spans \(P_6(1-c)\)
and \(P_6(c)\) coincide.
Therefore
\(E_6^\dagger=E_6\)
and its fifth
annihilator is the
same \(W\).
The reflected
backward flag has
its true rank-five
space as well:
it contains
\(h^\dagger,g^\dagger\)
and their required
marks, and by the
new reflected
single-clock resonance
must gain its fifth
complement. These
are all within
\(\operatorname{Ann}E_6^\dagger=W\).
Finally \(W+WY=W+WC\)
has rank seven,
and the reflected
pure core
\(U^\dagger=U=\mathbb Rd\)
is the same diagonal
invariant core.

Thus the reflected
tableau satisfies
the very same
low-rank chart
and core hypotheses.
On reversing its
physical order it
is genuine strict
width-nineteen
ordinary ERK12,
so any removable
duplicate would
contradict the
established real
width-eighteen
floor. Its own
first-five reserve
therefore applies.
In original coordinates,
its second stage is
physical18, third is
17, and fourth/fifth
are physical16/15:
their reflected
clocks and \(v^\dagger\)
reads satisfy the
same true core
reserve as the
original physical
2--5. This is
a genuine two-ended
constraint on the
current branch,
not a claim of
full chart impossibility.

No other branch
with vanishing
ordinary weights
or incomplete low
diagonal image is
asserted to satisfy
the sufficient
transpose criterion.
