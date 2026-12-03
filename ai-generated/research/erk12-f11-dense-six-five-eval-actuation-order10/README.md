# Keeping five old evaluation sites gives a new exact 19-stage order-ten tableau

This is a **strict real 19-stage explicit Runge–Kutta
tableau of exactly order ten**. An eleven-row dense-six
forward bank is followed by eight actual raw scalar stages.
Two old contacts that no longer have literal decoded
primitive rows retain their nonzero ordinary weights; their
genuine primitive discrepancies are separately paid.
The two added actions already change true size-seven
elementary weights. This is a new constructive control,
not a smaller ERK upper bound.

## 1. The exact real head and five scalar evaluation sites

Use the positive \((i,\operatorname{sign})=(1,-1)\)
[eleven-row dense-six head](../erk12-f11-real-dense-six-three-contacts)
and rescale its clock by \(3/4\). The head's real numbers
are the specified simple degree-56 root and the indicated
quadratic root from that construction. Our replay tightens
the original same real root bracket by exact rational
bisection. No coefficient is defined by a numerically
approximated root or a least-squares solve.

The old decoder \(D\) evaluates actual physical coordinates
at five clocks: the three literal primitive contacts
\(0,x,y\) and the two remaining evaluation contacts \(a,b\)
(the original \(1,\sigma\) before dilation).
The decoder at \(a,b\) still integrates exactly on every
original rooted input through size five: the corrections
to the old dense-five decoder vanish on those physical
inputs. On arbitrary inputs its primitive there is **not**
the original incoming row. Define the two actual old
covectors
\[
       R_s\coloneqq I_s D-e_s^{\mathsf T}A_F,
                   \qquad s=a,b ,
\]
where \(e_s\) is the actual coordinate at the indicated
old site and \(I_s\) integrates from zero.

The eight new clocks, in physical primal order, are
\(1/20,3/20,1/4,2/5,1/2,3/5,19/20,1\).
They and the five old evaluation sites are pairwise
distinct. Use the integral cardinal weights on all
thirteen sites; this gives the scalar members through
degree twelve, hence in particular the needed degree
eleven. The old output is supported on the stated five
physical rows; both nonliteral-primitive weights are
genuinely live, in \((.22065,.22066)\) and
\((-.01766,-.01765)\).

## 2. Actual contact transport and the causal solve

Write \(C\) for raw clock multiplication by the primal
clock, \(T=1-C\), \(E\) for scalar evaluation and \(\lambda\)
for the eight raw weights. The strict block \(B\) and
two columns \(U_s\) are specified below; the actual old
attachment is
\[
                      (I-BE)D+\sum_{s=a,b} U_s R_s .       \tag{1}
\]
All the original row sums are unchanged, since the two
\(R_s\) kill the constant input.

Set \(K_5\) to the product over all five old evaluation
sites and \(K_3\) to the product over the three actual
primitive sites. Let \(\ell_s\) be the ordinary degree-four
cardinal polynomial of old site \(s\) on the five sites.
Let \(N\) be the monic polynomial of the eight raw clocks.
We specify the first two exact weighted rows
\[
 W_0\coloneqq\lambda B=\lambda T,\qquad
 W_1\coloneqq\lambda TB=\lambda T^2/2+\delta .
\]
At the eight actual clocks \(c_i\), choose
\[
  \delta_i=\frac{\kappa(c_i-1)(1+c_i^2)}
                     {K_5(c_i)N'(c_i)} ,
\]
where \(\kappa\) is determined by
\(\delta_7=-\lambda_7(1-c_7)^2/2\) in one-based indexing.
Then \(W_1\) is zero on the last two raw columns, as
strict chronology requires; the last actual receiver
has reflected clock zero. Leading interpolation gives
\(\delta E(K_5 P_2)=0\).

For each of the two nonliteral primitive contacts solve
the following eight **original** real affine equations
for the eight entries of \(U_s\), with \(b_s\) its
ordinary old output weight:
\[
 \begin{array}{ll}
       \lambda C^j U_s=b_s s^j & (0\le j\le5),\\
       \delta(E\ell_s+U_s)=0,\qquad
       \delta(sE\ell_s+C U_s)=0 .&
 \end{array}
\]
These two square solves have guarded nonzero pivots.
This creates actual contact repayment rather than
assuming the old primitive support disappears.

For each \(h\in K_3P_3\) write
\(\widehat E h=E h+\sum_s U_s h(s)\).
Solve the causal strict entries of \(B\) for the two
literal rows \(W_0,W_1\) above and the eight remaining
actual highest tests
\[
        (\lambda T^2 B)\widehat E h=\int T^3h/3,\qquad
                  (W_1 B)\widehat E h=\int T^3h/6
                      \qquad (h\in K_3P_3).
\]
There are 21 independent original linear equations
in its 28 strict entries, after omitting the identically
zero final marked equation. The exact coefficient
prescription sets unused variables to zero and solves
by chronological column elimination. Outward nonzero
pivots certify the exact linear solves (the two
contact solves exceed \(10^{-5}\), the final causal
solve \(10^{-8}\)). Every stage of (1) is genuinely
strict; all nineteen padded incoming rows are distinct.

## 3. Why all ordinary rooted orders through ten hold

For an original rooted tree \(u\), let
\(g_u\) be its nominal derivative monomial,
\(h_u=g_u-D\Phi_{u,F}\), \(e_u=\Phi_{u,S}-Eg_u\), and
\(z_u=Eh_u+e_u\). The ordinary output error is
\(\lambda z_u-\int h_u\) through size ten: the old
weights are on actual evaluation sites, and the
nominal scalar polynomial is integrated exactly.

For a root with all children of size at most five,
the scalar derivative is nominal and \(h\) has zeros
at the five old evaluation sites. Through-these-input
primitives are true, including at the two nonliteral
contacts. For any other root of size at most ten there
is exactly one child \(u\) of size at least six.
Its other child primitives have a nominal product
\(p(X)=cX^m\). The actual original recurrence is
\[
 z_{\mathrm{parent}}
       =p(C)Bz_u+Ek+p(C)\sum_s U_s R_s(\Phi_{u,F}),
 \qquad
 h_{\mathrm{parent}}=pJ h_u+k.
\]
The bracket \(k=pJD\Phi_{u,F}-D\Phi_{\mathrm{parent},F}\)
has degree at most \(6+m\), is zero at the three literal
primitive contacts, and satisfies
\(k(s)=p(s)R_s(\Phi_{u,F})\) at the other two.
These are original equations from (1), not modeled
extra stage vectors.

For the canonical weighted polynomial under any word
of unary/leaf operations, its read on each bracket
matches the integral: the true scalar rule supplies the
polynomial part and the six \(U_s\) moment equations
pay its two missing old values. The total degrees
are within eleven. A noncanonical remainder of length
two is the displayed \(\delta\), or a linear combination
of its equivalent \(B,T\) placements. Here \(m\le1\)
by total size. Subtract the respective \(\ell_s\)
polynomial pieces of \(k\); what is left lies in
\(K_5P_2\). The three exact \(\delta\) tests therefore
pay every such original bracket, either with no
extra leaf or with one.

A length-three bracket or a size-seven bottom now
uses only \(\widehat E h\) on \(K_3P_3\).
The highest actual rows given above pay these
reads by Fubini. If the innermost operation is a
mark, it reduces to the previous length-two marked
bracket. If the outermost is a primitive,
\(W_0=\lambda T\) agrees with continuous Fubini.
The smaller-cost bottom terms are exactly the same
safe and marked bracket cases. Before size seven
both \(h,e\) vanish by the true dense-six entrances.
Along the unique large-child path all differences
between actual and continuous reads therefore
cancel. This proves every original equality
through size ten, without treating small interval
residuals as equalities.

## Exact separation and replay

Two independently enumerated literal recursions check
all \(1205\) residuals through size ten in addition
to the exact proof. They agree on \(1039\)
strict separated failures at size eleven. The first
failure has an ordinary elementary-weight defect in
\((-.000543974,-.000543972)\), with a signed outward
guard. Erasing the two contact columns proves genuine
size-seven weight changes and none before that.
No statement of order eleven or twelve is made.

Use Python 3, python-flint and SymPy, setting
RK_RESEARCH_DIR to the canonical research directory
for replay out of the checkout:

    sha256sum -c MANIFEST.sha256
    python3 -B construction.py | cmp - construction.log
    python3 -B trees.py | cmp - trees.log

The immutable exact coefficient prescription is the
pinned old root, two square contact solves and the
causal solve. This is not a Lean certificate.
