# A real 17-stage beta-2 inlet through tree order ten

The construction gives one strict lower triangular real tableau with
beta-2 identities through tree order 10. Its successive 13, 14, 15 and 16
row prefixes carry beta-6 through 6, beta-5 through 7, beta-4 through 8,
and beta-3 through 9, respectively. These are weighted tree identities,
not ordinary Runge–Kutta order claims.

## Prefix and notation

Let \(F_t=(t!/|t|)\boldsymbol{\Phi}_t(A)\) and let
\(\ell_m(X^k)=k!/(k+m+1)!\). The beta-\(m\) identities through order \(d\)
are \(qF_t=\ell_m(X^{|t|-1})\) for all \(|t|\le d\). Write \(U_t=|t|AF_t\),
so \(U_t\) is the normalized primitive for a child of type \(t\).
The construction starts with the rational 12-row fourth-child-defect
prefix. The only stages with nonzero weights lie among physical
positions \(1,6,7,8,9,10,11,12\) and the new positions. For those stages
\(U_t=c^{|t|}\) through size 3, and all four size-4 primitives have the
same defect \(D\) from \(c^4\).

Use the literal rational rank checks in the script on this support:
the nine size-5 defects \(U_t-c^5\) lie in the span of \(D,H_0,H_3\).
Here \(H_0\) comes from the size-5 bush and \(H_3\) from the root with
a leaf and the size-3 chain. In addition,
\[
CD=\frac{1236311637}{1529548951}D
   -\frac{1617372621}{3059097902}H_0
   +\frac{4227330687}{39768272726}H_3.
\]
The last coefficient is nonzero.

## Producing a beta-3 row that vanishes at the old unit clock

As in the previous four-row transfer, from rows \(r_m,s_{m+1}\) through
order \(d\) on the old tableau and new clock \(x\), define the old
coordinates by
\[
  (c_i-x)q_i=(1-x)(r_m)_i-(m+1)(s_{m+1})_i.
\]
Set the new mass by the zeroth moment and solve the new row from
\(qA=s_{m+1}\). The moment rule
\(\ell_m((1-X)f)=(m+1)\ell_{m+1}(f)\) pays the scalar degrees through
\(d\); the adjoint identity pays unary roots through \(d+1\). The row's
clock and its accurate child primitives of sizes 1, 2 and 3 follow
by subtracting the old values using these two identities.

In the first transfer \(r_6\) is varied along a genuine kernel direction
of the beta-6 equations through order 5. The beta-7 row is kept fixed.
Neither the perturbation nor \(r_6\) has weight at the old unit stage
12. The beta-7 row has weight \(-1/11880\) times the old beta-3 unit
mass there. Three successive adjoint transfers multiply the propagated
part by \((-6)(-5)(-4)=-120\). Thus, to erase the eventual beta-3 weight
at old stage 12, impose the scalar relation
\[
  \prod_{i=13}^{16}(1-c_i)=\frac{7}{99}.
\]
Here \(c_{13}=73/250\), \(c_{14}=209/500\); \(c_{15}\) will be solved,
and the relation determines \(c_{16}\).

A nonunary root through size 8 has at most one child of size at least
4. The other children are scalar powers on the support, so the
condition reduces to a scalar, or to a unary-root value multiplied by
a scalar power. The latter moments follow by successively adding
leaves in the transfer identity. At size 9 the extra shape consists of
two size-4 children, with product \(c^8+2c^4D+D^2\). Therefore
beta-3 through size 9 requires precisely the additional equation
\(q_3D^2=0\) on this construction.

Whenever a new row is added, every size-4 and size-5 defect \(L\)
obeys
\[
  L_{\rm new}
     =-\frac{\sum_{i<\mathrm{new}}q_iL_i}{q_{\rm new}},
\]
by the scalar moments and the unary-root identity on the corresponding
children. This homogeneous rule preserves the span relations for the
size-5 defects. It also preserves the displayed identity for \(CD\):
the new weight row already annihilates both its two sides by the
order-6 equations, including the tree with children of sizes 4 and 1;
the old coefficients satisfy the same identity and the newest mass
is nonzero.

## Adding the second unit clock

Now append one stage at clock 1. On old coordinates other than the
old unit fix \(q_{2,i}=3q_{3,i}/(1-c_i)\). Their weights and the
zeroth moment determine the total \(M\) for the two unit stages.
Set the old unit mass to \(t\) and the new one to \(M-t\), and use
\(q_2A=q_3\) to construct the new row. The unit clearing above is
precisely what makes \((1-C)q_2=3q_3\) true. This and the zeroth
moment pay the scalar and one-large-child tests, with the adjoint
identity used for unary roots.

Let \(D_*\) be the old unit defect, and define
\[
 E=\sum_{i\ {\rm nonunit}}q_{2,i}D_i^2,\qquad
 S=-\sum_{i\ {\rm nonunit}}q_{2,i}D_i.
\]
The new unit defect is \((S-tD_*)/(M-t)\), forced by \(q_2D=0\).
Its square condition \(q_2D^2=0\) is linear in \(t\) after multiplication
by \(M-t\):
\[
 EM+S^2+t\bigl(MD_*^2-E-2SD_*\bigr)=0.
\]
This determines the split. The proof checker excludes a zero
denominator and excludes \(M-t=0\) throughout the certified box.
Multiplying the vector \(D^2\) by \(C\) gives
\(q_2 CD^2=q_2D^2-3q_3D^2=0\), which pays the size-10 type with
two size-4 children and a leaf.

The only other multiple-large-child type at size 10 consists of one
size-4 and one size-5 child. Its new term is \(D(U_t-c^5)\).
By the size-5 span relation, it is enough to pay \(q_2D^2\),
\(q_2(DH_0)\), and \(q_2(DH_3)\). The last condition follows from
the displayed \(CD\) identity, \(q_2D^2=q_2CD^2=0\), and
\(q_2(DH_0)=0\). Thus the real solve uses only the two independent
conditions \(q_3D^2=0\) and \(q_2(DH_0)=0\).

## Certification

The two unknowns are \(c_{15}\) and the scalar multiplying the beta-6
kernel vector (the script uses a factor \(1/1000\) in that coordinate).
The script specifies rational centers, evaluates the rational gate and
its Jacobian in a closed interval box of radius \(10^{-45}\), and
constructs a fixed nonsingular approximate inverse \(B\).
For \(T(u)=u-BF(u)\), it proves the sup-norm bound
\(\sup\|DT\|_\infty<1/4\), and
\(\|T(u_0)-u_0\|_\infty<10^{-45}/4\).
Every division has a nonzero denominator on the box. The contraction
therefore gives a real zero of the two gate equations. The analytic
tree reduction above is what proves the exact identities at that
zero. Independently, the script constructs all seventeen actual
stage rows by interval arithmetic and replays the original and
normalized rooted-tree recursions, with both residual enclosures
containing zero at all 1,205 profiles; the largest enclosure bound
is below \(3\cdot10^{-31}\).

There is no assertion that a beta-1 continuation or an ordinary
19-stage order-12 method exists.
