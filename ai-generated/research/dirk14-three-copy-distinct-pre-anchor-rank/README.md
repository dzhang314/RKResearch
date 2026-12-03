# The pre-anchor rank gate for a distinct three-copy fold

Consider the restored **eight-old, twelve-new** real fold with the
three old exact-copy clocks of the
[degree-five old decoder](../dirk13-two-free-copy-eight-bank/README.md).
Assume distinct new clocks disjoint from the three old copies, a live
weight at reverse zero, and the constant signed cardinal base on the
eleven proper new sites stated below. Any ordinary order-fourteen
extension in this frame has a **rank-four** constraint on its literal
fifth scalar and third marked outputs. In particular replacing the
two-copy bank by this three-copy bank does not make a five-direction
high flag feasible, even with a free degree-fourteen scalar mass.
The reduced four-direction conditions are given separately; no
tableau satisfying them is asserted.

## The actual setting

Use the physical reversed clock \(X=1-c\). The three old weighted
copies are at \(1,a,b\) in this coordinate; no other old row has an
output weight. Put \(B=(X-1)(X-a)(X-b)\), \(F=B^2\), and let \(P_j\)
denote the real polynomials of degree at most \(j\). The new reverse
chronology consists of \(0\) and eleven nonzero sites, with the final
site denoted by \(z\). All fourteen nonzero sites and zero are
distinct. The old forward order itself need not be numerical
abscissa order.

Assume the actual degree-five decoder gives the literal fold
\[
 (Av)_{\rm new}=EJ_cD(v_{\rm old})+NZ(v),\qquad
 Z(v)=v_{\rm new}-ED(v_{\rm old}),\qquad J_cf(c)=\int_0^c f(t)\,dt .
\]
At the three actual old copies the evaluation and primitive of
\(D(v_{\rm old})\) are the literal coordinate and primitive. Require
the following old profile and restoration hypotheses, as opposed to
hypotheses on a formal unconstrained polynomial model:

* The old decoder is pure through size five and its size-six
  discrepancy is on the line of \(\sigma(c)=\frac{d}{dc}F(1-c)\).
  The actual new block restores that line, \(N\sigma=F\).
* The old discrepancies at size seven span the full polynomial
  space \(BP_3\). Hence the **actual** new residuals at size seven
  span \(U=BP_3\) evaluated on the new sites. Indeed for every
  tree through size seven each child has size at most six, whose
  pure primitive follows from the fold and the restored single
  mode; therefore the new profile is pure through size seven.
  The specified old bank has the size-seven rank on its entire
  literal non-polar domain, not just at a generic parameter.

The signed scalar rule is exact through degree thirteen on the
physical old and new weights. Write \(w\) for the new weights and
\(M=N^T\) in reverse chronology (so \(M\) is lower triangular).
Use \(Jp(X)=\int_0^X p(t)\,dt\), and put
\[
 D_j=M(wX^j)-wJ(X^j).
\]
The actual cardinal base \(\mathsf H\) vanishes at the new zero and
at a proper new site has
\[
 \mathsf H_i B(X_i)=K/L'(X_i),\qquad K\ne0,
\]
where \(L\) is the monic hull of the eleven proper new sites. This
implies \(\mathsf H\perp BP_9\) by leading-cardinal interpolation.
No sign of an individual scalar or marked weight is assumed; the
only individual scalar liveness used in the obstruction below is
\(w(0)\ne0\).

## At most four high polynomial input directions

Suppose \(D_j\perp U\) for \(0\le j\le6\), as ordinary order
fourteen forces in this fold. For any subspace \(T\subset P_5\),
the additional requirement \(M(\mathsf H T)\perp U\) forces
\(\dim T\le4\).

In fact, if \(T\) has dimension at least five, use any
five-dimensional subspace of it. Restrict the scalar columns
\(wP_6\) and the marked columns \(\mathsf H T\) to the **first
eleven physical reverse rows**, so that there are twelve inputs and
eleven coordinates. A dependence gives \(p\in P_6\), \(f\in T\)
with \(wp=\mathsf H f\) there. One has \(p\ne0\): if it were zero,
\(f\) would vanish at ten distinct proper sites, too many for a
nonzero polynomial of degree at most five. The new zero gives
\(p(0)=0\).

Write \(C=B(X)(X-z)\). For \(r\in P_3\) the last coordinate drops
out of the test by \(Cr\), and the old weights drop out because
\(B\) vanishes at all three copies. Thus signed scalar exactness
and the marked cardinal law give
\[
 \int_0^1 pCr
  =\sum_{\rm new} wpCr
  =\sum_{\rm new}\mathsf H fCr
  =0 .                                                     \tag{1}
\]
The integral uses degree at most thirteen and the last cardinal
sum uses degree at most \(5+1+3=9\) after removing \(B\).

Causality sends \(wp-\mathsf H f\), which is supported only at
the last reverse coordinate, to another vector on that coordinate.
For \(q\in P_2\), \(Cq\) both belongs to \(U\) and vanishes there.
Pair \(M(wp-\mathsf H f)\) with \(Cq\). The two paid annihilations
give \(\sum_{\rm new}w(Jp)Cq=0\), hence
\[
                     \int_0^1 (Jp) Cq=0                   \tag{2}
\]
by exactness through degree \(7+4+2=13\). Neither step uses an
extra positive weight or a degree-fourteen moment.

For \(q\in P_2\) put \(\Psi_q(X)=\int_1^X C(t)q(t)\,dt\).
Reduce \(\Psi_q\) modulo \(C\). The quotient has degree at most
three. The remainder belongs to \((X-1)P_2\) since
\(\Psi_q(1)=0\). The remainder map onto \((X-1)P_2\) is invertible:
if the remainder were zero, \(\Psi_q\) would vanish at the four
distinct real roots of \(C\). In each of the three successive open
intervals between those roots, \(C\) has no zero, so Rolle gives a
root of \(q\) in that interval. This forces \(q=0\). The argument
does not require any of \(a,b,z\) to lie inside the integration
interval. The executable also checks the exact determinant of the
remainder divided by \(X-1\), in the monomial bases:
\[
             \det=\frac{\prod_{i<j}(v_i-v_j)^2}{5040},
             \qquad (v_0,v_1,v_2,v_3)=(1,a,b,z).
\]
Integrating (2) by parts has no boundary term since \(Jp(0)=0\)
and \(\Psi_q(1)=0\). Subtract its quotient part using (1). It
follows that \(\int_0^1 p(X)(X-1)P_2(X)=0\). Put \(p=Xs\).
Together with (1), \(s\) annihilates
\[
     P_2+(X-a)(X-b)(X-z)P_3=P_6
     \quad\text{for the positive density } X(1-X).
\]
The equality is Euclidean division by the monic cubic. Taking
the test \(s\in P_5\) contradicts \(\int_0^1 X(1-X)s^2>0\).
This proves the rank constraint.

## The original trees force a narrow low output

Assume now \(D_2=G=\lambda\mathsf H\) with a nonzero polynomial
\(\lambda\in P_2\), and suppose the actual two outputs have
\(D_5=\mathsf H P\), \(M(X^2G)=\mathsf H Q\), \(P,Q\in P_4\).
For ordinary order fourteen the preceding rank constraint gives
\[
                     P,Q\in\lambda P_3 .                   \tag{3}
\]
In particular for a genuine quadratic cofactor both normalized
output ratios must already be polynomials of degree at most two.
It is not enough that just one of the two quotients drops rank.

Here is the true rooted transfer proving (3). For a vector \(v\),
let \(L_j(v)\) be its physical full scalar read with weights
\(b_iX_i^j\). The fold, exact old copy primitives and scalar
integration by parts give
\[
       L_j(Av)-L_{j+1}(v)/(j+1)=D_j\cdot Z(v)
       \qquad (0\le j\le6).
\]
Indeed the decoder and its primitive contribute integrals of
degrees at most \(j+6\), and the two pure integrals cancel.
If \(v\) is a tree of size \(m\), the two terms on the left are
linear combinations of ordinary tests of size at most \(m+j+1\):
expand \(X^j=(1-c)^j\), where powers of \(c\) add leaves at the
root. Their pure targets agree by the same integration by parts.
Thus order fourteen gives \(D_j\perp Z_m\) for \(m+j+1\le14\).

For a root of size \(n\ge8\) with one child of size \(m\ge7\)
and smaller children of total size \(n-m-1\), the residual is a
polynomial in \(BP_{n-4}\) plus a constant times
\(c^{\,n-m-1}NZ(v_m)\). This is obtained directly by inserting the
fold in that child's primitive, multiplying the pure smaller
primitives, and subtracting the degree-five decoder at the root.
The polynomial degree is at most \(n-1\) and the literal old copy
identities make it vanish at the three old copies. For the grades
used here at most one such child occurs.

* Apply \(D_2=G\) to a size-seven tree with one extension and
  up to three extra leaves at the new root. Combine these tests
  to use \(X^k\), \(0\le k\le3\). The polynomial parts have
  quotient degree at most \(4+k\) over \(B\), so the cardinal
  law kills them (\(2+4+k\le9\)). This yields
  \(M(GP_3)\perp U\).
* Apply \(D_5\) to one extension of a size-seven tree, of size
  eight. Its \(BP_4\) part is killed by \(D_5\), since \(4+4\le9\).
  Thus \(M(\mathsf H P)\perp U\).
* Apply \(D_2\) to two extensions of the size-seven tree with up
  to two leaves at the outer root, of size at most eleven.
  Combine the outer tests to use \(X^2\); the outer polynomial
  part is killed since \(2+7\le9\). The inner \(BP_4\) part is
  paired with \(M(X^2G)=\mathsf H Q\), and also vanishes since
  \(4+4\le9\). Thus \(M(\mathsf H Q)\perp U\).

The subspace \(\lambda P_3+\langle P,Q\rangle\subset P_5\)
has transpose annihilating \(U\). Since \(\lambda P_3\) already
has dimension four, the rank gate proves (3).

## What the reduced rank does and does not pay

For the restored fold, a sufficient version of the reduced route
retains the actual low laws
\[
 \begin{gathered}
 D_0=D_1=0,\quad D_2=G,\quad D_3\in GP_1,\quad D_4\in GP_2,
       \quad D_5\in GP_3,\\
 MG\in GP_1,\quad M(XG)\in GP_2,\quad M(X^2G)\in GP_3,\qquad
 D_6,\ M(X^3G)\perp U .
 \end{gathered}
\]
The three low marked outputs already kill \(U\) by the cardinal
law, so \(M(GP_3)\) kills \(U\). For size \(8,9,10,11\) test the
successive spaces \(GP_3,GP_2,GP_1,G\). The polynomial parts
vanish because \(2+(11-n)+(n-4)=9\). For a heavy child of size
\(m\), clock padding sends the current test into \(GP_{10-m}\)
before multiplication by \(M\). Its transpose kills \(U\) at
\(m=7\) and lies in the preceding child's test space at
\(m=8,9,10\) by the actual low marked laws. This proves the
annihilations by grade induction. The low scalar laws and the
actual \(D_6\) then make every \(D_j Z_m\) vanish for
\(m+j+1\le14\). For \(m>11\) only \(D_0,D_1\) are needed.
For smaller children the primitive is already pure. Induction
on the unpadded root size using the displayed \(L_j\) identity
now gives all weighted ordinary conditions through size
fourteen: in a heavy-child term expand the smaller siblings'
power in \(X\), transfer the primitive to the child, and use
exactly the same transfer on the pure reference monomial. Two
heavy children of size seven first occur at size fifteen.

These are actual conditions on the restored tableau, not a
permission to use a marginal scalar solution or to infer original
order from a rank count. The rank gate is for this distinct
three-copy frame and full \(U=BP_3\), not for a different old rank,
a zero reverse-zero weight, repeated labels, or the unrestricted
twenty-stage problem.

## Replay

The SymPy-only replay proves the symbolic remainder determinant,
checks the signed-cardinal degree and true tree-grade budgets,
and pins the old rank source. The complete analytic proof is
above; no Lean theorem is claimed.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python -B replay.py | diff -u expected.txt -
