# The noninvariant-third rank-two DIRK14 case has a small signed local trace and a genuine moving advance

**Exact necessary result.** Take a real ordinary order-fourteen
twenty-stage lower triangular tableau of original ranks
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(f_5=4\), with maximal clock-invariant \(U\subset M_4\)
of dimension two. Assume \(K=M_3\ne U\).
Use grade rooted size minus one, \(M_j=\operatorname{Ann}E_{13-j}\),
\(C\) the original clock, and \(M_2=\mathbb Rq\).
Then \(q\) is clock-local, its actual support has two,
three or four raws, and \(k=A^{\mathsf T}q\) belongs to
\(K\setminus U\). The only nonalgebra trace on the actual
\(q\)-support is a four-distinct-amplitude plane with
constant grade-four trace. In the \(f_4=3\) subcase
the whole invariant support is one genuine
same-clock triple or two genuine same-clock pairs,
with actual equality through grade nine. If the latter
two pairs have distinct clock labels, the other line
has a genuine quadratic reverse escape and the
conditional numerical suffix bound in §3.
These are structural restrictions, not a stage-count
exclusion.

## 1. Original strips and actual local traces

The [invariant-third companion, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-two-invariant-third-fifth-four-class-fold/README.md#1-original-split-and-the-exact-local-trace)
pays the following shared statements **before** its
\(K=U\) specialization. One has \(q\in U\); otherwise
\(q,Cq\) span \(M_4/U\) and their next clock advance
would make all of \(M_4\) invariant. As \(K\ne U\),
their intersection is \(\mathbb Rq\), so \(Cq\) lies in
that line. In particular \(q\) is supported on an
actual single numerical clock. If \(h\in K\setminus U\),
the original first-dependence argument gives
\(M_4=U+h\mathcal P_1(C)\). Clock advance then gives
\[
                     M_5=U+h\mathcal P_2(C),\qquad
                     M_6=U+h\mathcal P_3(C).
\]
A dependence at the quadratic step would make \(M_4\)
invariant and a dependence at the cubic step would
make \(M_5\) invariant. The latter is excluded by
the genuine reflected two-detector test with original
degree-four discrepancy; the companion also gives the
reflected degree-six three-detector exclusion of
invariant \(M_6\). As the \(M_4\to M_5\to M_6\) steps
have codimension one, a new clock-local covector at
either step would make that next entire space invariant.
Thus neither step has any new local annihilator.

On any subset \(I\) of one actual clock, ordinary trace
duality therefore gives the same local traces for \(E_7\)
and \(E_9\): a local annihilator extended by zero is an
actual clock eigenvector of \(M_6\) or \(M_4\), respectively,
and in both cases these covectors are precisely the supported
part of \(U\). The companion's forward tests at the unit
gains give \(F_6=F_5+CF_5,\ F_7=F_6+CF_6\) without
a \(K=U\) premise. Scalar powers give the corresponding
\(E\)-steps, equal on a single clock. Hence on \(I\)
\[
               E_5|_I=E_6|_I=E_7|_I=E_9|_I .
\tag{1}
\]
This is an exact trace equality, not just a numerical
polynomial fit.

Let \(J=\operatorname{supp}q\) and let \(d_J\) count the
dimensions of \(U\) supported on \(J\). The common trace
\(W=E_5|_J\) in (1) has dimension \(|J|-d_J\).
It is totally isotropic for the **actual** signed
diagonal form \(\sum_{i\in J}q_i x_i y_i\),
by original \(E_5\odot E_5\subset E_{10}\) and
\(q\in M_2\). The form is nondegenerate on this
support; the unit is in the trace and isotropic,
since \(q\) kills the unit. By inertia the dimension
is at most the smaller of the positive and negative
inertias, hence at most \(\lfloor|J|/2\rfloor\).
Thus \(|J|\le2d_J\le4\), and \(|J|\ge2\).

For \(|J|=2\), its trace is the constants. For \(|J|=3\),
necessarily \(d_J=2\), and again the trace is constants.
For \(|J|=4\), \(d_J=2\) and \(W=\operatorname{span}(1,w)\)
with a nonconstant actual fifth trace \(w\).
The signed tests of \(1,w,w^{\odot2}\) vanish. If \(w\)
has at most three distinct values, Vandermonde gives
zero signed sum in each value class. Since each
\(q_i\) on \(J\) is nonzero, the only possibility
is two pairs; the trace is their class constants.
Otherwise all four \(w_i\) are distinct. The
\(E_4|_J\) trace multiplies \(W\) into itself by
\(4+5=9\) and (1). Any nonconstant element
of that trace would generate \(W\) with \(1\)
and make \(W\) an algebra, contradicting the four
distinct values. Thus in the four-amplitude case
the true \(E_4|_J\) trace is constant.

## 2. The first transpose of q is genuinely moving

Suppose \(A^{\mathsf T}q\in U\). It belongs to \(K\)
by the actual \(M_2\to M_3\) advance, so this would give
\(A^{\mathsf T}q\in\mathbb Rq\).
Then every unary-root field of grade twelve would
be \(q\)-annihilated, because its child has grade
eleven. We also have the same conclusion for every
nonunary root, independently of that hypothesis.

In the algebra cases of §1, if all the child
advances have grade at most nine, their actual
traces lie in the common algebra. If one advanced
grade is ten or eleven, the other grades have
total at most two and give constants on this one
clock by true \(C(2)\); the single large factor
is itself \(q\)-annihilated by its genuine grade.
In the exceptional plane, a varying child factor
has advanced grade at least five, since \(E_4|_J\)
is constant. With one varying factor its grade
is at most eleven and \(q\) kills it. With two
varying factors both have grade at most seven,
so both lie in \(W\) and their product is
literally \(q\)-annihilated by isotropy.
There cannot be three at total grade twelve.
These are all original root products. It follows
that \(q\) would kill all of \(E_{12}\), contrary
to its full original rank. Hence \(k=A^{\mathsf T}q\)
is a genuine choice of \(h\) in the strips above.
This is a local root-grade argument, not a
presumption of same supports after transformation.

## 3. The fourth-three subcase and its actual suffix test

Now suppose \(f_4=3\). The true gain to \(F_5\) is
one. If \(F_4\) were invariant, the forward
two-detector test of the companion applies to the
degree-four primitive: both its genuine discrepancy
and the omitted advance are in \(F_5\), so the
projected rank would be at most one. Its two true
primitive reads require rank two by the three
double roots. Thus \(F_5=F_4+CF_4\), whence the
local trace in (1) agrees also with \(E_4\).
On the actual support of each clock eigenspace of
\(U\), that common trace is a unital real
coordinatewise algebra: its products are original
grade at most eight and thus in the same local
\(E_9\) trace. As in the companion, polynomial
interpolation of a separating element gives the
actual class indicators, so \(U\) is the direct
zero-sum bank of those same-clock classes.
Dimension two gives one triple or two pairs;
their equality at this ingress is through \(E_9\),
not an imported equality through \(E_{10}\).

If there are two pairs at distinct clocks, the
first one supports \(q\) and the other supports a
line with generator \(u_\sigma\). At that other
pair the \(E_{10}\) trace is full: its local
annihilator comes from \(K\), and any such supported
covector would be in \(K\cap U=\mathbb Rq\), which
has a different clock. Thus some original
\(E_{10}\) field distinguishes this pair and
is read by \(u_\sigma\). Every nonunary grade-ten
root is constant there, as each advanced factor
has grade at most nine. The distinction must
therefore arise from \(A E_9\). In the original
transpose strip write
\[
          A^{\mathsf T}u_\sigma=u_*+kR(C),\qquad
                         u_*\in U,\quad R\in\mathcal P_2 .
\]
The leading quadratic coefficient is nonzero:
otherwise this covector would belong to \(M_4\)
and kill the entire actual \(E_9\). This is the
claimed exact escape, paid at its true grade.

At any physical column strictly after the last
nonzero raw of \(u_\sigma\), the transpose value
is zero by original causality. If that column
is outside \(\operatorname{supp}U\) and \(k_i\ne0\),
it forces \(R(c_i)=0\). Thus at most two **distinct
numerical labels** of such later head-live columns
are possible. Shared numerical labels, including
one shared with a core but off its physical
support, count just once. No pooling of \(k_i\)
is used; even a repeated label whose signed pool
vanishes is a root when there is an actual nonzero
off-support column there. This is not a bound on
the number of physical raws. No arithmetic or
broader exclusion is claimed.
