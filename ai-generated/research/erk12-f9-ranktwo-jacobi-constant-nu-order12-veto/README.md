# The constant affine mirror numerator is also excluded at order twelve

This closes the remaining constant-residue case in the
[rational two-mean terminal-one chart](../erk12-f9-ranktwo-jacobi-affine-nu-order12-veto).
The physical scope is unchanged: one paid rough mirror,
eight distinct off-contact clean clocks, and one last clean
clock 1. It does not exclude arbitrary 19-stage tableaux.
A [positive exact first-two ingress](../erk12-f9-ranktwo-jacobi-constant-ingress)
shows that the low constant geometry is nonvacuous.

Use the actual notations and head of the
[nonconstant-affine proof](../erk12-f9-ranktwo-jacobi-affine-nu-order12-veto).
Its two first covectors, original chronology and safe source
ranks hold irrespective of the residue numerator:
\(M_0=\lambda T,\ M_1=\lambda T^2/2\), and the actual mirror
annihilates \(z_u\) through size nine. Here \(T=1-X\),
\(Q_j=\lambda T^j B\), \(M_j=Q_j+t^j\nu\),
\(t=1-r\ne0\), \(N=\nu B\), and the last clean
coordinate's clock is 1. The mirror is after the latest
off-contact clean row. Its only possible outgoing
compensated tap is into the final unit row, invisible
to every positive outer \(T\)-mark. A zero mirror row is
eliminated by its literal duplicate and the known stage
floor; take \(\nu=L_8\) times a nonzero constant here.

The actual size-six images \(U_h=BEh\) satisfy
\[
        \nu T^j U_h=0\quad(j=0,1,2).
\]
These follow from true marked parents and \(\nu z_u=0\)
through nine after subtracting their controlled old
contact-zero brackets. Hence \(U_h/K_3\) interpolates
to degree at most four on the eight off-contact clean
sites. At least one actual source has degree exactly
four. Indeed, if all have degree at most three, then
the true direct \(T^1,\ldots,T^5\) reads imply for each
\(h\) that \(U_h-Jh\) on those sites is the evaluation
of \(X\) times a multiple of the monic fifth Jacobi
polynomial for \(X(1-X)dX\). The unit atom does not
contribute. Some nonzero \(h\) in the actual
two-dimensional \(H_6\) kills its single coefficient;
this has \(Jh\) with all three contact double roots
and is incompatible with strictness at the first
off-contact clean row. Thus one \(h\) has genuine
degree four, and for it
\(\nu T^3U_h\ne0\) by leading interpolation, whereas
the first three reads above remain zero.

As already derived from original safe sources,
\[
 D_2=Q_2-\lambda T^3/3\in \nu\mathcal P_1,\qquad
 D_3=Q_3-\lambda T^4/4,\quad N\in \nu\mathcal P_2
\]
on the eight off-contact clean sites; all are zero
at the last clean coordinate. The following **actual**
cost-six comparisons earn the missing degree losses:
\[
               D_2 T^2 U_h=0,\qquad
               D_3 T U_h=0,\qquad N T U_h=0
                     \quad(h\in H_6).
\]
Here:
- Apply the genuine \(M_1 B\) to the original
  \(T^2\)-marked parent of \(h\) through size nine.
  The original \(M_1 B\) read through nine is earned
  by the one-mark output on the unary parent,
  subtracting its \(K_3\mathcal P_6\) bracket.
  At the \(T^2\)-marked parent the old bracket is
  in \(K_3\mathcal P_5\), already paid by \(Q_2=2M_1 B\).
  Therefore the remaining row is \(Q_2 T^2 U_h\)
  with continuous target
  \(2\int T J^2(T^2Jh)=\frac13\int T^5 Jh\).
  The actual direct five-mark row \(Q_5Eh=\lambda T^5U_h\)
  has exactly three times this target.
- Apply the genuine \(M_1 T B\) to the
  \(T\)-marked parent of \(h\) through size eight.
  This row is earned by the one-mark output on the
  one-marked parent and subtraction of its bracket.
  Now the original old bracket is in \(K_3\mathcal P_4\),
  already paid by \(Q_3=2M_1 T B\).
  The remaining \(Q_3 T U_h\) target is
  \(2\int T J(T J(TJh))=\frac14\int T^5 Jh\).
  This is one fourth of the true direct five-mark read.
- From \(\nu z_u=0\) through nine, subtracting an original
  unary-parent bracket gives \(N z_u=0\) through eight.
  On the \(T\)-marked parent of a size-six source,
  its contact-zero bracket is in \(K_3\mathcal P_4\)
  and is already killed by \(N E\). Thus \(N T U_h=0\).

All these original outputs have size at most twelve,
and no transfer term is silently dropped. The outer
positive \(T\) marks kill the only terminal receiving
transfer, and \(w\) is never read at an interior
position by \(\nu\) or \(B\). This argument works
with arbitrary real signs of all live masses.

Each of \(D_2 T^2 U_h,D_3 T U_h,N T U_h\) is a
combination of \(\nu T^j U_h\) for \(j\le3\).
Since its \(j=3\) amplitude is live for some \(h\),
the linear coefficient of \(D_2/\nu\) and the
quadratic coefficients of \(D_3/\nu,N/\nu\) are all
zero. Therefore the three physical rows are exactly
\[
 Q_2=\lambda T^3/3-(2ta/3)\nu,\qquad
 D_3=\nu P_1(T),\qquad N=\nu R_1(T),
\]
with \(a=1-X_v\) at the latest off-contact clean
stage and \(P_1,R_1\) affine. The term \(-2ta/3\)
again follows from the actual short column at \(v\).
These are the *same literal* three late equations
in the nonconstant-affine proof; only their
derivation from the true original words differed.
Its factored cross product
\(-a d^2(d-a)(d-c)^2/[4(3a-2c)]\), the \(3a-2c=0\)
case, and the unused/dead-column dispatch apply
without change. The order-twelve chart is closed
for both residue types.

With Python 3:

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

The symbolic three-column factor and dead branches are
independently executable in the accompanying nonconstant
packet. No Lean or unrestricted real order-twelve
stage bound is claimed.
