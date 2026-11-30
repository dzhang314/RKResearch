# Two repeated proper old groups cannot buy a rank deficit in this P4 chart

This is a scoped theorem for a moving real **seven-old
degree-four** bank with actual integrated copies at 0 and 1,
the latter last in old forward chronology. Its other five
physical rows are two nonflat proper repeats at distinct
\(l,r\) and one singleton at \(s\). All three proper
labels are nonzero, different from 1 and distinct. Assume
actual \(Ac=c^2/2\), a \(P_4\) decoder exact through size
five, and actual pure profiles through size seven at the
two old copies. These hypotheses hold in the
[literal two-repeat fixture](../dirk14-seven-old-two-proper-repeats-p4/README.md).
No restriction on the sign of the old or later weights is used.
The scope does not include a repeat of the origin, a different
old decoder degree, or a dirty new-stage compensation.

Write \(h=Ac^2-c^3/3\). With genuinely nonflat repeated
heights the old decoder's two-dimensional kernel is
\(\langle h,ch\rangle\), by true size-four and size-five
correctness. Thus the true scalar cubic defect and \(Ah\)
have affine \(h\) ratios, and all earlier rows pay
scalar powers \(0,1,2,3\). The final old copy's actual
row integrates \(P_5\), and annihilates each of
\(h,ch,c^2h,Q,S\), where \(Q=Ac^4-c^5/5\) and \(S=A(ch)\),
by its true rooted purity through size seven.

Let \(M=X(X-l)(X-r)(X-s)\). Pure scalar cardinal
interpolation on these four distinct sites, padding each
physical row by zero taps to any not yet visible label,
makes its actual \(Q\) value equal to
\(-JM+h T_*(X)\) on every row before the final copy.
Here \(T_*\) is a polynomial affine in the low ratios,
not an independently chosen profile.

## A dirty singleton is impossible

If \(h_s\ne0\), the three true \(h\)-moment comparisons
on the three distinct dirty labels force each pooled
height to vanish. In particular the terminal copy's
tap at \(s\) is zero. Its active scalar quadrature then
uses only \(0,1,l,r\). Exact degree five forces the
two interior Lobatto-4 nodes (by orthogonality of the
four-node hull through degree one), with aggregate proper
taps \(5/12\) each. Thus its \(Q\) test at the final
copy is \(-5(JM(l)+JM(r))/12\), because the height
terms cancel at both groups. The replay gives
\(JM(l)+JM(r)=(s-1)/300\) at those two Lobatto nodes.
It cannot vanish at the actual distinct singleton.

## A clean singleton leaves three old restore modes

If \(h_s=0\), the two pooled heights at \(l,r\) are
zero. Scalar degree five at the copy gives
\(I((1-X)M)=0\). Its \(Q\) read becomes
\(-I(JM)+\omega_1 JM(1)\), where \(\omega_1\) is the
terminal copy's own scalar tap. The integral term is
zero by integration by parts, and cardinal
\(\omega_1=JM(1)/M(1)\), so the true \(Q\) read forces
\(JM(1)=0\). Hence \(I(MP_1)=0\) and \(\omega_1=0\).
Each of the three remaining proper aggregate taps
\(\omega_l,\omega_r,\omega_s\) is live: otherwise the
degree-five nonnegative polynomial \(X\) times the squared
factors of the two other proper sites would vanish
on every active node but have positive integral.

The singleton cannot precede either first dirty label.
Before the second distinct proper label all earlier
nonzero clocks are equal, so their true height takes
one common nonzero value by the lower scalar equations.
A first new clean clock then has \(Ah=0\), forcing zero
aggregate tap on them, and cannot pay degree two
on origin and self. The two first dirty heights are
therefore live. Both repeats cannot precede the clean
singleton: comparison of the true cubic hull
\(X(X-l)(X-r)\) between its old and nonflat new
row at each repeated clock would give both
\(l=2r\) and \(r=2l\). Name \(l\) the first repeated
group. Then both its rows and the singleton occur
before the second \(r\) row.

On those rows the literal \((c-l)h\) input sees only
the original first \(r\) dirty donor. Therefore the
pooled \(S=A(ch)\) values at \(l\) and \(s\), after
killing the true affine \(Ah\) ratio and the original
pooled heights, are
\[
       (r-l)h_r J L_r(l),\quad (r-l)h_r J L_r(s),
           \qquad L_r=M/((X-r)M'(r)).
\]
The corresponding \(Q\) values are \(-JM(l),-JM(s)\).
The exact determinant of these two scalar primitive
pairs is, up to its live constant,
\[
    JM(l)J(M/(X-r))(s)-JM(s)J(M/(X-r))(l)
           =l^3s^3(s-l)^3/120\ne0 .
\]
Thus \(Q,S\) are genuinely independent modulo \(h,ch\).
Their decoded modes have primitives with double roots at
both old copies (the old copy kills both actual vectors),
so those primitives span \(B^2P_1\) with \(B=X(X-1)\).
Their pairwise diagonal restore determinant is a live
constant times \(-B^4\), nonzero off the old copies.
Thus no plain first-forward late row can restore both
modes at a distinct noncopy abscissa with only its
causal self. There is also the genuine leading degree-five
bush mode, giving three total size-six modes.

Finally \(cS\) supplies a fifth true old difference
direction through size seven. Indeed the terminal row
kills \(S\), but its actual \((c-r)S\) read is
\[
   (r-l)h_r\,I((X-r)J L_r)
      =(r-l)h_r\,\omega_r (1-r)^2/2\ne0.
\]
The first equality uses real scalar degree five on
\(0,l,r,s\), and the second follows by integration by
parts and evaluation of the resulting degree-five
polynomial \(L_r((1-X^2)/2-r(1-X))\).
This direction is independent of \(h,ch,Q,S\),
all killed by the terminal old row. Its genuinely
old decoded span (after the known kernel), together
with the distinct leading degree-five and degree-six
bush residuals, has full rank five through size seven.

This excludes gaining the proposed pure old rank slack
in the two-proper repeat chart, not an arbitrary late
closure. In particular using nonpure **zero-mass**
first-forward helper rows is outside the plain pure
diagonal restore obstruction.

    python3 -B replay.py
    sha256sum -c SHA256SUMS
