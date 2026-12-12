# The dimension-one reflected-zero core also fails at fifth pure rank four

**Exact scoped theorem.** No real ordinary lower triangular twenty-stage
Runge–Kutta method has order fourteen with original ranks
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})
                =(12,14,15,16,18,19,20),\qquad f_5=4,
\]
and maximal clock-invariant \(\dim U=3\) in \(M_4\) whose
reflected-zero component \(U_0\) is one-dimensional.
Grade is rooted size minus one, \(M_j=\operatorname{Ann}E_{13-j}\),
\(K=M_3\). There is no initial containment, terminal, support
size or physical pivot-weight premise. This excludes precisely
this dimension-one fifth-four chart, not other rank tuples
or unrestricted width twenty.

## 1. The true fifth trace and its maximal forward core

Use forward \(C\), reflected \(Y=I-C\), and a nonzero
\(u\in U_0\), with actual physical support \(I\) at forward
clock one. We use the
[shared forward flags](../dirk14-width-twenty-full-twelfth-low-eighteen-support-reduction/README.md#1-two-exact-reverse-flags)
for \((e_6,e_7)=(12,14)\), full \(E_{12}\), not any
\(e_{11}=18\) or support conclusion: literal first forward
zero, true \(C(2)\), \(f_3=1,\ f_6=5,\ f_7=6\),
\(E_7=E_6+CE_6\), \(F_7=F_6+CF_6\), noninvariance of
\(F_7\), and invariant pure rank at most three inside \(F_6\).
The last fact uses the actual three-detector bank of
degree at most six after projecting an invariant subspace
of \(F_6\), forcing at least three projected seventh
directions by independent primitive values.

Because \(f_5=4,\ f_6=5\), invariant \(F_5\) would be
impossible by the outgoing two-detector test: the causal
same-clock pure quotient retains the exact ordinary scalar
moments, and \(x(x-a)(x-b)\mathcal P_1\) at its first two
distinct nonzero base-live clocks has zero numeric histories.
Its true primitive and omitted advances are in \(F_6\),
so the two independent primitive values cannot fit the
rank-one projected \(F_6/F_5\). Thus \(F_6=F_5+CF_5\).
The actual scalar models and pure bands give
\(E_6=E_5+CE_5\), since the scalar terms and their
clock multiples span \(\mathcal P_6(c)\).
The original
[reverse bands](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md#1-pay-the-actual-quotient-bands)
\(M_{4+j}=U+\xi\mathcal P_j(Y),\,0\le j\le2\), have
at least four distinct effective head labels.
Comparing \(M_6\cap Y^{-1}M_6=M_5\),
\(M_5\cap Y^{-1}M_5=M_4\), and
\(M_4\cap Y^{-1}M_4=U\) is exact: a head polynomial
of degree at most two times \(x\) cannot agree with a
polynomial of the old degree on at least four distinct
labels unless it has the requisite smaller true degree.
Taking annihilators gives \(E_8=E_7+CE_7,\ E_9=E_8+CE_8\)
and \(B_{10}:=E_9+CE_9=\operatorname{Ann}U\).
On the one clock of \(I\) these equalities prove
\[
 E_5|_I=E_6|_I=E_7|_I=E_8|_I=E_9|_I,\qquad
                      \dim E_5|_I=|I|-1 .
\tag{1}
\]
The last equality is an actual local annihilator count:
a vector supported on \(I\) killing \(E_9\) spans an
invariant line in \(M_4\), so lies in \(U_0=\mathbb Ru\).

For any \(f\in E_4\), \(u\odot f\) kills \(E_5\) by
grade \(4+5=9\), hence kills \(E_9\) by (1) and
its local support. It is proportional to \(u\), so
\(E_4|_I\) is constant. Thus \(2\le |I|\le4\):
\(u\) kills the unit, and \(f_4\ge2,\ f_5=4\) allow at
most two new local dimensions beyond the constant.
If \(|I|\ge3\), necessarily \(f_4=2\); otherwise the
unit \(F_4\)-to-\(F_5\) gain and its same outgoing
two-detector test give \(F_5=F_4+CF_4\), still constant
on \(I\), contrary to (1).

Write \(Z\) for the actual maximal forward invariant
part of \(F_6\), \(z=\dim Z\le3\). The true one-exit
bands can be seen directly. On \(H=F_6\cap Z^\perp\)
let \(T\) be the symmetric compression of \(C\) and
\(\ell\) its one-dimensional exit to \(F_7/F_6\).
If the Krylov span of \(\ell^*\) under \(T\) were not
all of \(H\), its nonzero orthogonal complement would
be \(T\)-invariant and kill the exit, hence be
\(C\)-invariant in \(F_6\), contradicting maximality
of \(Z\). Take \(w\in H\) nonzero orthogonal to the
first \(\dim H-1\) covectors of this cyclic list.
Its first \(\dim H\) clock powers stay in \(H\), and
the next leaves \(F_6\). They are independent (an
earlier dependence would close the orbit before that
exit). Thus
\[
               F_6=Z+w\mathcal P_{4-z}(C),\qquad
               F_7=Z+w\mathcal P_{5-z}(C).
\tag{2}
\]
Here \(w\) and its clock multiples are orthogonal to
\(Z\), and the clock support of \(w\) has at least
\(7-z\) distinct labels, else the latter band would
already be invariant by interpolation.
Because \(F_5\subset F_6\) and \(CF_5\subset F_6\),
multiplying the first band in (2) and comparing at
these labels gives \(F_5\subset Z+w\mathcal P_{3-z}(C)\).
The right side has dimension four, so this is the
exact maximal-core form of the actual \(F_5\).

If \(|I|\ge3\), \(f_4=2\) as just paid, and \(z\le2\)
by the
[forward core cap, §3](../dirk14-m4-forward-core-at-most-two/README.md#3-if-f5u_fw-the-projected-grade-five-bank).
Here only the forward \(f_5=4\) arm of that proof is
used. Its \(z=3\) ingress would be exactly
\(F_5=Z+\mathbb Rw,\ F_6=Z+w\mathcal P_1,\
F_7=Z+w\mathcal P_2\), with the true \(A,C\) pure
advances and exact real scalar quadrature through
thirteen. Causal earliest-pivot projection of \(Z\)
preserves those scalar moments; the actual omitted
advances come from \(AZ\subset F_6\), and its
two-step correction from \(CAZ,A^2Z\subset F_7\).
This supplies the degree-five/six two-head-bank
and three/five-debut tests in that section.
Their count uses only original projected base-live
proper labels, and all its scalar bounds and real
rank-one determinant require neither a literal
terminal nor any higher numerical rank.
Thus its contradiction at the fifth projected
debut really applies here. No old M4 chart
conclusion is imported merely by stage count.

## 2. At least three supporting raws force the impossible original slope

If some \(Z\)-profile is nonconstant on \(I\), its
clock-one localization \(z_1\) is still in the true
invariant \(Z\subset F_5\) and retains this variation.
By (1) \(u\odot z_1\) does not annihilate \(E_5|_I\):
otherwise it would be proportional to \(u\), making
\(z_1\) constant. Thus there is \(f\in E_5\) such
that the actual grade-ten vector \(z_1\odot f\)
has nonzero \(u\)-read. This vector is supported
on the whole clock-one fibre, not necessarily just \(I\).
Every \(k\in K\subset U\) kills it, hence has zero
\(U_0\) component. Both dimensions are two, so
\(K=U_{\mathrm{proper}}\), the sum of the nonzero
reflected clock components of \(U\).

Otherwise \(Z|_I\) is constant, and all its degree-five
local nonconstant trace comes from \(w|_I\) in (2);
clock multiples of \(w\) are scalar multiples of it
on \(I\). By (1), support at least three then means
exactly three raws with nonconstant \(w|_I\).
Since \(u\) kills \(1,w\), if there were just two
amplitudes on the three raws the two signed class
sums would vanish, including a nonzero singleton.
Thus its three values are distinct and
\(u^{\mathsf T}w^{\odot2}\ne0\) by the three-point
Vandermonde. The established \(z\le2\) makes
\(w,Cw\in F_5\), so \(w^{\odot2}\) and
\((Cw)\odot w=Cw^{\odot2}\) are both true grade ten.

Pair \(E_{10}\) with \(U\). Its kernel is exactly
\(B_{10}=U^\perp\subset E_{10}\), of rank seventeen,
whereas \(E_{10}\) has rank eighteen. Consequently
the two grade-ten profiles just constructed have
proportional \(U\)-reads. At \(u\) their common
nonzero value fixes the proportionality factor to
one (forward clock one). On any clock-local
\(v_\lambda\in U\) with forward \(\lambda\ne1\)
the same equality reads
\((\lambda-1)v_\lambda^{\mathsf T} w^{\odot2}=0\).
Thus the whole grade-ten pairing annihilates the
proper part of \(U\), again giving \(K=U_{\mathrm{proper}}\).

In either case the actual original omitted input
\(Q(vP_0(Y))\), \(P_0=x(x-a)(x-b)\), belongs to
\(U_{\mathrm{proper}}=K\): omission commutes with
\(Y\), and \(P_0(0)=0\).
Here \(a,b\) are the original first two proper
retained scalar witnesses and \(Q\) the original
causal \(U\)-omission. The buried-weight theorem,
§2, gives \(L(Q(vP_0(Y)))\ne0\) while \(L(K)=0\).
Its anchored histories include possible origins
and it does not require \(f_5=3\).
This contradicts all supports at least three.

## 3. The two-raw third-adjoint deletion uses neither f5=3 nor exterior-a

For support two, the
[contained-line fifth-four theorem](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-line-in-third-fifth-four-complete/README.md)
already covers \(U_0\subset K\). The
[early-tilt and literal-terminal trim](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-tilted-early-or-terminal-trim/README.md)
expressly covers either fifth rank and excludes original
literal terminal clock one. The remaining line is
tilted and nonterminal. If \(q_p=0\), for the true
\(M_2\) generator \(q\), the first guard of the
[alternate-clock guarded theorem](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-alternate-clock-guarded-complete/README.md)
also expressly covers either fifth rank without any
other receiver. We need only the tilted nonterminal
\(q_p\ne0\) case.

As in the early-tilt theorem, \(p<i_b\) reflected and
\(U\) has the three actual \(q\)-clock lines at
\(0,\sigma,\tau\), with \(K=q\mathcal P_1(Y)\).
The original literal terminal \(s\) is the first
\(\sigma\)-pivot, since its original nonterminal
\(\sigma=1-c_s\ne0\) has \(D_2(s)=b_s\sigma^2/2\ne0\).
Let \(r\) be the other proper pivot at \(\tau\).
If \(i_a<p<i_b\), both proper pivots are **strictly
before** \(i_a\): otherwise only one \(q\)-block could
be live through \(i_a\) (the origin pivot is still
future). A pivot cannot equal a retained witness.
Since the true \(\pi Nq=0\), causality would give
\(\pi NU=0\) at that retained row. Then the exact
projected \(D_2,D_3\in K\) equations have no omitted
advance and their positive-power inputs vanish
strictly before \(i_a\). They would force its diagonal
both \(a/2\) and \(a/3\), impossible.
This does not require \(a\) to be outside the core
labels or \(b\odot g=0\).

Any pivot \(r<p\) reflected with zero original \(b_r\)
would be a genuine later forward receiver \(r>p\)
with \(q_r\ne0\). The earlier forward anchor in
the second guarded alternate-clock theorem is
available: there are at least seven proper reflected
raw weighted labels by the nonnegative degree-thirteen
nodal square omitting reflected zero; at most
\(\sigma,\tau,a\) are seen among raw weighted proper
labels through \(p\), because only the two proper core
labels and the first retained proper label can
contribute there. A fresh label other than \(\tau\)
supplies an actual raw earlier than \(p\) forward
with clock distinct from \(c_r\) and from one.
Thus in a survivor any \(r<p\) reflected is weighted.
In particular \(i_a<p\) implies the actual weighted
\(r<p\) donor. If that donor is absent, \(p<i_a\) and
the only raw weighted proper label through \(p\) can
be \(\sigma\): there is no retained proper scalar
before \(p\), and the \(\tau\)-pivot has not appeared.
Equivalently if a zero-weight \(\tau\) pivot were
considered there, it has no omitted weight and has
already been excluded by the receiver. This is
precisely the alternate raw read used below.

To transfer the actual deletion, the
[initial pair preparation](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-same-clock-anchor-complete/README.md)
is valid at either fifth rank and uses the given
\(E_9\) pair equality, actual \(F_6\) column, and true
\(E_4\) source. The
[two-row order restoration, §§1–2](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-alternate-clock-two-row-order-restoration/README.md)
then uses true \(C(2)\), that pair equality, the nonzero
pair pool and terminal weight, and original \(D_1,D_2\).
Those sections use no \(f_5=3\) or final marked branch:
they give an actual lower triangular full-order array
with \(D_1=D_2=0\), exact grade-ten transport, and
unweighted synthetic \(p\) agreeing with the literal
clock-zero anchor through grade nine.

The
[third-adjoint actual trim, §§1–3](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-tilted-third-adjoint-actual-trim/README.md)
now applies **as these order and deletion calculations**.
If the earlier weighted \(r\) is absent, the true
original \(p\)-read above gives \(D_3(p)=\sigma D_2(p)\),
so the restored local third defect is already zero.
If that weighted pivot is present, the source
\(S^{-\mathsf T}((Y-\sigma)q)\in M_3\) and donors at
\(r,s,o\) are actual, with distinct reflected clocks
\(\tau,\sigma,0\); the source's latest nonzero row is
\(r\) by \(r<p\) reflected. The same exact true moments
and causal correction pay the local restored third
defect at \(p\), preserving full order. These are the
only raw-prefix premises of that calculation, repaid
above without its \(f_5=3\) exterior-\(a\) conclusion.
The subsequent literal redirect-and-delete uses only
the clock-zero match through nine, exact \(C(2)\),
\(D_1=D_2=0\) and \(D_3(p)=0\), not any repaired
\(E_{11}\), \(F_5\) or marked rank endpoint.
It yields the same impossible actual width-nineteen
order-fourteen tableau. This closes two raws as well.
