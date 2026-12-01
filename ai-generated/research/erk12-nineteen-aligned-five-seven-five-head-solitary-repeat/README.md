# A two-dimensional invariant core is forced into the first literal repeated clock

**Result.** Consider a protected real strict nineteen-stage
ordinary rooted ERK12 tableau with actual
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad
 (f_5,f_6)=(5,7),\quad F_6=F_5+CF_5,\quad
 (\dim L_4,\dim L_5)=(4,5),\quad r=5 .
\]
Suppose the true quadratic defect \(d=Ac-c^2/2\) belongs
to the invariant primal core \(U\), now of dimension two.
Then original stages \(4,5\) share the compulsory clock
\(p=2c_3\ne0\), and \(U\) has a genuine second invariant
direction supported on that very clock, independently
of whether \(c_2=p\).
The original grade-five primitive \(m=A(CAd)\) is
independent of \(d,Ad,CAd,C^2Ad\); its two literal
same-clock reads and those of \(Ad\) are independent.
The actual fifth room and sixth spread obtain the
exact polynomial description below.
This is a necessary geometry, not an exclusion of
\(r=5\), the noncore \(d\) branch, or width nineteen.

Use \(C=\operatorname{diag}(c),Y=I-C\), and grade
rooted size minus one. The
[actual clock-spread and alias ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four)
gives
\[
 \begin{gathered}
 F_6=U+wP_4(C),\quad F_5\subset U+wP_3(C),\quad
 f_4=3,\quad \dim U=2,\\
 F_7=U+wP_5(C)+\mathbb R (JF)(c),\qquad
 F=XD,\quad D=132X^5-330X^4+300X^3-120X^2+20X-1 .
 \end{gathered}
\]
Here \(P_j\) means degree-at-most-\(j\) real polynomials,
\(J\) is primitive from zero, \(U\) is the maximal
actual \(C\)-invariant subspace of \(F_6\), and there
are at least seven effective numerical head labels.
An effective label means that its actual localized
part of \(w\) is outside the local invariant part of
\(U\). In particular polynomial coefficient comparison
holds at these labels **modulo \(U\)**, even on one of
the original invariant clocks. There is no assertion
that all these labels are outside the support of \(U\).
The terminal clock is literal 1, every true \(F_6\)
read is zero there, and \(JF(1)=1/42\).

## 1. The invariant grade-three alternative independently spends two ranks

A literal duplicate stage is forbidden by the established
real width-eighteen floor: if two full padded incoming
rows agree, they give the same numerical values on all
rooted profiles by induction. Merge the later row's
outgoing coefficients and final weight into the earlier
same row, and delete the later stage, preserving strict
order and all genuine weights.

We first exclude \(F_3=U\) without assuming a first-five
repeat. There are at least two distinct nonzero numerical
clocks with nonzero **pooled** ordinary mass. Otherwise
\(X\) or \(X(X-a)^2\), with \(a\) the sole possible
nonzero scored clock, would have zero scalar quadrature
but positive integral on \([0,1]\), at genuine degree
at most three.
On each such fibre the constant 1 cannot be matched
at every physical read by \(U\): every localized
\(U\) member is genuine pure, so its actual ordinary
pooled read is zero, whereas the constant has that
nonzero pooled mass.

On each numerical fibre mark its first physical row
at which the constant cannot be matched over the
whole fibre prefix by a localized member of \(U\),
if it has one. Choose the first two distinct nonzero
such failures in physical chronology, of clocks
\(a_1,a_2\). There is one \(u\in U\) matching
\(H(c)=c(c-a_1)\) on all strict predecessors of
the second failure: interpolate separately on
the invariant fibres, requiring zero at the
already failed \(a_1\) and at zero. For every
\(q\in P_1\) both \(H(c)q(c)\) and \(q(C)u\)
are true through grade three, the latter because
it stays in \(U=F_3\). Their difference has zero
strict advance up to and including both failures.
The true primitive discrepancy
\[
                 A[H(c)q(c)-q(C)u]-(J[Hq])(c)
\]
is in \(F_4\). If it belongs to \(U\), its full
physical prefix reads through each failure
coincide with the constant \(-J[Hq](a_i)\) on
that failure's fibre; hence \(J[Hq](a_i)=0\),
since a nonzero value would give the prohibited
constant match there. Also \(J[Hq]\) is zero at
zero and its derivative is zero at zero and \(a_1\).
These five zeros with multiplicity exceed degree
four, so \(q=0\). Thus the displayed map gives
two independent classes modulo \(U\) in \(F_4\).
This contradicts \(f_4=3,\ \dim U=2\).
The argument uses actual \(A U\subset F_4\) under
the premise \(U=F_3\) and no scalar promotion
of \(U\) when this premise is not present.

In general \(F_3\) cannot have rank three:
otherwise \(F_3=F_4\) is \(C\)-invariant by
the genuine \(CF_3\subset F_4\), contradicting
the maximal invariant dimension two of \(F_6\).
Thus \(\dim F_3\le2\).
Since \(d\in U\) is nonzero (\(c_2=\lambda\ne0\)
by the no-origin-copy rule), \(d\) cannot see
two numerical clocks. If it did, \(d,Cd\)
would be independent in \(F_3\) and span \(U\),
the excluded case above. Hence \(d\) has the
one-clock support \(\lambda=c_2\), and
\(d_2=-\lambda^2/2\ne0\).

Put \(v=Ad\). Its literal row-3 read is nonzero:
if \(A_{32}=0\), then \(d_3=-c_3^2/2\); either
\(c_3=0\) is an origin copy, or \(d_3\ne0\)
forces \(c_3=\lambda\), a row-2 copy.
So \(v_3=d_2 A_{32}\ne0\) and \(v_2=0\),
giving independence from \(d\).
If \(v\in U\) then again \(F_3=U\),
impossible. Thus \(v\notin U\) and
\[
                  F_3=\mathbb R d+\mathbb R v .
\]
Write \(v=u_v+wR(c)\), \(u_v\in U\).
The actual \(v,Cv,C^2v,C^3v\in F_6\) and
the effective seven-label comparison force
\(0\ne R\in P_1\): a first degree-five
overflow above \(P_4\) would occur within
these three extra marks, and cannot agree
with degree at most four on the seven
effective labels. Consequently \(d,v,Cv\)
are independent and
\[
                          F_4=\mathbb Rd+vP_1(C).
\]
The localized grade-four \(d^2\) lies in \(U\),
and \(F_4\cap U=\mathbb R d\) by this genuine
polynomial comparison. Thus all its nonzero
\(d\)-reads equal \(d_2\).

The localized genuine \(d\odot v\in F_5\)
belongs to \(U\) and is zero at row 2.
If nonzero, it and \(d\) span \(U\) already
in \(F_5\). Then the genuine \(vP_2(C)\)
adds three independent directions modulo \(U\),
so \(F_5=U+vP_2(C)\) by its rank five.
Its \(C\)-spread would have rank at most six
(\(U+vP_3(C)\)), contradicting the true full
rank-seven sixth spread. Therefore
\[
                             d\odot v=0 .
\]

## 2. The original first-five debit and the required extra pole

Sections 1–3 of the
[genuine first-five calculation](../erk12-nineteen-aligned-five-seven-six-head-solitary-first-five/README.md)
now apply with their **literal** low hypotheses:
\(F_3=\mathbb Rd+\mathbb Rv,\ F_4=\mathbb Rd+vP_1\);
\(d\) is one-clock, has constant nonzero \(d_2\)
on its support, and \(d\odot v=0\).
Their real width-eighteen no-duplicate guard is
unchanged. No rank-one hypothesis on the full
\(U\) is used in those local equations: the
grade-four invariant part there is just
\(\mathbb Rd\), as now proved.
In particular true \(d_3,d_4,d_5\) are zero
by the same literal duplicate argument, and
with \(t=c_3\ne0\) and \(T=v_5/v_3\) one has
\[
 \begin{gathered}
 p=c_4=c_5=2t,\qquad v_4=-4v_3,\quad T\ne-4,\\
 A_{43}=4t,\qquad A_{53}=t(4-2T)/3,\qquad
 A_{54}=t(T+4)/12,\qquad v_3\ne0 .
 \end{gathered}
\]
The zeros, other repeats, and original
\(d_5\ne0\) branch were all handled in that
calculation. Here \(T=0\) is **not** discarded:
the extra invariant direction can make that
row nonhonest despite \(v_5=0\).

Now \(m=A(Cv)\) is a true pure grade-five
primitive. Its actual pair reads are
\[
           m_4=4t^2v_3,\qquad
           m_5=-\frac43 t^2 v_3(T+1).
\]
The local determinant of \((v,m)\) on physical
\(4,5\) is
\[
                        \frac43 t^2 v_3^2(T+4)\ne0 .
\]
If every \(U\)-vector were zero on those two
rows, the same-clock numerical features of
\(F_6=U+wP_4\) there would be one-dimensional,
contradicting this determinant.
Thus the split local \(U\) room at \(p\) has
a nonzero read on one of physical 4 or 5.
That is independent of \(d\), whose two
reads are both zero. There is therefore a
true localized \(u\in U\) at \(p\) with
\[
           U=\mathbb R d+\mathbb R u,\qquad C u=p u .
\]
If \(p=\lambda\) subtract a multiple of \(d\)
to arrange \(u_2=0\); otherwise it is automatic.
This is a support statement about the actual
invariant core, not a numerical one-coordinate
axis or a presumed root of the terminal model.

The same nonzero determinant proves \(m\notin
\mathbb Rd+vP_2(C)\), whose pair reads are all
proportional to \(v\) at the common clock.
Consequently the genuine fifth flag is
\[
                  F_5=\mathbb R d+vP_2(C)+\mathbb R m .
\]
In addition \(F_5\cap U=\mathbb Rd\):
if it were all of \(U\), the previous
\(U+vP_2\) growth contradiction would apply.
In the gauge \(w_2=0\), the actual \(v_2=m_2=0\)
and \(u_2=0\) remove both \(d\)-coefficients.
Write
\[
              v=a u+wR(c),\qquad m=b_0 u+wM(c),\qquad
              R\in P_1,\ M\in P_3 .
\]
Since \(F_6=F_5+CF_5\), comparison modulo
\(U\) on the seven effective labels gives
\[
                            RP_3+MP_1=P_4 .
\]
In particular \(\gcd(R,M)=1\).
At physical 3 both invariant reads are
zero (\(d_3=0,\ c_3\ne p\)); hence \(w_3\ne0\)
and \(R(t)\ne0\), and strictness \(m_3=0\)
gives \(M(t)=0\).
At the repeated clock \(p\) the \(2\times2\)
coefficient matrix with rows
\((a,R(p)),(b_0,M(p))\) is nonsingular,
because the literal \((v,m)\) reads at
physical 4 and 5 are independent.
This keeps the actual case \(R(p)=0\):
then \(a,M(p)\) are nonzero and the
repeated \(v\)-read is a true core read,
not a value obtained by division by \(R(p)\).

## 3. Genuine grade-seven multiplication clears the old quadratic support

The actual \(d\odot m\in F_7\) is localized
at \(\lambda\). Its terminal-zero read removes
the \(JF\) component in \(F_7\).
Modulo \(U\), a polynomial head of degree at
most five vanishes at all effective labels
off \(\lambda\), at least six distinct sites.
It must be zero. Thus \(d\odot m\in U\).
Its row-2 read vanishes since \(m_2=0\),
so its only possible remaining part is
a multiple of \(u\), also impossible:
the product is zero at physical 4 and 5
whereas \(u\) is nonzero on at least one.
This proves the genuine \(d\odot m=0\).

On the support of \(d\), \(v=m=0\).
If \(\lambda\ne p\), then \(u=0\) there
and \(\gcd(R,M)=1\) forces \(w=0\) there.
If \(\lambda=p\), the same nonsingular
literal \((u,w)\)-to-\((v,m)\) coefficient
matrix just proved forces both \(u=w=0\)
on those reads. Thus the original \(d\)
support is disjoint numerically from
both \(u\) and \(w\), independently
of the coincident-core status.

In particular all physical \(d\)-support
peers agree on \(E_6=P_6(c)+F_6\).
Their independent one-clock contrasts
belong to the invariant dual core \(K\)
of \(W=\operatorname{Ann}(E_6)\).
With the actual
[dual head decomposition](../erk-midpoint-adjoint-no-first-saturation/README.md#3-exact-original-fourth-grade-head-only-at-its-stated-rank),
\(\dim K=5-q\), so there are at most
\(6-q\) actual nonzero \(d\) coordinates.
At \(q=5\) this is only literal raw 2:
the localized \(Bd\), \(B=\operatorname{diag}(b)\),
annihilates \(E_6\) by the true grade-two
pure against grade six, so lies in \(K=0\).
No zero weight is asserted individually
when \(q<5\).

These are necessary original-tableau
conditions. They do not exclude the extra
\(p\)-localized direction; both \(p=\lambda\)
and \(p\ne\lambda\), both \(R(p)\) statuses,
and \(T=0\) have been retained unless separately
ruled out later.
The rank and chronology arguments are
written. The small
[PairReadArithmetic.lean](PairReadArithmetic.lean)
checks the cleared determinant and grade
payments; the reused first-five packet's
coefficient replay is unchanged.
