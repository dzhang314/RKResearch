# Real original DIRK14 high-head local escape: the final three physical rows are live, doubled, and terminal

**Scope.** Keep the true full-\(E_{11}\), original \(M_5\) gain at real
width 19 and ordinary order 14, \((k,z_{\rm core})=(2,2)\),
saturated \(f_5=4\), nonzero numerical \(q\)-pools,
\(\gamma\ne0\), escaping \(f_4=2\), and the still possible
simultaneous overlap chronology at proper \(\tau\).
Write \(m=b\odot v\) for the original genuine fourth
adjoint and \(i<j\) for the physical double
[already proved penultimate](../dirk14-m5-nonzero-pool-high-head-penultimate/README.md):
\(j=18\), \(s=19\).

Then the latest retained literal class with nonzero pooled
\(m\) is exactly the **singleton physical row 17**, and \(i<17\).
Writing \(r=17,\ u=1-c_{18},\ y=1-c_{17}\), these are distinct
nonzero reflected clocks and \(b_r v_r\ne0\). Their actual
matrix entries satisfy
\[
 \begin{split}
 A_{rr}&=\frac{y(2y-3u)}{6(y-u)},&
 A_{18,r}&=\frac{b_r y^3}{6b_{18}u(y-u)}\ne0,&
 b_{19} A_{19,r}&=\frac{b_r y(3u-y)}{6u}.
 \end{split}
\]
The actual fourth reverse defect with normalization
\(D_4=N(Y^3b)-Y^4b/4\) satisfies
\((D_4)_r=b_r y^3(y-2u)/12\).
These statements concern the original raw rows and may include
\(c_r=\tau\); there is no assertion that the individual \(w_r\)
must be nonzero or that the remaining tableau is impossible.

## 1. The signed double removes a spurious latest drift

Use the [literal \(E_{10}\) classes and exact advance](../dirk14-m5-nonzero-pool-high-head-local-escape/README.md).
Normalize \(d=D_3=\delta(e_j-e_i)\) in forward indices,
with \(\delta=d_j=b_j u^3/6\ne0\).
For \(K=\rho/\delta\ne0\) we have the actual row identity
\[
            A_{j,*}-A_{i,*}=K m^{\mathsf T}
                       +\sigma(e_j^{\mathsf T}-e_i^{\mathsf T}).
\tag{1}
\]
The reflected chronological order is decreasing forward index.
The only ordinary weighted row after \(j\) in forward order
is the literal terminal, where \(Yb=0\).

In the literal \(E_{10}\) class partition choose the
**earliest forward representative** of each class. Let \(r\)
be the largest of its indices for which the class sum of
\(m\) is nonzero. This is a nonempty set: all eleven distinct
actual head labels have nonzero numerical \(m\)-pool.
For a singleton physical \(k>r\), one has \(m_k=0\).

Suppose an index \(k>r\), \(k\notin\{i,j,s\}\), has
\(Y_k b_k\ne0\) and choose the largest such \(k\).
If \(k>i\), the only earlier reflected proper weighted input
to \(k\) is at \(j\); the tap is \(A_{j,k}=K m_k=0\)
by (1) and forward triangularity at \(i\).
So the actual quadratic and cubic reverse identities at
this row, where \(d_k=0\), force the diagonal both
\(Y_k/2\) and \(Y_k/3\). This is impossible.

If \(k<i\), through reflected row \(i\) the proper weighted
inputs can only be the shared clock \(u=Y_i=Y_j\).
Thus \(Y^2b=uYb\) on its entire actual reverse prefix.
The true \(N(Yb)=Y^2b/2\) therefore gives
\(d_i=b_i u^3/6\), without assuming \(b_i\ne0\)
before this calculation. Since \(d_i=-d_j\), it follows
that \(b_i=-b_j\ne0\). The two possibly earlier proper
weighted inputs to \(k\) now cancel:
for \(Yb\) their combined tap is
\(b_j u(A_{j,k}-A_{i,k})=b_j uK m_k=0\),
and for \(Y^2b\) it is \(u\) times that.
Again the diagonal conflict holds at \(k\).
Thus there is no such \(k\), including at the duplicate
clock itself if it is a different literal class.

If \(r=i\), the same shared-clock computation gives
\(b_i=-b_j\), so its class sum of \(m\) is zero, contradiction.
Hence \(r\) is a singleton. Its clock is not 1:
if \(Y_r=0\), the true \(N(Yb)(r)\) must be zero.
Yet the sum of earlier reflected proper taps is
\(b_j uK m_r\ne0\), directly if \(r>i\), or after
the just-proved common-clock cancellation \(b_i=-b_j\)
if \(r<i\). This also proves that, at \(r\), the effect
of the earlier proper weighted inputs to \(Yb\) is
exactly \(b_j uK m_r\), and to \(Y^2b\) it is \(u\)
times this value, regardless of the order of \(i,r\).

## 2. No physical ghost can follow both \(i\) and \(r\)

The proper-weight argument shows that every singleton
\(k>r\) other than the terminal with \(c_k\ne1\) has
\(b_k=0\). A singleton \(k>r\) at numeric clock 1
is again either a head with \(v_k=w_k\ne0\)
or the physical mask \(H\), by the actual terminal
equation (the overlap is proper).
In the first case \(m_k=0\) gives \(b_k=0\);
in the second case its class has zero pooled weight
and is a singleton because the duplicate clock is
not 1. Thus every physical stage \(k\) with
\(\max(i,r)<k<j\) has \(b_k=m_k=0\).
Equation (1) gives \(A_{j,k}=0\). The true first
reverse equation then forces \(A_{s,k}=0\):
the only ordinary weights later than \(k\) that might
contribute were \(j,s\). No earlier row in the
retained prefix taps this interval, and \(i\) is
already in that prefix.

They are therefore honest removable trailing stages
by the rooted restriction induction of the
[penultimate proof](../dirk14-m5-nonzero-pool-high-head-penultimate/README.md).
This covers any shared numeric clock, including the
literal terminal clock and the duplicate clock.
The same pinned unrestricted characteristic-zero
all-tree DIRK14 floor applies to the resulting
smaller tableau. Since \(j=18\), it gives
\(\max(i,r)=17\).
At this point the alternatives are \(r=17, i<17\)
or \(i=17, r<17\). In the latter the double is
adjacent \(17,18\) and \(b_i=-b_j\), by the
true prefix computation in §1.

## 3. The adjacent cancelling double is physically impossible

Suppose \(i=17,j=18\) and \(b_i=-b_j\).
Its one class then has zero ordinary mass.

Away from \(\tau\), the
[eleven-head arithmetic](../dirk14-m5-nonzero-pool-high-head-fixed-clean-exclusion/README.md)
makes every regular head class have nonzero ordinary
mass \(\gamma Q_r/P(r)\): it is the sole nonzero-\(v\)
class at that clock, and its \(m\)-pool is \(\gamma Q_r\ne0\).
Each independent off-\(\tau\) scalar clean class has
the fixed positive ordinary mass; the normalized
covector \(t_C\) is its literal evaluation.
At a non-scalar clock there cannot be a class with
\(w=0,H=0\) off \(\tau\), because it would read
one on the local unit but zero on the entire pure
span, furnishing another scalar axis.
Thus the only zero-mass class outside \(\tau\)
eligible to be the double is \(H\).
But the first physical nonzero forward clock \(t\)
has original \(A_{tt}=c_t/2\) by true \(C(2)\)
and all earlier \(c\)-entries zero, so has genuine
\(h_t=c_t^3/6\ne0\).
It is in \(H\). If \(H\) first occurred at \(i=17\),
every preceding clock would be zero, incompatible
with eleven distinct head labels in the complete
physical bank. So the adjacent double cannot be \(H\).

If the duplicate has clock \(\tau\), it is a class
in the \(H\)-zero four-class local geometry (the
mask \(H\) was just excluded even if it shares \(\tau\)).
Let \(P_\tau\ne0,\ \beta_0=L_\tau\ne0,\
\beta_P=\gamma Q_\tau/P_\tau\ne0\) as in the
[actual local escape](../dirk14-m5-nonzero-pool-high-head-local-escape/README.md).
Both target evaluations \(t_C,t_H\) are literal classes
in this zero-mass subcase, as follows.

* If \(\kappa\ne0\), at least one of the four \(v\)-classes
  has zero ordinary mass. The hull \(R\) of the at most
  three ordinary-nonzero classes and its shift \(vR\)
  give \(R(0)=R(P_\tau)=0\) by the paid degree-four
  moment formula. The ordinary class weights on
  those live values are then uniquely determined
  by Vandermonde; they must be exactly \(\beta_0,\beta_P\)
  on \(0,P_\tau\), with zero on the other two.
  At \(0,P_\tau\) the true square gives \(Z=0\).
* If \(\kappa=0\), each \(v=0,P_\tau\) side has two
  distinct \(Z\)-classes and a nonzero mass.
  One zero ordinary class forces the other class of
  that side to have \(Z=0\), since its side's \(bZ\)
  read vanishes. Its \(bZ^2\) read then vanishes,
  so the other side also has zero \(bZ^2\) by the
  global \(B(Z^2)=0\). The monic two-value hull
  and its nonzero side mass force a zero \(Z\) value
  there as well. The side \(bZ\) reads give zero
  ordinary mass on the two nonzero \(Z\)-classes.
  Again the two target classes are literal.

Consequently the double at \(\tau\) has to be one
of the two off-target classes with nonzero \(Z\).
In the three-dimensional local numerical trace on
\(H=0\), an evaluation at a target is \(t_C\) or
\(t_H\) itself. Neither can be among the first two
independent \(H\)-zero class evaluations if their
first carriers are simultaneous. Indeed if one
target is first independent, the other has not
entered. If a target is second independent and
the first read is off-target, their two-dimensional
span contains a nonzero \(Z\)-read; it cannot contain
the entire two-dimensional plane spanned by
\(t_C,t_H\), which kills \(Z\).
If the first two reads are both targets, their
entries are distinct. Those exhaust possibilities.
Any separate \(H\) coordinate is independent of this
trace and cannot affect those statements.
The first two distinct nonmasked classes must
therefore be the two off-target classes.
If one of their first occurrences were \(i=17\),
the two literal target classes must both occur
strictly later. Stage 18 is the same off-target
and stage 19 has clock 1, not \(\tau\).
This is impossible.

This closes the adjacent alternative using its
signed zero ordinary class, not a deletion of the
two weighted physical stages. It leaves \(r=17,\ i<17\).

## 4. The first two proper reverse rows are literal

At now-literal \(r=17\) in reflected order, the only
earlier proper weighted row is \(j=18\), because
\(s=19\) has reflected clock zero. Put \(y=Y_r\ne0\).
Using \(d_r=0\), divide the true \(N(Yb)\) and
\(N(Y^2b)\) reads by the nonzero \(b_r\) to get
\[
 \begin{split}
 y A_{rr}+T&=y^2/2,\\
 y^2 A_{rr}+uT&=y^3/3,\qquad
 T=A_{j,r}b_j u/b_r.
 \end{split}
\]
Thus \(6(y-u)T=y^3\ne0\), which guards \(y-u\)
and \(A_{j,r}\). Solving gives the first two
claimed formulas. With \(i<r\), the literal tap
also equals \(K m_r\) by (1).
True \(D_1\) gives
\(b_s A_{s,r}=b_r(y-A_{rr})-b_j A_{j,r}\),
which simplifies to the third formula.
The next true scalar defect at \(r\) is
\(b_r(y^3 A_{rr}+u^2T-y^4/4)\),
giving the stated \(D_4\) formula.
No inferred whole-bank quartic exactness is used.

## Replay

```sh
bash replay.sh
lean -j1 M5HighHeadLiteralSuffix.lean
sha256sum -c SHA256SUMS
```

RK_M5_INPUT_ROOTS resolves split input packets and
RK_M5_REPO resolves the pinned existing unrestricted floor.
The Fraction replay verifies the literal two-row algebra
at exact data and both example local chronological
signatures with zero off-target weights. These are
not tableaux of order 14. The stock Lean module
checks the cleared two-row and terminal equations,
the signed cancellation, and the finite final-index
dispatch. The real profile and true chronology
are the proofs above.
