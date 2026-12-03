# A nonpure earlier failure can be replaced by a pure failure at the same stage

**Result.** Retain protected real strict width-nineteen ordinary
ERK12 nonneutral escaping \((r,q)=(4,3)\), with nonbinary later
\(a\) and \(c_4=c_5=a\). Any tableau with a nonpure earlier \(e\)
failure can be changed to another strict real width-nineteen
order-twelve tableau with the same clocks, the same protected
flags, and the same physical indices \(i_e,i_a\), but with
physical \(i_e\) genuinely pure-six zero. The two earlier
zero-\(w\) peers in its exceptional \(e\)-fibre have zero **actual**
output weights, and the protected physical 18 carries their
entire original zero-cohort mass. The new \(h\) is a literal
difference of the pure failure and physical 18, with equality
of their actual Butcher weight vectors through grade nine and
\(A_{18,i_e}=0\). No stage deletion or unrestricted lower bound
is claimed.

## 1. Exact hypotheses on the original three peers

The [nonpure earlier support theorem](../erk12-nineteen-nonneutral-four-three-nonbinary-pa-nonpure-e-support/README.md)
forces \(\kappa=e\), with exactly three nondirty zero-amplitude
peers \(i<j<18\), the second \(j=i_e\).
Their genuine grade-five \(W\)-values \(W_i,W_j,W_{18}\) are
distinct, and \(W_i,W_j\ne0\).
Here \(W=A_0((x-1)V)\) with \(t=c_3,\ x=c/t,\ V=w/w_3,\ A_0=A/t\).
On this cohort, \(d=w=0\) and the separated \(U_e\)-line is
measured by \(W\), because the true \(W-VL(x)\in F_5\cap U\)
has nonzero \(u_*\)-coefficient from the actual early 4/5 fit.
If the optional model \(w=P_{\rm act}(e)\ne0\) peer is present,
it is not one of the three rows being changed.

All genuine rooted numerical profiles of grade at most four
have identical reads on the triple: their scalar evaluations
are at the one clock \(e\), while their pure differences are in
\(F_4=\langle d,w,Cw\rangle\), which vanishes there.
All profiles of grade at most six are **affine in \(W\)** on
the triple: \(F_6=U+wP_3(C)\) and the only remaining pure
line is the nondirty \(U_e\)-line. This concerns true Butcher
weight vectors at their genuine grades, not an invented high
grade extension of a local model.

Let \(\mathcal B=\{i,j,18\}\). Its total ordinary weight is
the positive fixed Lobatto residue \(\omega_e\).
The genuine \(BU\subset K\) and the support of \(h\) give
\[
                \sum_{r\in\mathcal B}b_r W_r=0,\qquad
                \sum_{r\in\mathcal B}b_r W_r^2=0.
\]
Indeed \(W\) restricted to this zero cohort is a multiple of
the restriction of the \(U_e\)-line. Its pointwise product
with \(b\) there is the same scalar multiple of the \(h\)-part
of \(BU_e\), so both identities follow from \(h1=hW=0\).
They hold when \(BU_e=0\), with no positive individual
coefficient assumption.

## 2. Quadratic re-anchor of the last peer

Change just physical row 18 of the identity matrix \(S_1\) to
the three ordinary quadratic Lagrange cardinal coefficients at
target \(W=0\) for \(W_i,W_j,W_{18}\).
This lower triangular \(S_1\) fixes \(1\) and commutes with the
actual \(C\), because all three selected clocks are \(e\).
Its diagonal at 18 is
\(W_i W_j/((W_{18}-W_i)(W_{18}-W_j))\ne0\), so it is invertible.
Set \(A_1=S_1 A S_1^{-1},\ b_1=bS_1^{-1}\).
The new \(A_1\) is strictly lower triangular and \(A_1 1=c\).

Every Butcher weight vector through grade eleven is exactly
transported by \(S_1\). For the proof, advance each genuine
child profile by the conjugacy and induct on the root products.
If at most one factor varies over the triple, the other
factors are scalar constants there and the row operation
commutes with the product. If two vary, each has actual
grade at least five, so (through eleven) the two varying
grades are \(5+5\), \(5+6\), or \(6+5\).
Their true profiles on the triple are affine in \(W\), and
quadratic Lagrange evaluation reproduces their product.
Three varying factors cannot occur in this grade budget.
This accounts also for a grade-ten factor against grade one:
the latter is constant on the triple. Thus all elementary
weights through grade eleven are unchanged under \(b_1\).

On the new triple the \(W\)-read is \(W_i,W_j,0\).
Weights outside it are unchanged. Since \(S_1\) reproduces
\(1,W,W^2\) there, the three weighted local equations in §1
hold with these new values. The determinant
\(W_i W_j(W_j-W_i)\ne0\) forces \((b_1)_i=(b_1)_j=0\),
and \((b_1)_{18}=\omega_e\). This operation by itself has not
changed the earlier first failure at \(j\).

## 3. Refund the re-anchor of the now-raw middle peer

In the new tableau change only physical row \(j\) of the
identity \(S_2\) to the affine combination of literal rows
\(i,j\) whose \(W\)-value is zero. Its diagonal at \(j\) is
\(W_i/(W_i-W_j)\ne0\). It is invertible lower triangular,
fixes \(1\), and commutes with \(C\). Conjugate
\(A_2=S_2 A_1 S_2^{-1}\), \(b_2=b_1 S_2^{-1}\).
In fact \(b_2=b_1\), because \((b_1)_j=0\).
Both changes preserve alignment \(b_s A_s=b_s(I-C)\).
Hence before this second change the two exact refunds
\(b_1 e_j=b_1 A_1 e_j=0\) are paid.

For clarity, the standard signed-axis refund can be seen
directly at this grade. In the coordinates before \(S_2\)
the transported pointwise product differs from the original
one only by a multiple of \(e_j\) proportional to
\((v_i-v_j)(z_i-z_j)\) for the two input profiles \(v,z\).
The first possible root product discrepancy is grade ten,
because \(i,j\) agree through grade four. All profiles through
grade nine are exactly transported. In grades ten/eleven,
an outer product correction stays in the \(e_j\)-line;
a grade-ten correction already in a child can propagate at
most one extension or one additional grade-one factor.
These give terms in \(\langle e_j,A_1e_j\rangle\), since
pointwise multiplication of \(e_j\) does not change its
support. There cannot be two inner corrections within this
grade budget. An induction on the genuine root recursion,
with this case split for each product, proves the full
difference assertion in grades through eleven. The exact two
refunds therefore preserve elementary weights through grade
eleven, i.e. ordinary order twelve.

## 4. Original flags and physical chronology after both changes

The actual flags \(E_g,F_g\) through grade nine are
transported by the combined \(S=S_2S_1\): the formal scalar
models are unchanged and exact numerical transports through
that grade were proved above. The pure ranks, full sixth
spread, and invariant \(U\) transport since \(SC=CS\).
The actual backward flags also transport. In the
[genuine backward recurrence](../erk12-nineteen-minimal-sixth-backward-dispatch/README.md),
each seed \(bY^{m-1}A-bY^m/m\) is carried by right multiplication
by \(S^{-1}\), as are its right \(A,Y\) advances.
This proves the exact \(L_4,L_5\) ranks and \(K\) transport,
not just an upper bound from the new annihilator.
The new protection at physical 18 is
\((b_2 A_2)_{18}=\omega_e(1-e)\ne0\); literal 19 is unchanged.
The \(w\)-column is zero over the whole modified triple and
is unchanged everywhere, so \(B_2w=(Bw)S^{-1}\).
It remains outside the transported \(K\), preserving
nonneutrality. The actual new \(Ad=w\) is outside the
transported \(U\) since \(d,w\) are low-grade transported
vectors. The complementary marker, square and covariance
therefore retain their original chart. Specifically the
square and marker themselves transport or vanish as before:
the change commutes with \(C\), and \(w\) is unchanged zero
on the modified block.

Throughout the chronology outside the numerical \(e\)-fibre
the original local pure and scalar reads are unchanged.
Within it, every row before \(j\) is unchanged, and literal
\(j\) is now a true pure-six zero: \(d,w,W=0\) there and
the genuine local \(U_e\)-line is measured by \(W\).
Thus \(j\) is still the first \(e\)-failure, now pure.
The later \(a\)-failure and its nonbinary reads are unchanged;
so are all clocks and the first-five \(p=a\) condition.

Finally the true \(h_2=2b_2 Y A_2-b_2Y^2=h S^{-1}\) is still
supported on the triple, and kills the true \(1,W\) there.
The \(W\)-values \(W_i,0,0\) imply its \(i\)-entry is zero;
the protected 18-entry is nonzero. It is thus a nonzero
multiple of the difference of the two physical coordinate
reads \(j,18\), which agree on true \(E_9\).
The transported \(h_2 A_2=\lambda B_2w\), from the
[general reverse ledger](../erk12-nineteen-nonneutral-four-three-general-reverse/README.md),
then gives \( (A_2)_{18,j}=0\) by strictness in column \(j\)
and \(w_j=0\).
No equality at grade ten is asserted.

This is an existence-preserving normalization to the real
pure-earlier subclass, not a classification of the unchanged
original tableau and not a removal of a physical stage.
No compiler or new scalar replay was used.
