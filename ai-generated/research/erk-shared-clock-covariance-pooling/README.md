# Shared-clock covariance pooling with one original weighted refund

**Result.** Let a strict explicit RK tableau over a
field have \(bA=b(I-C)\), where \(C=\operatorname{diag}(A\mathbf1)\).
Fix \(k\ge1\). On disjoint groups of stages at the
**same numerical clock**, suppose every true rooted
profile through grade \(k\) is constant within each
group, and each profile through grade \(k+2\) is
affine in one actual local variable \(u\), with a
linear coefficient shared by all these groups
(the intercept may differ by group).
Suppose each group's ordinary mass and its latest
stage's old weight are nonzero, every group's
weighted \(u\)-mean is zero, and the sum of their
weighted \(u^2\)-moments is zero.
Pool the ordinary weight of every group onto its
own latest stage, using its own actual weighted
mean of the numerical rows. The resulting strict
conjugate transports all genuine rooted profiles
exactly through grade \(2k+1\) and preserves every
elementary weight through order \(2k+4\).
Neither individual covariance nor individual
ordinary weight signs need vanish.

In particular for the
[escaping four-peer ERK12 map](../erk12-nineteen-nonneutral-four-three-four-peer-escape/README.md#2-exact-four-peer-patterns),
the all-scored binary case at the later fixed
failure transfers to its two-raw binary case,
preserving the original flags and the firstness
of this failure. This is a normalization, not
an exclusion of the remaining binary case.

## 1. A lower conjugation and a shared fresh product error

Use true grade (rooted size minus one).
Let the groups be \(G\) and let \(j_G=\max G\)
in actual physical order. Write
\[
        m_G=\sum_{i\in G}b_i\ne0,\qquad
        v_G=\sum_{i\in G}b_i u_i^2,\qquad
        \sum_{i\in G}b_i u_i=0,\qquad \sum_G v_G=0.
\]
Let \(S\) equal the identity except that its
actual \(j_G\)-row is the row functional
\((b_i/m_G)_{i\in G}\) on that group.
The diagonal entry \(b_{j_G}/m_G\)
is nonzero, so \(S\) is invertible and
lower triangular. It fixes the constant
and commutes with \(C\) since each
group consists of equal physical clocks.
Set \(A'=SAS^{-1},\ b'=bS^{-1}\).
Strict lower triangularity follows
from the lower conjugation, the new
clock vector is the original one, and
\(b'A'=b'(I-C)\).
In fact \(b'\) has mass \(m_G\) at
\(j_G\) and zero at the other group
members: multiplying that row by
\(S\) gives exactly the original \(b\).

Apply the [stage covariance band](../rk-divided-power-defect-algebra/STAGE-COVARIANCE.md#claim)
with \(d=k+1\) and \(B=A'\). The old profiles are constant on each
row support below grade \(d\), and \(A'S=SA\). Thus all profiles
transport exactly through grade \(2d-1=2k+1\).

For the first two possible error grades, take old factors
\(\mathbf x,\mathbf y\) of grades at least \(d\) whose grades sum
to \(2d\) or \(2d+1\).
Their slopes \(\lambda,\mu\) in \(u\) are shared across the groups.
In row \(j_G\) the product of the means minus the mean of the product
equals \(-\lambda\mu v_G/m_G\), since the weighted mean of \(u\)
vanishes. All unchanged rows have zero covariance. Hence
\begin{equation}
 \Gamma(\mathbf x,\mathbf y)=-\lambda\mu\mathbf V,\qquad
 \mathbf V\coloneqq\sum_G (v_G/m_G)\mathbf e_{j_G}.
 \tag{1}
\end{equation}

## 2. All high product and unary cases are paid

Since \(d\ge2\), the first two error spaces from the shared lemma satisfy
\(D_{2d}\subseteq\mathbb F\mathbf V\) and
\(D_{2d+1}\subseteq\operatorname{span}_{\mathbb F}
 \{\mathbf V,A'\mathbf V,C\mathbf V\}\).
Now \(b'\mathbf V=\sum_G v_G=0\). All changed rows share clock \(a\),
so \(C\mathbf V=a\mathbf V\) and \(b'A'\mathbf V=b'(I-C)\mathbf V=0\).
Thus \(b'\) annihilates both error spaces. Since \(b'S=b\), all elementary
weights through order \(2d+2=2k+4\) agree, even though exact stage
transport at the last two grades is not required.

The [original self-contained proof](https://github.com/dzhang314/RKResearch/blob/caf4b500d7d6576d5abcb01bf1447893f4632644/ai-generated/research/erk-shared-clock-covariance-pooling/README.md#L35-L133)
remains available at its original revision.

## 3. The actual binary four-peer application

In the four-peer chart let \(p=P(a)\ne0\)
denote the local polynomial value, and
\(u\) the actual grade-five accessory's
restriction to the nondirty \(a\)-block.
The two groups use the literal amplitudes
\(w=0,p\), both at original clock \(a\).
Assume both members of each group are
individually scored, as in the third
line of the four-peer table:
each group has nonzero ordinary mass,
and all four \(u\)-values within their
respective groups participate in the
original zero-mean conditions.
Each group has varying \(u\).
Because its two ordinary weights
are nonzero, neither member's \(u\)
can be zero: the group mean would
then force the other zero.
Strict firstness puts one member of
each group before the other two.

The actual
\(F_4=\mathbb R d+wP_1(C)\) gives
common true through-four profiles
within each equal-\(w\) group,
since this block is nondirty.
Every true through-six local trace
has one shared coefficient of \(u\):
there is only one actual accessory
on the nondirty fibre, with \(d=0\)
and all other pure features constant
within each \(w\)-group.
Thus the affine hypothesis holds
with \(k=4\), without treating a
localized copy as a lower grade
elsewhere. The genuine \(BU\subset K\)
and the local tests \(1,w\) give
the zero \(u\)-mean separately in
each group. The same identity tested
against the local \(u\)-feature
gives the **joint** second moment
\(\sum_{c_i=a,\ i\ \mathrm{nondirty}} b_i u_i^2=0\).
This can use the firstness theorem's
split away from a co-clock dirty
block. No separate within-group
second moment is presumed.

Apply the construction above.
In each group the original first
member is now raw with its unchanged
nonzero \(u\); the latest member
has its group's ordinary mass and
a zero actual \(u\)-read.
Every profile through grade nine
and hence the actual pure flags
through grade six is transported.
In particular \(d,w=Ad\) are
transported, and \(w\)'s numerical
values are unchanged because it
was constant within each group.
Thus \(S\) commutes with its diagonal
as well as with \(C\); the actual
nonneutral \(Bw\bmod K\) remains
nonzero. The true adjoint seeds
\(\ell_j=bY^{j-1}A-bY^j/j\)
and each of their actual right
\(A,Y\) marks transport by
\(S^{-1}\) since \(S\) commutes
with the clock. Thus the original
adjoint ranks and invariant quotient
length are unchanged. The lemma
preserves alignment and all rooted
order conditions through twelve.

The protected row18 is untouched:
if its clock differs from \(a\) it
is outside the two groups, and if
its clock equals \(a\) in this
four-peer chart, its actual nonzero
\(h\)-read is on the separate
dirty block, not the nondirty group.
The terminal and its axis are also
untouched, since \(a\) is a strict
interior clock. All clock prefix
feature restrictions are multiplied
by invertible lower blocks which
fix their constant, so original
clock-reveal firstness is preserved.
The mismatch of \(P(c)-w\) against
the actual local core is also
preserved because \(S\) fixes this
vector and transports the core.
Thus this is precisely the already
listed two-raw binary case, not
a shortened tableau or a claim
of extra global numerical order.

The proof is written over fields
where the stated masses and diagonal
entries are invertible. It requires
no positivity beyond the
real-chart hypotheses used to
produce its actual premises.

## Native pooling readout

The [Lean pooling theorem](../../lean/RKCert/ReviewedNative/StageCovariancePooling.lean)
derives the three weighted covariance observations from the rowwise zero
means, one original global second moment, and the common recipient clock.
It derives the pooled adjoint equation from the original adjoint and the
numerical intertwining and clock conditions, then calls the shared
two-grade readout. The [nineteen-stage audit](../../lean/AuditStageCovariancePooling.lean)
checks the order-twelve specialization of these hypotheses without asserting
the passage from the physical four-peer case to those hypotheses.
Both modules passed strict compilation and independent kernel replay on
Lean 4.34.1 and 4.36.0.
