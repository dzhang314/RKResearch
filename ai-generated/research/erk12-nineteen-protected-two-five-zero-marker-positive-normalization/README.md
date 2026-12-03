# Zero marker at two/five admits an exact positive Lobatto normalization

**Result.** Retain a real strict nineteen-stage ordinary rooted ERK12
tableau with actual protected aligned full-spread flags
\[
 bA=bY,\quad(bA)_{18}\ne0,\quad(f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad(\dim L_4,\dim L_5;r,q)=(4,5;2,5).
\]
Here \(c=A\mathbf1\), \(C=\operatorname{diag}(c)\), \(Y=I-C\),
\(B=\operatorname{diag}(b)\), and \(U,K\) are the invariant
parts of the genuine pure and adjoint rooms.
Suppose the true marker \(Q\) in
\(F(c)=e_{19}+U_0+wQ(c)\), \(F=XD_5\), is identically zero.
A simultaneous lower triangular same-clock row change
preserves all elementary weights through order twelve,
the physical abscissae and the stated flags.
It changes the ordinary weights to precisely the seven
positive fixed Lobatto masses, each at one actual row,
and the transformed \(B'F'_6\) is zero.
The result also states why a neutral two/five tableau
already has the positive Lobatto scores, even without
the premise \(Q=0\).
No deletion, shorter tableau, or width-nineteen
exclusion is claimed.

Use actual rooted grade equal to size minus one.
The
[terminal ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md)
and the
[exact Cauchy identities](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md#1-original-head-ranks-and-two-exact-rational-rows)
give the literal endpoint \(c_{19}=1,b_{19}=1/42\),
\(F_6=U+wP_1(C)\), and \(F_5=(F_5\cap U)+\mathbb Rw\)
with the genuine head \(w\) in grade five.
They also give \(BU\subset K=0\) and
\(\mathcal H=K^\perp=\mathbb R^{19}\), whose exact local
features are \(1,U,w\). In the nonneutral case with \(Q=0\)
the identities give fixed ordinary Lobatto pools and
zero \(b\)-pool of \(w\) at every actual clock,
as well as \(s\mathbf1^a=0\) for each clock \(a\).
No individual \(b\)-read is inferred from a zero pool.

## 1. The actual groups

In the nonneutral zero-marker case the constant is
independent of the localized pure features at precisely
the seven Lobatto clocks: the ordinary score annihilates
the local pure room and has positive pool at those
seven, whereas the marker supplies a pure constant at
every other clock. At the literal unit the terminal
read is the separate constant direction.
By summing dimensions of the actual local carrier,
the effective forward head count is \(19-5-7=7\).
Thus the [two-head lower-core theorem](../erk12-nineteen-full-spread-r2-lower-core/README.md)
gives five genuine disjoint indicator blocks for \(U\)
in either lower core, with its optional six-head
requirement satisfied.
Every row in those blocks has \(b=0\) since \(BU=0\).
Call the other rows clean. The marker \(Q=0\)
makes every clean nonterminal clock a root of \(F\),
since \(U_0\) is zero on the clean rows.
In particular there is no clean nonterminal unit.

At each nonterminal fixed clock the restriction of the
full local carrier to clean rows has the features \(1,w\)
only: it is onto there since \(\mathcal H=\mathbb R^{19}\).
So there are at most two actual clean rows of that clock,
and if two they have distinct \(w\)-amplitudes.
All their genuine grades through four coincide because
\(F_4\subset U\) and they have the same clock.
The actual ordinary score on each such group has the
fixed nonzero mass \(\omega\) and zero weighted \(w\) mean.
A singleton is already honest (\(w=0\)) and has
weight \(\omega\); a pair with only one nonzero
weight already has that weight \(\omega\) on
its honest member. Only pairs in which both actual
weights are nonzero need a change.

## 2. The simultaneous change and its full rooted refund

For each pair to be changed write \(i<j\) for its physical
rows and set \(\lambda_j=b_j/\omega\ne0\).
Use the matrix \(S\) which is identity except for
the mutually disjoint pair replacements
\[
               S_j=e_i^{\mathsf T}
                         +\lambda_j(e_j^{\mathsf T}-e_i^{\mathsf T}).
\]
It is lower triangular and invertible,
\(S\mathbf1=\mathbf1\), and \(SC=CS\), since
each pair has one clock. Thus \(A'=SAS^{-1}\)
is strict and \(A'\mathbf1=c\), and \(b'=bS^{-1}\).
The new pair weights are \(0,\omega\) at \(i,j\),
respectively. Moreover \((Sw)_j=0\) by the original
weighted pair mean. The literal last unit is
not changed, and original \(b_{18}\ne0,\ c_{18}\ne1\)
ensures it is a scored clean row. If in a changed pair,
physical 18 is the later member (physical 19 has another
clock), so its new score is still nonzero.
Alignment transports exactly since \(S\) commutes with \(Y\).

Here is the rooted grade check even for many pairs.
For any two vectors \(u,z\), coordinatewise multiplication
satisfies the exact pullback formula
\[
 S^{-1}\bigl((Su)\odot(Sz)\bigr)=u\odot z+
     \sum_{\text{changed }j}(\lambda_j-1)
                         (u_j-u_i)(z_j-z_i)e_j .
\]
It follows by the two-row computation at each changed
pair; previous rows and different pairs are not mixed.
In pulled-back coordinates unary extension is still
\(A\), and the leaf is still \(\mathbf1\).
Any tree through grade nine therefore has its original
pulled-back profile: in a root sum at least one factor
has grade at most four, and has equal reads at every
changed pair.

For grade ten, a nonzero product correction can only
occur for the split \(5+5\). At grade five the difference
on any changed pair is the global coefficient of
the genuine \(w\)-head times that pair's difference of
\(w\). Thus every grade-ten error is a scalar multiple of
\[
        D=\sum_{\text{changed }j}(\lambda_j-1)(w_j-w_i)^2 e_j .
\]
A unary extension with a grade-nine child causes no error.
At grade eleven a unary advance of a grade-ten error gives
a multiple of \(AD\). In a split \(1+10\), the factor
of grade one is the clock, with equal pair reads, so the
only additional error is a multiple of \(CD\).
For \(5+6\), the original grade-six difference on a clean
pair is an affine polynomial of its clock times its
difference of \(w\), by \(F_6=U+wP_1(C)\).
Such errors lie in \(\langle D,CD\rangle\).
Other nontrivial splits have a factor of grade at most
four and no higher input error. These cases cover every
rooted sum by a binary split of its nonempty branches;
the leaf is the multiplicative identity and need not
be split off.

The signed covariance identity on a changed pair is
\[
 \frac{b_i b_j}{\omega}(w_i-w_j)^2
     =b_iw_i^2+b_jw_j^2 ,
\]
because \(b_i+b_j=\omega\) and \(b_iw_i+b_jw_j=0\).
The scalar response of \(D\) on this pair is the negative
of that quantity, since \(b_j(\lambda_j-1)=-b_ib_j/\omega\).
The same holds with an extra clock factor.
Unchanged groups make zero contribution to the original
\(bw^2,bCw^2\), as every scored member there has \(w=0\).
All dirty blocks have individually zero ordinary weights.
Consequently \(bD=-bw^2=0\) and \(bCD=-bCw^2=0\)
by the original true grade-ten and grade-eleven products.
Also \(bAD=bYD=0\) by actual alignment.
Since \(b'S=b\), this proves all claimed elementary-weight
preservations through grade eleven, with no change to the
actual higher profiles asserted.

The actual pure spaces through grade six are their \(S\)-images,
since their numerical rooted profiles transport exactly through
grade nine, with the same scalar models. Thus full spread and
the invariant decomposition are preserved, as \(S\) commutes
with \(C\). The actual \(L_4,L_5\) rows transport by \(S^{-1}\)
from their formulas in \(b,A,Y\), keeping their ranks and \(K=0\).
Also \(U'=SU\) lies on the original zero-score dirty blocks
and the new \(w'=Sw\) vanishes at every new scored row.
Therefore \(B'F_6'=0\) exactly. The old zero marker is
unchanged: \(F(c)\) and \(e_{19}\) are fixed by \(S\), so
the normalized \(U'_0\) still satisfies the actual relation.

## 3. The comparison with genuine neutrality

If the original tableau already satisfies \(BF_6=0\),
the marker need not be zero. Nonetheless at any original
scored nonterminal row all pure features \(U,w\) are zero,
so the marker forces its clock to be a root of \(F\).
The ordinary scalar moments uniquely give the seven positive
Lobatto pools (including the literal terminal), since they
are supported only on those seven fixed labels.
At any nonterminal fixed label two scored rows would
have identical local features \(1,U,w\); full
\(\mathcal H=\mathbb R^{19}\) forbids this.
No scored nonterminal row at the unit can occur since the
marker there would force \(F(1)=0\).
Hence the positive seven-score conclusion already holds
in the neutral chart, whether or not \(Q=0\).
The normalization above reduces the nonneutral zero-marker
case to this genuine neutral positive-score problem.
It does not settle that problem.

This is a written order-preserving transformation,
not a finite computation or a native Lean theorem.
