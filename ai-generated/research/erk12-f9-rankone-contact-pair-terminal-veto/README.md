# The earliest/latest on-contact linked pair has no order-twelve completion

Use either exact sextic embedding of the
[rank-one primitive-mean F9 head](../erk12-f9-three-contact-rank-one-means),
with old contacts \(0,\sigma,1\) in those units and old output
weights supported there. Use ten new raw rows: the earliest
and latest have the same physical clock \(\sigma\), opposite
nonzero weights, and equal values of a column \(a\). Its other
eight entries are zero. The eight intervening actual rows
have distinct real off-contact clocks. No sign assumption
on their weights or interval restriction on those clocks is
used. The old covectors below are pinned by their original
rooted linear conditions. The strict scalar block \(B\)
is arbitrary and the linked incoming attachment is
\[
                     (I-BE)D+a\chi_f-(Ba)\chi_0 .         \tag{1}
\]
**This topology cannot satisfy order twelve.**
It does not exclude an additional effective repeat, another
retained contact, or an unrelated nineteen-stage method.

The exact upper-read motivation is valid, despite the lower
obstruction: for the genuine zero-mean \(h_0=(K^2)'\),
\(K=X(X-1)(X-\sigma)\), the true \(\ell_6(h_0)\ne0\)
on both sextic embeddings. An early contact copy with
live \(a\) can therefore act on \((E-a\ell_6)h_0\)
even before the first off-contact stage. The proof does
not claim that the high rank of an unshifted decoder
survives this change.

## 1. The original grade-seven isolate

Write \(h_u=g_u-D\Phi_{u,F}\) for the true old discrepancy,
and \(e_u\) for the scalar derivative error. The covector
\(\chi_0=e_9^{\mathsf T}-\operatorname{ev}_{\sigma}D_8\)
kills all old profiles through size five. The aligned
\(\chi_f\) kills all through-four profiles and reads
on true size-five profiles so that, for every size-six
root,
\[
  \chi_0(\Phi_{u,F})=\ell_6(h_u)+r_u,\quad
  r_u=\begin{cases}
      \chi_f(\Phi_{v,F}) & u=[v],\ |v|=5,\\
      0 &\text{otherwise}.
      \end{cases}
\]
The actual \(\ell_6\) is uniquely determined on \(H_6\)
by the safe roots (children of size at most four).
The verifier reconstructs all these original equalities
from the literal head, not a nominal decoder span.

At size seven for eligible roots (children of size at
most five), let \(r_u\) be the fifth-child \(\chi_f\)
value if present, and zero otherwise. Exactly
\[
       \chi_0(\Phi_{u,F})=\ell_7(h_u)+r_* r_u .
\]
The eligible size-seven \((h_u,r_u)\) span has rank
four and its \(h\) projection has rank three. Thus
there is a true combination with \(h=0,r=1\).
The actual \(r_*\ne\sigma\) on both branches, checked
in the exact sextic field; this is not the tied-clock
resonance of the rational two-mean head. In the
shifted state
\[
                 z_u=E h_u+e_u-a\chi_0(\Phi_{u,F})
\]
the eligible size-seven combination has literal value
\((\sigma-r_*)a\): the root's actual fifth primitive
is marked once by the physical diagonal. This supplies
a pure \(a\) at size seven.

For an actual unary parent or a leaf attachment, this
shifted state propagates by \(B\) or the clock diagonal,
with a contact-zero \(E k\) bracket of degree at most five
and extra terms on the \(a\) line. This follows directly
from (1) and from the same clock on the support of \(a\).
The continuous recurrence for \(h\) uses \(J,X\),
with the same bracket. At the ordinary read \(\lambda a=0\),
so the error is \(\lambda z_u-\int h_u\) by the true
degree-eleven scalar rule from the bushes.

Under order twelve, the size-seven isolate and the genuine
safe sources together give \(\lambda W a=0\) through
length five, and the canonical safe \(h\) payments through
those lengths. Induct on word length: at length zero the
scalar moments and signed pair suffice; at the next length,
the pure isolate kills the word on \(a\), since every
additional insertion has fewer remaining operations.
The shorter bracket reads are paid because their actual
safe \(h\) span contains \(K P_2\). Use the same word on
actual safe roots to obtain the corresponding canonical
\(h\) payments. At size six the safe rank is two, and
through sizes \(7,\ldots,11\) the cumulative ranks are
\(4,5,6,7,8\), respectively. These are all checked in
both original rooted recursions. Replacing the primal
clock by \(T=1-X\) gives the same weighted identities.

## 2. The genuine hidden anti-pair

Now reverse the physical scalar ordering and let \(M\)
be the transpose of \(B\) in that order. It is strict.
Write \(\lambda\) as a column in these coordinates.
The first and last actual rows are the two contact
copies, both at reflected clock \(t_0=1-\sigma\ne0\).
Pool on the eight distinct noncontact groups.
The true word deviations through length five have pooled
cofactor degree at most \(|w|-2\) on those eight
groups, by leading interpolation from the safe
\(K P_{8-|w|}\) reads. Every actual deviation has sum
zero on the two contact coordinates by the \(a\)-word
identities when the mode is nonzero. If \(a=0\), the
first primal copy is literally the old contact row
and can already be removed by an exact fold, giving
18 stages.

In particular \(D_1=M\lambda-T\lambda\) has zero pool
and hence lies on the actual contact anti-pair. Its
first reverse entry is \(-t_0\lambda_{\mathrm{first}}\ne0\).
Put \(H=M D_1\), itself a degree-two deviation:
the continuous terms of \(M^2\lambda-MT\lambda\)
are the same. Its first contact entry is zero by
strictness, so the last entry is zero too by the
anti-pair rule. If it has zero pool it vanishes
identically. The last reverse column of \(M\) is
zero, so \(M D_1=0\) would give zero first reverse
column, meaning the last primal row has \(B\)-row
zero. Then both contact rows have the very same
original incoming row \(I_\sigma D+a_i\chi_f\) and
literally merge. Redirecting their columns and
adding their weights preserves the rooted recursion;
it gives an 18-stage tableau, contrary to the
[established real lower bound](../erk12-eighteen-real-coverage-join/PROOF.md).

Thus \(H\) has a nonzero constant pooled degree-two
cofactor. It is live at **every** noncontact scalar
row. The degree-two deviation \(\Delta=MT\lambda
-T^2\lambda/2\) has pool proportional to \(H\):
both actual cofactors are constants. Its contact
component may be nonzero but is irrelevant to
the following pooled receiving equations.
Similarly \(MT^2\lambda-T^3\lambda/3\) and \(M H\)
have degree-three pooled cofactors. Dividing by the
nonzero \(H\), their noncontact ratios are affine
functions of the actual reflected clock.

## 3. Independent original third receiver determinant

Let \(L\) be the restriction of \(M\) to the eight
noncontact rows and columns, in actual reverse
ordering. In every such row, the only earlier
contact is the first reverse one. Its actual tap
is \(H_i/D_{1,\mathrm{first}}\) by \(H=M D_1\).
Consequently the first three ordinary marked pure
rows of \(L\) are their nominal values plus
\(H\) times constants or an affine polynomial.
Explicitly the first two are
\[
  L\lambda_{\rm off}=T\lambda_{\rm off}+H/t_0,\qquad
  LT\lambda_{\rm off}=T^2\lambda_{\rm off}/2+cH .
\]
The third is \(LT^2\lambda_{\rm off}=T^3\lambda_{\rm
off}/3+H F_0(T)\) with affine \(F_0\).
The actual \(LH/H\) is affine as well because
\(H\) has zero contact coordinates.

Normalize by the first off-contact reflected clock
\(y\ne0\), set \(Y=T/y\), \(r_i=t_0 y\lambda_i/H_i\)
and \(\mathcal L_{ij}=L_{ij}H_j/(yH_i)\).
The first actual noncontact row is strict with no
earlier noncontacts. It gives \(r_1=-1\),
fixes the second constant at \(1/2\), and makes
the affine primary vanish there. Thus the actual
equations are
\[
 \begin{split}
 \mathcal L r&=Y r+1,\qquad
 \mathcal L(Yr)=Y^2r/2+1/2,\\
 \mathcal L1&=k(Y-1),\qquad
 \mathcal L(Y^2r)=Y^3r/3+F(Y).
 \end{split}
\]
All these are actual chronological word reads with
at most the stated polynomial degrees.

At the second noncontact clock \(s\), the true one
tap gives \(k(2-s)=1\) and \(r_s=-1/[s(2-s)]\).
So the divisions at \(s=0,1,2\) are guarded: zero
and one are excluded by the original distinct
off-contact clocks, and \(s=2\) contradicts the
undivided equation. The true second \(Y^2r\) read
and the first determine the affine \(F\).
At the third noncontact clock \(t\), solve the
actual \(1,r\) reads on the two earlier donors.
Their determinant is nonzero since
\(r_s+1=-(s-1)^2/[s(2-s)]\ne0\).
The two remaining original equations in the unknown
\(r_t\) have homogeneous determinant
\[
                    -\frac{t(s-t)^2(t-1)}{3(s-2)(s-1)}.
\]
The replay derives it from the original equations
without dividing by either remaining coefficient.
It is nonzero since the third clock is nonzero and
distinct from the preceding two. This is the
contradiction, with all signed and exterior cases
in the stated topology retained.

Run with Python 3, SymPy and python-flint, setting
RK_RESEARCH_DIR for an out-of-tree replay:

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

This is a written proof with exact rooted and symbolic
checks, not a Lean statement or an unrestricted bound.
