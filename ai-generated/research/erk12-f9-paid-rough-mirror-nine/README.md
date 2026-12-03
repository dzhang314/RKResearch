# An exact 19-stage order-nine method with a paid rough old mirror

This is a strict **19-stage real method of exactly order nine** in a
new layout. It has an individually weighted noncontact old stage,
with an equal-clock last raw stage of opposite output weight.
They agree on every original rooted profile through size six and
first differ at size seven. The mirror is therefore not a literal
fold. The construction does not improve an ERK11 or ERK12 bound.

## 1. Physical allocation and exact output reduction

Take the nine old rows \(A_F\), their exact dense-five decoder \(D_9\),
and literal contacts \(0,1,\sigma\) from the
[pinned F9 head](../erk12-f9-three-contact-rank-one-means), via the
[centered-fifth control](../erk12-f9-centered-fifth-retained-endpoint-eight).
The present construction does not use that control's \(q\) or radius.
Append nine clean raw rows with clocks
\[
                 \tfrac1{12},\tfrac16,\tfrac14,\tfrac13,
                 \tfrac5{12},\tfrac12,\tfrac23,\tfrac56,\tfrac{11}{12}.
\]
Their strict block is \(B\), with old attachment \((I_X-BE)D_9\).
As before \(E\) evaluates at their nine raw clocks and
\(I_X=EJ\) uses actual integration from zero.

Let \(r\) be the clock of the third original old row
(\(r\approx 0.4294048250\)); it is not an old contact and is not a
new clean clock. Give that row weight \(+1\), and append one final
row at \(r\) of weight \(-1\). With a row of nine raw taps
\(R\), its literal old attachment is the original incoming row
\((A_F)_r-R E D_9\). Write \(\nu=-R\).
The remaining scalar masses, at the three contacts and nine
clean raw clocks, are the actual cardinal weights through degree
eleven. They are all nonzero. The two opposite weights add to
zero in scalar quadrature, but neither physical row has been
removed: there are \(9+9+1=19\) original stages.

For any tree \(u\), write \(g_u\) for its nominal derivative,
\(h_u=g_u-D_9\Phi_{u,F}\), and \(e_u\) for its clean raw error.
Put \(z_u=Eh_u+e_u\). The difference between the mirror and the
old row's incoming values on \(u\) is exactly \(Rz_u\), since
the mirror uses the actual old incoming row plus its raw
correction. For every \(|u|\le5\), \(z_u=0\); hence the two
physical derivative profiles agree through size six. For any
tree through size twelve there is at most one child of size at
least six. The difference of the two products therefore has
exactly one affected factor \(Rz_u\), multiplied by the other
children's **actual original old primitives at \(r\)**.
For order nine the other children have total size at most two.
Those old primitives are their nominal values at \(r\)
(the old row is truthful through size three), so their product
is the same nominal scalar multiple of \(r^j\) for a mark of
degree \(j\). This statement is not assumed for larger marks.

Let \(C=\operatorname{diag}(X)\) on the nine clean rows and
\(\lambda\) be their weights. The original outer words are
\[
                 V_j=\lambda^{\mathsf T}C^jB+r^j\nu.
\]
At the output root the continuous target is
\(\int_0^1 X^j J h_u\): the raw and old contact parts of
the \(-X^jJ h_u\) primitive error combine by exact pooled
scalar quadrature. On the unique large-child path down the
clean rows, the original recursion for \(z_u\) has an old
bracket of degree at most \(|u|-1\) and vanishing at all
three contacts, followed by the continuing clean \(B\) term.
In the continuous version, replacing \(B\) by \(J\) and
\(C\) by multiplication by \(X\) makes this recurrence
telescope to \(h_u\). Thus the sufficient true tests are:
- \(V_0\) on \(K_3\mathcal P_4\);
- \(V_1,V_0 B\) on \(K_3\mathcal P_3\);
- \(V_2,V_1B,V_0CB,V_0B^2\) on the two actual size-six
  directions \(H_6\).

Here \(K_3=X(X-1)(X-\sigma)\) and there are \(5+8+8=21\)
exact word equations. There is no quadratic correction on
two large children in this range.

## 2. Two small exact linear solves and causal completion

Set the first five clean rows of \(B\) to zero and let \(S\)
be its \(4\times4\) strict block on the four later clean
receivers. Put \(w_0=(1,2,3,4)\) on these receivers. Once
\(S\) is chosen, prescribe the physical suffix
\(\nu_{\mathrm{tail}}=w_0-\lambda_{\mathrm{tail}}^{\mathsf T}S\)
so \(V_0\) has exactly this tail.

For each of the two literal \(H_6\) directions, the five
unknowns are the full four receiver actions of \(B\) on that
input and the action of \(\nu\). The first three rows of the
\(5\times5\) solve are the true \(V_0,V_1,V_2\) direct
payments. The last two are the genuine \(V_0B,V_0CB\) with
coefficients \(w_0,w_0C\) on the four receiver actions.
This solve is independent of \(S\). The remaining two
payments per direction use the true suffix rows
\[
              V_1|_{\mathrm{tail}}
                 =r w_0+\lambda_{\mathrm{tail}}^{\mathsf T}(C-r)S,
              \qquad (V_0 B)|_{\mathrm{tail}}=w_0 S .
\]
Once the four receiver actions are known these are four
linear equations in the six strict entries of \(S\).
The replay checks their live four-column minor and all
original rows.

Complete the two \(H_6\) inputs to a basis of \(K_3\mathcal P_3\)
and then of \(K_3\mathcal P_4\). For the other types only
the lower-depth requirements apply, and the same independent
receiver coefficient rows solve those. On the first five
actual chronological raw donors, evaluation of the resulting
\(K_3\mathcal P_4\) basis is invertible. Subtract the known
suffix contributions of \(S,\nu_{\mathrm{tail}}\), then
solve the five early entries of each receiver and of \(\nu\).
This makes every tap strictly causal and verifies the 21
original tests in the exact head field. In particular some
\(\nu E h\ne0\) for \(h\in H_6\), giving an actual grade-seven
difference between the two equal-clock rows.

## 3. Independent literal verification

The two separate original recursions, root multiset and
normalized leaf graft, each evaluate all **486** rooted
conditions through size nine as exact equalities in the
sextic field. They also check equality of the actual old
and mirror vectors through size six and a nonzero difference
at size seven. The tree with three leaf children and one
size-six bush has size ten; its ordinary elementary-weight
defect is positive and lies in
\((1.70947764,1.70947766)\cdot10^{-6}\).
Thus the method has exactly order nine. The rough
same-degree multipliers beginning at three are genuine
later gates, not paid by the single marked-leaf tests here.

With Python 3 and python-flint, run:

    sha256sum -c MANIFEST.sha256
    python3 -B construct.py | cmp - construct.log
    python3 -B trees.py | cmp - trees.log

Use RK_RESEARCH_DIR for the canonical research directory if
needed. The real interpretation is the pinned larger head
branch. No Lean verification is claimed.
