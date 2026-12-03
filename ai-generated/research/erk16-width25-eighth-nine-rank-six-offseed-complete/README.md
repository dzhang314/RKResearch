# The rank-six eighth-nine branch forces a seed-only annihilator

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen in characteristic zero or
characteristic \(103\). Use pure and full spaces \(F_j,E_j\)
in rooted grade \(j\) (size minus one) and the original
monomial reflected flags \(L_j\). Put
\[
        c=A\mathbf1,\quad y=1-c,\quad N=A^{\mathsf T},\quad
                          s=Nb-yb,\qquad d=2N(yb)-y^2b .
\]
If
\[
                      f_8=9,\qquad s=0,\qquad \dim L_6=6,
\]
then **every** row of \(E_8^\perp\) must be supported
on the original physical nonzero-\(d\) sites. Equivalently
this excludes all offseed extra directions in the
rank-six branch. It does not exclude a seed-only extra
row at fifteen or more numerical seed labels, rank
seven, or the unrestricted width-25 case.

## 1. Exact support dispatch on the original tableau

The [backward census](../erk16-width25-eighth-nine-backward-census/README.md)
gives at least seven distinct seed labels and
\[
            L_6=D_6=dK[Y]_{\le5}(y),\qquad E_8^\perp=D_6+K\ell.
\]
The [nonliteral terminal exclusion](../erk16-width25-eighth-nine-nonliteral-terminal-complete/README.md)
gives \(e_t\in E_8\) in both domains. Assume toward
contradiction that the extra restriction to
\(S_0=\{i:d_i=0\}\) is nonzero. This restriction is
well-defined modulo the seed-supported \(D_6\).
Let \(J=\{i\in S_0:y_i b_i\ne0\}\).

The [exact-seven rank-six dispatcher](../erk16-width25-eighth-nine-seven-seeds-rank-six-complete/README.md)
has already excluded exactly seven numerical seed
labels. Thus assume \(n\ge8\). In particular the
[offseed fibre debit](../erk16-width25-eighth-nine-offseed-fibre-debit/README.md)
would force at least fifteen distinct nonzero signed
\(d\)-pools. None of the following graph exits
uses zero signed pools in this range.

If the support of \(\ell|_{S_0}\) is not wholly in
\(J\) on one numerical clock, the
[ordinary literal offseed endpoint](../erk16-width25-eighth-nine-literal-offseed-exit/README.md)
applies because the original rank-six ports give
\(L_6=D_6\). This includes an extra read outside
\(J\) sharing some other label. The only remaining
case is a nonempty support contained in \(J\)
at one numerical clock \(\xi\).

## 2. Earn the active graph before using its rank-specific exits

On the original \(F_5\), let \(dw=dQ_w(y)\) be its
degree-five fit, and let \(\lambda(w)\) be defined
by \((bw)|_{S_0}=\lambda(w)\ell|_{S_0}\).
By the [all-label zero-fit exclusion](../erk16-width25-eighth-nine-literal-single-clock-zero-fit-all-labels/README.md)
the first-fit space is positive. The
[inactive case](../erk16-width25-eighth-nine-literal-single-clock-inactive/README.md)
excludes zero \(\lambda\) on \(F_5\). The
[vertical case](../erk16-width25-eighth-nine-literal-single-clock-vertical/README.md)
with the established positive fit excludes a
nonzero \(\lambda\) on its seed kernel. These
are actual original reads, so \(\lambda\) is
now an active graph over the first-fit space.

The rank argument in Section 2 of the exact-seven
dispatcher applies using only at least seven
separate labels, not its later seven-fibre census.
Specifically \(f_5,f_6,f_7=5,6,7\) and the first two
steps are actual \(Y\)-spans by the paid literal
jump. The top polynomial mark gains one independent
direction through degree six. Consequently the
common seed kernel at \(F_5,F_6\) of rank \(5-r\)
is invariant, where \(r\) is the first-fit rank.
Its outgoing gain gives \(5-r+3\le6\), so \(r\ge2\).

The consecutive basis is \(Q_0K[Y]_{\le r-1}\),
\(\deg Q_0\le6-r\), and the graph remains a graph
on \(F_6\) because only its seed trace already
gains the one new direction. Thus its \(\lambda\)
on this basis is a nonzero multiple of evaluation
of the multiplier at \(\xi\). If \(r\ge4\), the
three actual zero-extra-read fifth lifts of
\[
                   Q=(Y-\xi)Q_0,\quad YQ,\quad Y^2Q
\]
yield ordinary partners \(P,YP,Y^2P\), since their
\(yb\) and \(y^2b\) products lie in the actual
seed-only \(D_6\) and can be compared through
degree six. Hence \(\deg Q\le3,\ \deg P\le2\).
The original \(L_6=D_6\) pays every cubic reverse
test through multiplier degree two at the true
zero-seed contrast, with the usual separate signed
scalar moments. The paid cubic veto rules this
out, leaving only \(r=2,3\).

For \(r=2\), the [actual many-label rank-two proof](../erk16-width25-eighth-nine-literal-single-clock-rank-two-many-complete/README.md)
excludes the entire graph, including its separate one-,
two- and three-site alternatives. For \(r=3\), the
[actual singleton and many-label exit](../erk16-width25-eighth-nine-literal-single-clock-rank-three-singleton/README.md)
and its stated many-label census close the branch
in these domains without a zero-pool assumption.
This contradicts the nonzero offseed direction
and proves the claimed support result.

The [earlier all-paid seed-only exclusion](../erk16-width25-eighth-nine-seed-only-seven-to-fourteen/README.md)
also removes numerical counts through fourteen
once that support is earned. This narrower
conclusion leaves the seed-only fifteen-or-more-label
chart separate and makes no unrestricted stage claim.
