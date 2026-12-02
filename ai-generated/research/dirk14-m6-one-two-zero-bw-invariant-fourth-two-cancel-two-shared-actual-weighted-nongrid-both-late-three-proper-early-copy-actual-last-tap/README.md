# Real DIRK14 M6 (1,2): the last proper tap into the signed repeat is mandatory

**Scope.** Original real ordinary order-14 DIRK on 19
physical stages, full \(E_{11}\), original M6 \((1,2)\),
nonzero \(q\)-pools, nonlocal cubic \(d\), zero \(bw\) pools,
true \(F_4=U_f\), with \(h=e=2\) and two genuine mismatched
proper shared heads, as in the
[actual both-late nongrid chart](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-short/README.md).
The opposite nonzero ordinary copies \(j,p\) in reverse
are both forward later than \(i_3\). Let \(p\) have exactly
three preceding proper weighted raws in reverse,
with reflected clocks \(a,b,c\) in their actual order.
Assume \(j\) precedes \(c\), and no off-clock zero-weight
exterior occurs through \(p\).
We prove that the literal reverse input from \(c\) to \(p\)
is nonzero, and that its missing pure tap is impossible:
\[
       N_{p,c}\ne0,\qquad
       3z^2-5(a+b)z+10ab\ne0,
\]
where \(z\) is the genuinely nongrid common reflected clock
of the pair. If \(j\) is fourth, or if an exterior intervenes
before \(p\), this proof makes no assertion.

## 1. The original missing pure tap is equivalent to a literal zero

Write \(y=1-c_{\mathrm{forward}},v=b\) and \(N=A^{\mathsf T}\)
in the true reverse order. The terminal has \(y=d=0\)
and occurs first. The genuine cubic \(d=N(vy^2)-vy^3/3\)
and the genuine bands \(Nd=dH,\ N(yd)=dK_1\) have no local
term at their actual grades four and five. The fixed proper
ordinary rows have individual \(d\ne0\) in the original
both-late chart. At the earlier copy \(j\), there are at
most two preceding nonzero-clock proper weighted rows;
there are no other \(d\)-live preceding rows except the
ones just described, by the exact tail count and the
no-exterior hypothesis. If \(d_j=0\), the two true
signed reads at \(j\) would kill all its strict taps
to those propers: for one donor use \(Nd=0\), and
for two use also \(N(yd)=0\) and the distinct clocks.
The literal terminal cannot contribute to either of
the first two positive ordinary moments. Then the
first moment at \(j\) would give \(N_{j,j}=z/2\),
so the actual second would give \(d_j/v_j=z^3/6\ne0\),
a contradiction. Hence \(D_j=d_j/v_j\ne0\).

At the two copies the first four positive scalar moments
are the original reads \(N(vy^k)\), \(1\le k\le4\),
with no local term. For the four distinct nonzero clocks
\(a,b,c,z\), let \(m\) be the ordinary tap solution with
RHS \((z^2/2,z^3/3,z^4/4,z^5/5)\), and \(g\) with
RHS \((0,1,L_4(z),L_5(z))\). The two actual normalized
ordinary rows, grouping only taps at their common ordinary
clock and padding any future donor with zero, are
\(m+D_jg,m+D_pg\). In particular at clock \(c\), the
actual \(j\)-row is zero by physical chronology:
\[
    0=m_c+D_jg_c,\qquad
    \frac{v_cN_{p,c}}{v_p}=m_c+D_pg_c=(D_p-D_j)g_c .
\]
Here \(v_c,v_p,D_j\ne0\), and \(D_p-D_j\ne0\) since the
opposite ordinary weights have \(d_p+d_j\ne0\). Thus the
pure coefficient \(m_c\) vanishes exactly when the actual
entry \(N_{p,c}\) does. Neither a ghost nor the actual
two signed copies was pooled in a signed read.

The positive-degree cardinal formula at \(c\) gives
\[
 (c-z)m_c=
 \frac{1}{c(c-a)(c-b)}\int_0^z y(y-a)(y-b)(y-z)\,dy
 =\frac{z^3[-3z^2+5(a+b)z-10ab]}{60c(c-a)(c-b)} .
\]
All denominators are fixed nonzero clock differences;
\(z\ne0\). The requested quadratic is therefore equivalent
to a zero of that actual entry, rather than a generic
padded-leading assumption.

## 2. The adjacent swap rules out the literal zero

If the actual entry vanished, \(c\) and \(p\) would have
zero couplings in both directions: \(N_{p,c}=0\) by
assumption, \(N_{c,p}=0\) by reverse lower triangularity.
They are adjacent in the physical reverse tail, by
the actual tail count, because all three proper weighted
predecessors and the earlier signed copy have occurred
and there is no exterior through \(p\). Swap the two
physical coordinates. Conjugating \(N\), or \(A\) in forward
coordinates, by this adjacent coordinate permutation
preserves lower triangularity: the only possible reversed
strict entry is between the two swapped positions, and
both such entries are zero. Diagonals are simply permuted.

For each rooted-tree stage vector, the same permutation
takes the old elementary vector to the new one, by
induction through \(A\)-extension and componentwise
products, starting from the unit vector. Permute \(b\)
by the same coordinates; its dot products are unchanged.
Thus every original order-14 test is unchanged, as are
all original rank spaces, weights per site, local cores,
the mismatched heads and their physical positions
before the earlier forward proper cuts. The two swapped
raws were both later forward than \(i_3\). That index,
the terminal, \(j\), and all exterior positions remain
unchanged. The second copy \(p\) now has exactly **two**
proper predecessors in reverse, still in the original
both-late chart. That is excluded by the public
[two-proper predecessor dispatcher](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-two-proper-complete/README.md)
for every allowed exterior count. This is a causal
permutation of the same 19-stage solution, not a
deletion of a raw or a numerical equality of ranks.

The standalone arithmetic replay independently verifies
the small cardinal integral and the complete adjacent
index audit at width 19. No Lean, numerical fit or
new stage bound is used.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

