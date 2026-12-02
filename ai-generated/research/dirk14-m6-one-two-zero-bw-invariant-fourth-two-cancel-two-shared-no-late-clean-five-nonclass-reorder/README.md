# Real DIRK14 M6 (1,2): a literal reverse eigenline makes the proper nonclass clean-last case causal

**Exact scope.** The original real order-14 ordinary DIRK
width-19 full-\(E_{11}\) chart, original M6 gain,
\((k,z)=(1,2)\), zero numerical \(bw\) pools and
actual \(F_4=U_f\), as in the
[proper nonclass first-clock theorem](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-proper-nonclass-first/README.md).
In particular \(h=e=2\), \(\theta\) is a distinct unheaded
proper fixed clock, and the actual unit and no-late
guards of that theorem hold. Its only ordinary-live
clean raw at \(\theta\) is \(p\), and its two real masks
are \(m,j\). Here assume the remaining physical ordering
\(m<j<p\) in forward indices. This case is impossible.
The different chronology where the clean row is earlier
than the last mask is covered by the
[causal latest-mask erasure](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-clean-five-causal-mask-erasure/README.md).
Together these exclude exactly the stated guarded
proper-nonclass clean-five case. The class-algebra
clean-five case, the nonproper reverse clock,
unpaid units or raw-support guards, and any other
rank placement are not covered. No unrestricted
bound changes.

## 1. Both crossed couplings are literally zero

Use the original forward order and reverse covariance
\(N=A^{\mathsf T}\) on original real coordinate
functionals. The pinned nonclass theorem proves
the **actual**, non-projected relation
\(N\ell=\alpha\ell\). Its \(\ell\) is supported
on exactly the three \(\theta\) raws, with all
three entries nonzero. In particular \(\ell_p\ne0\).
For a physical row \(i\) crossed by moving \(p\)
just after \(j\), namely \(j<i<p\), one has
\(\ell_i=0\). At the \(i\)-th coordinate of the
actual reverse eigenline relation,
\[
 \ell_m A_{m i}+\ell_j A_{j i}+\ell_p A_{p i}
               =\alpha\ell_i=0 .
\]
Both mask-row terms vanish by the original
lower triangle (their physical rows precede \(i\)).
Thus the clean row has \(A_{p i}=0\).
The other crossed coupling \(A_{i p}=0\) was
already zero by the original triangle, since
\(i<p\). This proves both directions, not only
a numerical zero trace or a pooled clock sum.

Permute \(p\) to immediately after \(j\), keeping
the relative order of all other stages. Denote
the permutation of actual stage coordinates by
\(P\). The permuted triangle and weight are
\(A'=P A P^{-1}\), \(b'=bP^{-1}\).
Only pairs \(p,i\) with \(j<i<p\) change physical
order; both matrix entries there are zero, so
the permuted tableau is also lower triangular.
A permutation preserves the original unit and
pointwise products; the conjugation relation
\(A'P=PA\) then sends the original stage vector
of every rooted forest to its permuted vector,
by the actual rooted recurrence. The weights
match since \(b'P=b\). Thus this physical
reordering does not change the order-fourteen
tableau or any stage-value equalities used in
the proof. In particular \(E'_7=P E_7\),
\(E'_8=P E_8\), and the entries of the actual
cubic \(d'^\sharp\) are those of \(d^\sharp\)
in the permuted coordinate list.
The actual relations \(b'_j=d'^\sharp_j=0\)
and \(\operatorname{Ann}E'_8=d'^\sharp P_2\)
are unchanged in meaning.

## 2. Adjacent substitution is truly causal even at the clean diagonal

In the now actual forward order \(m<j\) and
\(p\) is immediately after \(j\). On the block
the old local \(E_7\) profiles were in \(\operatorname{span}(1,g)\),
with \(g_m\ne0\), \(g_j\ne0\) distinct and \(g_p=0\).
This is the same after the permutation. Delete
the mask \(j\) by literal restriction \(T\), and
let \(S\) reconstruct its value as
\[
               x_j=(1-g_j/g_m)x_p+(g_j/g_m)x_m .
\]
This is a fixed linear combination of the two
remaining physical coordinates. It follows that
\(TS=1\), \(\Pi=ST\) fixes all true \(E'_7\),
and \((\Pi-1)x\in\mathbb R e_j\) on all vectors.

Although the retained \(p\) is physically
immediately after \(j\) before deletion, it
does not introduce any above-diagonal tap into
\(T A' S\). Rows before \(j\) did not tap \(j\)
at all. At \(p\) itself, a tap to \(j\) is
redirected only to the earlier \(m\) and
the row's own diagonal \(p\), which is allowed
in an ordinary DIRK method. There is no
retained row strictly between \(j,p\), and for
every later row both substitution coordinates
are already earlier. Thus the actual reduced
array is lower triangular. It has \(18\)
retained stages and retains their original
ordinary weights, since \(b'_j=0\).

## 3. The same original one-hole transfer pays every retained tree weight

The proof in the causal erasure parent needs an
earlier-coordinate decoder **only to derive
lower triangularity**. Its two mathematical
error steps take \(TS=1,\Pi|_{E'_7}=1\),
\(\operatorname{im}(\Pi-1)\subseteq\mathbb R e_j\)
and a literal restriction \(T\). These all
hold here, with lower triangularity now checked
directly rather than assumed from an earlier
decoder. In detail, any original one-hole
context of charge \(r\le5\) has ordinary
read in \(b' P_r(c')+\operatorname{Ann}E'_{13-r}\);
the scalar polynomial weights are paid by
the original rooted-order integration-by-parts
proof. The second summand lies in \(d'^\sharp P_2\).
Both terms kill the actual \(e_j\) because
\(b'_j=d_j'^\sharp=0\).
After composing \(T A'S\), original low stage
expressions through grade seven reconstruct
exactly. Every later projection error is a
linear combination of original contexts of
charge at most \(13-8=5\) on \(e_j\).
In a product through grade thirteen there is
at most one factor with any projection error,
so the unchanged original other factors
supply exactly those paid contexts and no
two-error product. The remaining original
ordinary sum therefore agrees for every
rooted tree through order fourteen.

The unconditional
[DIRK14 theorem](../../lean/DIRK-ORDER-FOURTEEN.md)
RKCert.Paired.dirk_order14_charZero_field forbids
this real eighteen-stage ordinary lower triangle.
The theorem is used without assuming that the
permuted or reduced array remains in the original
rank/chronology chart. This is the required
contradiction for \(m<j<p\).

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

Both modes pin the unconditional floor and verify both
original mathematical inputs. Replaying the causal
mask-erasure parent includes the nonclass first-clock
replay transitively.
Rational controls audit the two directional crossed
entries, the permutation equivariance, and the allowed
new diagonal under insertion of the actual clean value.
They are not approximate tableaux or a new order search.
