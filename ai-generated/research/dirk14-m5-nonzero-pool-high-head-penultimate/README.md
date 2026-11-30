# Real DIRK14 high-head local escape: the duplicate is literally penultimate

**Scope.** Assume the original real order-14 ordinary DIRK width-19
full-\(E_{11}\), \(M_5\) gain and the remaining simultaneous high-head
geometry of the
[actual local escape packet](../dirk14-m5-nonzero-pool-high-head-local-escape/README.md).
In particular \((k,z)=(2,2)\), saturated \(f_5=4\), nonzero numerical
\(q\)-pools, \(\gamma\ne0\), escaping \(f_4=2\), and the overlap is at
a proper fixed clock \(\tau\).
The two physical members of the unique \(E_{10}\)-class duplicate
are indexed \(i<j\) in forward order. Then \(j=18\), the actual
terminal is \(s=19\), and with \(y=1-c_{18}\ne0\),
\[
            A_{18,18}=y/2,\qquad
            b_{19} A_{19,18}=b_{18}y/2,\qquad
            (D_3)_{18}=b_{18}y^3/6 .
\]
This is not an exclusion of the remaining high-head geometry.

## 1. Every later ordinary weight apart from the literal terminal is zero

The earlier packet proves that all physical \(b_\ell v_\ell\)
vanish for \(\ell>j\), \(b_j\ne0\), \(c_j\ne1\), and that \(j\)
is the first reflected row with nonzero \((1-c_\ell)b_\ell\).
Consequently all later forward \(b_\ell\) at clocks other than
1 are zero, even at repeated numerical clocks.

Now let \(c_\ell=1\), \(j<\ell<s\). The exceptional forward
axis \(Z\) is at the proper \(\tau\), not at 1, so \(v_\ell=w_\ell\).
If \(w_\ell\ne0\), then \(b_\ell=0\) by the true \(b_\ell v_\ell=0\).
If \(w_\ell=0\), the original terminal stage identity
\(e_s=G(c)+u_s+wS(c)\), \(G(1)=1\), yields \(u_{s,\ell}=-1\).
At this clock the only possible pure direction is the
single-amplitude physical mask \(H\). Hence this preterminal
row is in that mask class. Its class is a singleton:
the unique double class has clock \(c_j\ne1\).
Its ordinary pooled weight is zero since \(b\odot H\in U_r\);
therefore its only raw weight is zero. This covers a
preterminal row sharing the literal clock 1 without treating
that row as the terminal. The literal \(b_s=1/56\ne0\) remains.

## 2. The entire zero-weight tail before the terminal is removable

In forward indices the true first reverse condition is
\(A^{\mathsf T}b=(1-C)b\).
For any \(j<\ell<s\), its left side at physical \(\ell\)
is \(A_{s\ell}b_s\): all rows before \(\ell\) have zero tap
by lower triangularity and the other suffix weights are zero.
The right side is zero. Thus \(A_{s\ell}=0\) throughout
that interval. Every weighted retained row up through \(j\)
also has zero tap to it by the original chronology.

Delete **all** stages strictly between \(j\) and \(s\).
The retained rows of \(A\) use only retained columns.
Consequently the retained submatrix keeps their entire
elementary stage values for every rooted tree: induction
uses the actual unit, each true matrix advance and each
pointwise product, with no claims about the deleted rows.
All deleted ordinary weights are zero. The resulting honest
lower-triangular tableau therefore has unchanged rooted
output weights in every order. This holds for a removed
stage of any numerical clock, including later copies of the
duplicate clock or preterminal clock-1 values.

Invoke only the already proved **unrestricted** theorem
[RKCert.Paired.dirk_order14_charZero_field](../../lean/DIRK-ORDER-FOURTEEN.md)
([proof source](../../lean/RKCert/DirkOrder14Bound.lean)):
every characteristic-zero field lower-triangular tableau
of all-tree order at least 14 has at least 19 physical
stages. It applies over \(\mathbb R\) to the smaller
tableau without any extra marking or rank hypothesis.
Hence no stage can have been removed and \(j=s-1=18\).
This does not invoke the new high-head argument as a lower
bound, so there is no circularity.

The later duplicate's diagonal and defect are already
calculated in §4 of the local escape packet. Its true \(D_1\)
equation now has only the two literal rows 18 and 19:
\(b_{18}A_{18,18}+b_{19}A_{19,18}=(1-c_{18})b_{18}\).
Substitute the already paid \(A_{18,18}=y/2\) to get the
displayed nonzero terminal tap.

## Replay

```sh
bash replay.sh
lean -j1 M5HighHeadPenultimate.lean
sha256sum -c SHA256SUMS
```

Use colon-separated RK_M5_INPUT_ROOTS for direct packet
locations and RK_M5_REPO for the pinned unrestricted
floor source when not replaying in the repository.
The Python replay separately checks all rooted elementary
columns through order eight on a rational tail-deletion
example with both clock-1 and duplicate-clock ghosts.
That is an algebra sanity check, not a numerical
order-14 candidate. The stock module checks the generic
rooted restriction induction and scalar tap algebra.
The unrestricted floor is an existing native theorem,
identified by its source hashes rather than recompiled here.
