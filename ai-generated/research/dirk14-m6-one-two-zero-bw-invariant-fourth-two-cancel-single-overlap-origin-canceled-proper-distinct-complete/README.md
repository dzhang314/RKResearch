# Real DIRK14 M6 (1,2): completed canceled-origin proper overlap with a distinct reverse clock

**Exact scope.** Original real ordinary order-14 lower triangular
RK tableau on 19 physical stages, full \(E_{11}\), actual M6 double
gain \(E_7\to E_8\), actual \((k,z)=(1,2)\), all numerical \(bw\)
pools zero, and true \(F_4=U_f\).
Use the original terminal polynomials \(G,S\) and actual simple
eight-head hull \(K\).
Assume \(J_*=\gcd(G,S)\) has the two roots \(0,a\) with \(a\)
proper; \(a\) is the sole shared head \(\gcd(G,K)=x-a\);
and the genuine reverse-core clock satisfies \(\theta\ne a\).
Then this chart is impossible.
The true shared reverse clock \(\theta=a\), higher overlaps,
other M6 cells, and the unrestricted stage bound are separate.

## 1. Actual local rows and exhaustive mismatch split

At \(a\ne\theta\), the actual full trace \(1,w,U_f\) pays
one ordinary clean raw \(i_a\) and one distinct actual
ordinary-zero \(d\)-live head \(h_a\), with \(w_{h_a}\ne0\).
Any other same-clock raws are genuine \(U_f\) masks.
By the original signed fit and the **literal** local
read, their physical cases are:
- \(i_a<h_a\) (clean first), including any head amplitude;
- the head is fitted, \(\Delta=f(a)+u(a)w_{h_a}=0\) for
  \(f=G/J_*,u=S/J_*\), in either physical order;
- \(h_a<i_a\) and \(\Delta\ne0\), the earlier mismatch.

The
[distinct clean/fitted proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-origin-canceled-proper-distinct-clean/README.md)
excludes the first two. It includes a possible
\(u(a)=0\) in the clean-first case and does not
assume an unchanged individual ordinary sign at the
different reverse clock. No true shared \(\theta=a\)
transfer is used.

## 2. All exterior counts in the earlier mismatch

There are seven exterior head labels besides \(a\).
Count a label \(t\) as earlier precisely when its unit
restriction on the actual raw prefix before \(h_a\) is
not matched by genuine local \(U_f\).
This can be a nonclass or split \(\theta\)-block, not
necessarily a solitary physical carrier. Thus the
complete possible counts are \(j=0,\ldots,7\).
Here \(u(a)=0\) remains allowed, as do both physical
diagonals and any order of numeric clocks.

| Actual earlier count | Pinned exclusion |
|---|---|
| \(6,7\) | [True grade-six interpolation cap](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-origin-canceled-proper-distinct-gap-high-contacts/README.md), fixed ranks 35 and 8, no grade-five saturation. |
| \(5\) | [Literal mismatched pivot and boundary rank](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-origin-canceled-proper-distinct-gap-five-complete/README.md), exact rank with plane and low-degree restrictions, no diagonal assumption. |
| \(4\) | [Actual commutator then next raw](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-origin-canceled-proper-distinct-gap-four-next-raw/README.md), true capped spectral line and rank 40. |
| \(3\) | [Exhaustive three-way first-raw dispatch](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-origin-canceled-proper-distinct-gap-three-complete/README.md), both clean cases and actual fitted promotion. |
| \(2\) | [Exhaustive first- and second-raw dispatch](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-origin-canceled-proper-distinct-gap-two-complete/README.md), either old diagonal, only corrected outputs are divided. |
| \(0,1\) | [Actual preliminary fitted chain](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-origin-canceled-proper-distinct-gap-zero-one-preparatory-fitted-chain/README.md), including the same-clock old core-debut audit and nonzero preliminary diagonals. |

The raw \(b\)-weights and original lower triangular matrix
are not changed in the mismatch proofs. At lower counts
the independent old \(a\) scalar sample is calibrated by
a genuine zero **through** \(h_a\), and is not asserted
to be a value of the uncorrected cofactor when its
diagonal is nonzero. In particular the promoted
low-count chart uses no division of uncorrected \(Y\)
at a later true head.
Thus every count and every distinct-clock physical
placement in §1 is contradicted.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both modes verify all seven direct endpoint manifests
and rerun their exact prerequisite receipts. No native
compiler; no new unrestricted stage claim.
