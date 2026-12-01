# Original real DIRK14 width 19: the M6 gain requires a nonzero numerical q pool

**Exact result.** For a real ordinary order-14 lower triangular RK tableau with width 19, full E11 and original double gain E7→E8 (the M6 placement), the usual actual reverse head q cannot have zero pool at every numerical clock. This is not an exclusion of the nonzero-pool original M6 gain, other double gains, or unrestricted width 19; the documented interval remains 19–21.

Here the numerical pool is the sum of the **raw signed q entries** at a fixed clock, not an individual q entry, an ordinary weight sum, or a sum over any putative physical equality class. Use the [original M6 flags](../dirk14-m6-original-low-core-exits/README.md), with their literal C(2), endpoints, nonzero actual reverse cubic d, and invariant dimensions k,z. That proof excludes k=3 and every z=0, so the only remaining choices are k=0,1,2 and z=1,2. It also excludes **all** z=1 when the numerical q pools vanish: by the label count only k=2 can reach that case, and then the actual nine-grade local q read contradicts the unmatched M4. None of these exits spends an E8 leakage refund.

For z=2 the complete zero-pool dispatch is:

| Original rank cell | Exact physical contradiction |
| --- | --- |
| k=0 | [Two-forward q-zero pool exclusion](../dirk14-m6-corefree-two-forward-zero-pool-exclusion/README.md), including constant and affine actual d |
| k=1 | [All true fourth/fifth flags](../dirk14-m6-one-reverse-two-forward-zero-pool-complete/README.md) |
| k=2, f5=3 | [Unsaturated seven-label dispatch](../dirk14-m6-two-two-unsaturated-zero-pool-complete/README.md), with actual E8 surplus retained |
| k=2, f5=4 | [Independent reverse-only cubic](../dirk14-m6-two-two-saturated-zero-pool-reverse-cubic-exclusion/README.md), including the escaping f4=2 and every active/endpoint second clock |

In the last two rows f5≤4 by the true U_f+wP₁ cap and f5≥3 by strict pure growth from f3=1. For completeness, in this zero-pool geometry the latter also follows directly. If F_j=F_{j+1} for j=3 or 4, write U for this common space. It is stable under A and C and kills ordinary b. At each positive fixed ordinary pooled nonzero clock, its whole scalar-unit restriction cannot agree with local U by the localized ordinary pairing. Take the first two distinct nonzero clock detections in original physical order, i.e. the first two clocks whose unit restrictions on seen coordinates fail to be local U restrictions; call those clocks a,t. Until the second detection the anchored p=x(x−a)(x−t) matches a single vector g∈U: at 0,a,t it is zero, at every other seen block use the available prefix match times p there, and add these independent local vectors using C invariance. Then A(p−g)=0 through the raw prefix. Its true stage primitive error is in F_{j+1}=U and Ag∈U. A genuine detecting functional at each of a,t annihilates U and reads 1 on the local unit, so both Jp(a) and Jp(t) are zero. This is impossible since Jp has derivative p and would have double roots at 0,a,t with degree four. This proves the rank split without imposing physical pivot assumptions.

No zero-pool alternative remains in the original M6 gain. The genuine nonzero-pool cells with (k,z)=(1,1),(1,2),(2,1),(2,2) are outside this table. The independent previous k=0 dispatch is not being repeated here.

```sh
bash replay.sh
sha256sum -c SHA256SUMS
```

The replay checks the five direct mathematical endpoint manifests and all their entries. Their individual exact arithmetic commands remain inside the corresponding packets. This dispatcher adds no Lean source.
