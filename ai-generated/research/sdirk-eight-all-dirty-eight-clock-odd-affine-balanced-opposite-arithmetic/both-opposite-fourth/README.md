# The last opposite doubled endpoint arithmetic/arithmetic chronology is impossible

Consider an all-dirty strict ten-stage SDIRK tableau of order at least eight over a characteristic-zero field with exactly eight distinct numerical clocks. The physical endpoint labels are the two different D, the singleton graph has linear \(M\), and both literal end triples see only their own D and are true arithmetic. **This chart is impossible.** The new proof removes the only remaining placement: the fourth physical row from either end is the spare opposite D. It uses neither sign restrictions nor noncancellation of grouped doubled masses.

Indeed [own-D fourth](../pivot-closure/REGULAR-FOURTH.md) is impossible and [new singleton fourth](../new-singleton/FULL-CLOSURE.md) is impossible. The same exclusions apply after the genuine weighted reflection. Since there are only two D, both fourths have to be opposite. The already reviewed [trace pivot](../pivot-closure/README.md) and [opposite-D fourth ranks](../pivot-closure/OPPOSITE-D-RANK-DROP.md) then give the two true nonzero scalar reads and the actual first-front affine coefficient \(Q_1\ne0\) in [the regular opposite-D ingress](../pivot-closure/OPPOSITE-D-REGULAR-INGRESS.md).

## The actual fourth fit is an invariant of the two ends

Keep the earlier notation \(L=L_4(h)\), \(X=K A_2\), \(J=B K^2\), \(z_\pm=g_\pm/K\) at the literal endpoints, centered clocks \(-h,h\), and true arithmetic gaps \(u,v\). The mirror transforms \(K\) to \(K/\lambda\), swaps \(z_-,z_+\), and leaves \(J\) fixed, so
\[
          T=J z_- z_+
\]
is the same in both orientations. At the fourth opposite D, its second residual is given by the D-fibre root product in \(U\). The actual fourth primitive then gives
\[
    T=T_n(h,u)/T_d(h,u),\qquad T_n=-L Q_n,\quad T_d=6\kappa R_n^{(4)},
\]
where \(Q_n=3\kappa D_0(Q_{\mathrm{aff}}(h)-1)\), \(R_n^{(4)}=D_0(\mathcal J T_2-T_2)(h)\), with \(\mathcal J\) the ordinary primitive from \(-m\). The fourth-rank proof makes both nonzero. The code expands the two expressions explicitly using \(w=2h\). The reflected literal fourth yields the identical equation with \(v\). Cross-multiplication and stripping the genuine factors, including \(u-v\) (equal gaps were already excluded), gives one irreducible polynomial of degrees \((3,4,4)\) in \((h,u,v)\). No equality of gap orientation or inter-end scale has been assumed.

Use the exact first two front compatibility rows and eliminate the known nonzero affine coefficient so that the actual \(z_+=-Q_0/Q_1\). The [regular ingress](../pivot-closure/OPPOSITE-D-REGULAR-INGRESS.md) gives one irreducible front determinant of bidegree \((14,14)\), each of the two actual reflected graph reads, and the first reflected S paid \(U\) equation. Project those three rear rows individually against the new mirror polynomial in \(v\), removing only genuine phase and coefficient units. The retained \((h,u)\) row degrees are \((81,50),(90,62),(83,56)\). Nominal resultants are used only as necessity, retaining true leading degree losses.

## Exact finite coefficient census

The exact resultants with the front determinant in \(u\) have \(h\) degrees 1768, 2062 and 1846. They are reconstructed with the same strict a priori [CRT coefficient bound](../../sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final/README.md#deterministic-exact-reconstruction-not-a-modular-search) used for the preceding fourth-S closure. After true \(h\) factors, the common exact polynomial has degree 565. Its six irreducible factors give this complete census:

| Degree / multiplicity | Exact \(u\) support | Degree-stable simple place \((p,h,u)\), where needed |
|---|---|---|
| 6 / 2 | Exact line dividing \(C(u)\) | \((17,14,16)\) |
| 5 / 3 | Exact line dividing \(x_u-h\) | \((23,9,18)\) |
| 111 / 4 | Exact line dividing the genuine front pivot \(Q_1\) | \((23,20,5)\) |
| 3 / 7 | Exact line dividing \(n(x_u)\) | \((19,6,6)\) |
| 1 / 31 | \(h=1/2\): exact common polynomial \((u-1)^2\), all roots have \(x_u=h\) | Not needed |
| 1 / 42 | \(h=1\): exact common polynomial \(u^2\) | Not needed |

At each simple place shown, a true \(u\) equation preserves its full nominal degree, making the monic exact common \(u\) gcd integral there. The common residue gcd is a line, so the exact gcd has degree at most one. To prove that the line listed in the table is the exact common line, the degree 3, 5 and 6 branches work directly in \(\mathbb Q[h]/f\): take the gcd with the indicated exact guard and verify that line divides all four \(u\) rows. For degree 111 use the fraction-free linear subresultant \(a(h)u+b(h)\) of the previous front rank equations. In the true degree-111 field its slope is nonzero. Homogeneous Horner remainders show that it divides \(Q_1\) and every projected row **exactly**, without inverting a large coefficient. Thus no putative \(u\) outside the exact forbidden line is removed by a merely modular guard. The rational fibres use exact gcd over \(\mathbb Q\); their repeated roots have not been silently discarded. This excludes every extension of every candidate characteristic-zero coefficient field.

Run **`python check_both_opposite.py --backend /path/to/flint_multipoint.so`** with Python-FLINT 0.8 and SymPy 1.14. The backend can be built from `flint_multipoint.c` in the cited existing packet; omitting it uses the exact ordinary modular FLINT path. The accelerated CRT uses respectively 65, 78 and 70 checked primes; no primes substitute for the original coefficient calculation. The two physical fourth scalar transfer and pivot identities are checked on stock pinned Lean 4.36.0 in the companion packets. This finite field census and its conditional tableau theorem are source/exact-computation proofs, not a claim of a new native stage-floor theorem.

Together with the earlier [constant \(M\) arithmetic/arithmetic exclusion](../CONSTANT.md), the balanced opposite-D arithmetic/arithmetic chart is exhausted. Other multiplicities at eight clocks, more clocks, and methods with quadratic-zero rows are separate. The unrestricted strict SDIRK8 stage interval remains 10–11.
