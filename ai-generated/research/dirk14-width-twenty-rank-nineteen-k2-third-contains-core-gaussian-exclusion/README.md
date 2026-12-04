# Five Gaussian witnesses exclude the rank-two reverse core when it lies in the third adjoint

**Theorem (real, scoped).** In an original real ordinary lower triangular 20-stage Runge–Kutta tableau of order fourteen with true ranks \((e_6,e_7,e_{11})=(13,14,19)\), suppose \(\dim U_r=2\), the ordinary weighted moving coupling is zero, and the invariant reverse core satisfies \(U_r\subset M_3=\operatorname{Ann}E_{10}\). This is impossible. In particular a zero-coupling rank-two candidate cannot have a nonlocal true \(M_2\) generator: if it used two clocks, it and its genuine first clock advance would span \(U_r\) in \(M_3\). The rank-two zero-coupling cases with \(U_r\not\subset M_3\), and all nonzero-coupling rank-two cases, are not excluded here. The unrestricted real stage interval remains 20–21.

Use grade equal to rooted tree size minus one, the actual \(M_j=\operatorname{Ann}E_{13-j}\), reflected diagonal clock \(Y=I-C\), reflected transpose \(N\), and ordinary reflected weights \(\mathbf b\).

## 1. The corrected primitive and commutator budgets

The [true one-exit bands at reverse rank two](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md#2-weighted-multiplication-is-either-pure-core-or-injective-on-the-head) give \(M_6=U_r+\boldsymbol\eta\mathcal P_3(Y)\) and \(M_7=U_r+\boldsymbol\eta\mathcal P_4(Y)\), on at least six effective numerical labels. For \(j\le6\), the actual \(M_j\) moving degree is at most \(j-3\): otherwise advancing enough times by \(Y\) would first produce degree four still in \(M_6\), contrary to independence at its actual labels. We use only these caps, with no assumed placement of the double adjoint gain.

Causally project the full \(U_r\) with earliest same-clock pivots, writing \(\pi\) for reduction, \(E\) for zero reinsertion, \(Q=I-E\pi\), \(X\) for retained clock, and \(N'=\pi NE\). Use \(\mathbf v=\pi\mathbf b\) and \(\mathbf h=\pi\boldsymbol\eta\). Since the projection is same-clock and \(U_r\) is locally of zero sum, it preserves every numerical ordinary pool. Zero coupling makes all original pooled weights those of the fixed seven-node Gaussian rule, and each complete non-Gaussian raw weight block belongs to its local \(U_r\), by the cited coupling theorem. Thus **every retained weighted row** has a proper Gaussian label, and there is at least one weighted row at each of those seven labels. This does not remove head-only rows or force equal signs or one physical occurrence inside a Gaussian fibre.

For \(JP(x)=\int_0^xP(t)\,dt\) the true reflected scalar primitive error \(R(P)=N(\mathbf b\odot P(Y))-\mathbf b\odot JP(Y)\) belongs to \(M_{m+1}\) for \(\deg P\le m\). The projected correction is \(-\pi NQ(\mathbf b\odot P(Y))\), from \(M_4\) because the actual hypothesis \(U_r\subset M_3\) gives \(NU_r\subset M_4\). The full projected scalar primitive errors in degrees three, four and five therefore lie, respectively, in \(\mathbf h\mathcal P_1(X),\mathbf h\mathcal P_2(X),\mathbf h\mathcal P_3(X)\).

For \(K_N=YN-NY-N^2\), the original commutator defect on \(\mathbf b\odot P(Y)\) is \(YR(P)-R(xP)-R(JP)-NR(P)\in M_{m+2}\) for \(\deg P\le m\). The [actual projection correction](../dirk14-width-twenty-rank-nineteen-local-terminal-singleton-split/README.md#2-the-zero-coupling-gaussian-exclusion-requires-only-u_rsubset-m_4) uses only \(\pi(NU_r+YNU_r+N^2U_r)\), now in \(\pi M_5\) because \(U_r\subset M_3\). Thus the projected commutator \(K_{N'}=XN'-N'X-(N')^2\) on a scalar probe of degree at most three lies in \(\mathbf h\mathcal P_2(X)\); through degree four it lies in \(\mathbf h\mathcal P_3(X)\). These are linear tests of the original tableau, not a smaller order-fourteen method.

## 2. Refund the fourth and fifth actual weighted pivots

Let \(z_1,\ldots,z_5\) be the first five distinct proper *weighted* labels in the retained chronology, choosing the first row with \(v_i\ne0\) for a label. Let \(V_j(x)=\prod_{i=1}^j(x-z_i)\). At the first three witnesses a hypothetical zero head forces a zero diagonal via the scalar commutator on \(V_{j-1}\): the strict input prefix is zero and the pivot is nonzero. The primitive of \(V_{j-1}^2\) would then have zero numerical output at this pivot (and zero error when its head is zero), contrary to the positive square integral to its positive Gaussian clock. Its degree is at most four. This proves that all first three heads are nonzero without a restriction on interposed head-only rows.

For the fourth witness use the commutator on \(V_3\). Its degree-two head multiplier vanishes at all first three distinct clocks, because the whole weighted input is zero through those rows and their actual heads do not vanish. Thus this multiplier is zero, and the fourth diagonal is genuinely zero by its nonzero scalar pivot input. If the fourth head were zero, the scalar primitive of \(V_3\) would require \(JV_3(z_4)=0\). The exact Gaussian test below rules this out. Similarly \(V_4\) in the degree-four commutator has a degree-three head multiplier killed by the first four clock roots, refunding the fifth diagonal. The corresponding exact \(JV_4(z_5)\ne0\) proves the fifth head nonzero.

Every input-prefix assertion concerns all actual retained rows: a preceding weighted row's label is among the earlier stated witnesses, and a zero-weight row's scalar input is zero. We use no numerical sorting of the physical rows.

## 3. Four actual zero-prefix primitives yield a full rank Gaussian matrix

For the first four witnesses the two original scalar probes \(V_3,xV_3\) have zero numerical output through the explicit fourth; for the first five, \(V_4,xV_4\) have zero output through the explicit fifth. At each of the first five actual witnesses write \(d_i=v_i/h_i\), nonzero by the preceding proof. Dividing the primitive equations by the actual nonzero heads, the values of \(d_i JV_3(z_i)\) and \(d_i J(xV_3)(z_i)\) on the first four labels have respective degrees at most one and two. The values of \(d_i JV_4(z_i)\) and \(d_i J(xV_4)(z_i)\) on the first five have degrees at most two and three.

For a polynomial of degree at most \(D\) on \(n\) distinct nodes \(Z\), its evaluations against \(z^j/V_Z'(z)\) sum to zero for \(0\le j\le n-2-D\), by the leading coefficient of Lagrange interpolation. Thus the four probes give, in their stated order, \(2,1,2,1\) homogeneous constraints on the five \(d_i\). The first three constraints have support on the first four nodes. Their coefficients are the exact corresponding primitive values times \(z^j/V_Z'(z)\) and depend only on the fixed Gaussian labels.

At both splitting primes 673 and 1321 the seven reflected shifted Legendre roots are distinct, and all **420** first-three/fourth/fifth Gaussian role assignments give rank five in this six-by-five matrix. The same calculations verify \(JV_3(z_4)\ne0\) for all 140 first-three/fourth roles and \(JV_4(z_5)\ne0\) for all 420 fifth roles. The leading Gauss coefficient, all integration denominators through six, and every derivative denominator \(V_Z'(z)\) are units at the good places. Normalize the Gauss polynomial to monic and reduce its full factorization at a place over either prime in the ring generated by its algebraic roots over \(\mathbb Z_{(p)}\). The reductions are distinct and exhaust the split roots. Any exact rank loss or vanishing primitive would reduce to an explicitly excluded role. Thus the rank-five result holds over the reals, even though the unknown \(d_i\) are not assumed algebraic. It contradicts their nonzero values.

## Replay

The two exact modes use different good split places and independent rank computations, elimination versus explicit minor determinants, checking all primitive guards and matrix roles. The categorical chronological and projection budgets above are part of the written proof. No Lean-native whole-tableau claim or new global stage floor follows.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
