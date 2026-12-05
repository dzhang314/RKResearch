# Fourteen live DIRK14 labels: all five- and six-literal-mask allocations are impossible

**Scoped theorem.** No real ordinary lower triangular order-fourteen tableau of physical width twenty in the original nonterminal \(C(2)\) rank window
\[
 b_s\ne0,\quad c_s\ne1,\qquad(e_6,e_7,e_{11})=(13,15,19)
\]
with fourteen distinct dirty numerical \(d\)-labels and live numerical signed pools can have at least five literal joint-zero ghosts. We exclude all such allocations, including a literal first-ghost row. Counts with at most four ghosts remain separate.

## 1. Genuine ghost refund and the invariant cap

Use the true [cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md) and the general \(C(2)\) facts of §§1,4 of the [fifteen-live census](../dirk14-width-twenty-nonterminal-c2-fifteen-live-census/README.md); those facts need only the stated rank window, not fifteen dirty labels. In particular \(f_6=6,f_7=7\), the literal first row is zero at clock zero with every genuine pure value zero there, the grade-seven scalar/pure split is direct, \(F_7=F_6+CF_6\), and the maximal clock-invariant part of \(F_6\) has rank at most four by the true three-detector causal projection. Write \(K\) for the literal ghost coordinate space (\(b_i=d_i=0\)), \(k=\dim K\), and \(m\) for the number of weighted clean rows (\(b_i\ne0,d_i=0\)). We have \(k+m\le6\). Since \(b\odot F_6\subset M_6=d\mathcal P_4\), all \(F_6,F_7\) vanish at every weighted clean row.

Let \(K_*\) be the span of all literal ghost axes except for the literal first axis, if the first row is a ghost. Every such axis belongs to \(F_7\): it is in \(E_7=\operatorname{Ann}(d\mathcal P_4)\) by its zero \(d\)-entry; its degree-at-most-seven scalar profile is orthogonal to \(\mathcal P_6\) by its zero ordinary weight and true scalar/pure pairing, hence a multiple of shifted \(L_7\); its first-row value zero forces that polynomial's value zero at zero, hence the multiple zero. Thus \(K_*\subset F_7\). This argument uses actual scalar and pure coordinates, and does not put the literal first ghost itself in \(F_7\).

If \(K_*\not\subset F_6\), since \(F_6\subset F_7\) has codimension one, their exterior traces outside \(K_*\) coincide with dimension \(7-\dim K_*\), and are clock-invariant by \(CF_6\subset F_7\). Localize this actual common trace at any clock. At a singleton dirty label its dirty value is zero by \(d\)-annihilation (the omitted masks have \(d=0\)). The first literal ghost, if outside \(K_*\), has value zero in every trace by the literal origin. Each weighted clean value is zero already by the pointwise \(b\)-product law. At a repeated dirty pair the trace has local dimension at most one by the two original nonzero \(d\)-entries. For \(k\ge5\) there is at most one extra dirty row: \(k=6,m=0\) gives only fourteen singleton dirties; \(k=5,m=1\) likewise; \(k=5,m=0\) gives fifteen actual dirties, with one repeated dirty pair. Thus in a singleton case the common invariant trace is zero, and in the only repeated case it has dimension at most one.

If \(k=6\), \(\dim K_*\) is five or six and the common trace would have positive dimension despite singleton dirties, impossible. If \(k=5\) and the first row is not a ghost, \(\dim K_*=5\), so the common trace would have dimension two, impossible even with one repeated pair. Hence in both cases \(K_*\subset F_6\), contrary to the invariant cap four. The only remaining high-mask case is \(k=5\) with literal first ghost. Here \(\dim K_*=4\), and again noncontainment would give a rank-three invariant exterior trace, impossible. Thus \(K_*\subset F_6\) and is exactly its maximal invariant component. One-exit symmetric clock compression, as in the census, gives a genuine \(h\), cleared on \(K_*\), with
\[
                           F_6=K_*+h\mathcal P_1,\qquad
                           F_7=K_*+h\mathcal P_2 .
\tag{1}
\]

## 2. The first ghost and one other exception form a fixed scalar mesh

The true fifth signed map \(\Gamma:F_5\to M_7/(d\mathcal P_5)\) must vanish here. If it did not, \(M_7\) would be entirely dirty-supported, placing the literal first ghost axis in \(E_6\). Its scalar polynomial of degree at most six has zero positive Gram norm by its zero ordinary weight, hence is zero; the axis would be pure despite its nonzero first-row value. This is impossible. Since \(m\le1\), the true kernel square gate of the cyclic ingress gives \(F_5\subset K\), hence \(F_5\subset K_*\) because of its zero first-row values. The nonzero cubic and strict growth give \(3\le f_5\le4\). At \(f_5=3\) a covector on \(K_*\) with kernel \(F_5\) pays the scalar affine one-cut law. At \(f_5=4\) the entire \(K_*\subset F_5\) pays the full affine law. In either case the principal lower triangular array \(T\) deleting \(K_*\) satisfies
\[
 Tp-Jp\in h\mathcal P_2\ (\deg p\le6),\quad Th,T(Ch)\in h\mathcal P_2,
\]
and the one-cut affine law through degree five (full affine if \(f_5=4\)). Indeed \(AK_*\subset F_7\), and on the cut the omitted scalar input is truly in \(F_5\) with image in \(F_6\). The literal first origin has zero head.

There are no exterior labels of multiplicity three or greater: the \(E_7=\mathcal P_7+F_7\) restrictions to three exterior rows at a single clock lie in the span of the constant row and \(h\) by (1). A nonzero locally supported covector annihilating those restrictions would belong to \(M_6=d\mathcal P_4\), impossible by the other dirty labels. The same coordinate-difference argument makes every actual repeated exterior pair have unequal head values. This includes a dirty/clean or dirty/first-ghost overlap. Thus the [generic four-mask repeat gate](../dirk14-four-mask-generic-fifth-repeat-gate/README.md) applies. Its necessary prefix has first four live proper heads and fourth implicit, fifth live explicit, an immediate unequal-head copy of the fifth's proper clock, then the sixth distinct proper row. At \(f_5=4\) the full affine law would make the fourth explicit by the true commutator of the anchored first-three hull, contradicting that gate. Thus we may use \(f_5=3\) and its one-cut conclusion. In the gate's normalized first-five recurrence parameter, \(s=-2\); its actual normalized five-node moments are
\[
                  (2)_j/(3)_j=2/(j+2),\qquad 0\le j\le7 .
\tag{2}
\]

The retained exterior has sixteen physical rows. It consists of the literal first ghost at zero and either fifteen dirty rows at fourteen labels (one pair), or fourteen singleton dirties and exactly one weighted clean. Thus apart from the first ghost, the other exceptional physical part is either one repeated dirty pair or the sole clean. Denote its clock by \(\tau\). It is not zero: a dirty pair at zero would give an exterior triple with the literal first ghost, and a clean at zero cannot be later than the literal zero first row (the clean-axis scalar profile in \(E_7\) would have value zero at the first physical row and value one at the clean row at the same clock; pure values vanish at both). The generic repeat gate's early proper repeat therefore has to be at \(\tau\): the first ghost's only clock is zero, every other dirty label is singleton, and the sole clean in its alternative can form a proper repeat only by sharing a dirty label at its own clock \(\tau\).

Let \(V\) be the hull of fourteen distinct dirty labels, \(\mu_\xi=1/V'(\xi)\). Their barycentric scalar moments vanish through degree twelve. The actual \(d\)-moments vanish through eleven; \(d\odot h\) moments vanish through six by \(h,Ch\in F_6\) and \(d\perp E_{11}\). Thus
\[
                  [d]_\xi=\mu_\xi D(\xi),\quad [d\odot h]_\xi=\mu_\xi H(\xi),
                               \qquad\deg D\le1,\quad\deg H\le6.
\]
At singleton dirty labels \(D\ne0\) and \(h=H/D\). If \(H=0\), in the sole-clean case \(h=0\) everywhere outside masks (also on the first ghost and clean), or in the pair case \(h\) is supported only on that one repeated label; both contradict (1). Hence \(H\ne0\), and the genuine vector
\[
                        u=H(\mathbf c)-D(C)h-k_*\in E_6
\]
with literal mask correction \(k_*\in K_*\), is supported only on the first ghost and the other exceptional physical part. This uses \(hD\in F_6\). Neither exceptional component can vanish identically: if it did, multiplication by the remaining exception's clock factor would kill the whole actual \(u\). This would put a nonzero scalar polynomial of degree at most seven in \(F_7\) (head multiplier degree at most two), impossible by directness and sufficiently many singleton dirty labels. Thus the scalar profile of
\[
                         u_0=(C-\tau I)u/(-\tau)\in E_7
\]
is the nonzero polynomial \((X-\tau)H/(-\tau)\), degree at most seven, while its actual support is solely the literal first ghost. That row has zero ordinary weight. True scalar/pure pairing through grade thirteen therefore gives \(\int_0^1 (X-\tau)H(X)p(X)\,dX=0\) for \(\deg p\le6\). Hence
\[
                              (X-\tau)H(X)=\lambda L_7(X),\qquad\lambda\ne0 .
\tag{3}
\]
In particular \(\tau\) is a simple interior Gauss root of \(L_7\). No division by the pooled dirty denominator at an exceptional physical peer has been used.

## 3. The occupied proper repeated clock cannot be a Gauss root

Normalize the generic repeat gate's occupied fifth (and first copied) proper clock \(\tau\) to one, with first four proper normalized clocks \(t_i\) and \(t_5=1\). Those first four live proper rows are all singleton dirties because the only other exception is at the fifth clock or numeric zero. On them the genuine head satisfies \(D(\tau t_i)h_i=H(\tau t_i)\), up to the harmless common nonzero head normalization. The normalized five-node moment functional (2) has actual weights proportional to \(t_i/(h_i U_5'(t_i))\), where \(U_5\) is their distinct-clock hull and all five original heads are live. Test it on \((X-1)H(\tau X)\), of degree at most seven. The first four terms become proportional to \(t_i(t_i-1)D(\tau t_i)/U_5'(t_i)\); at the fifth the expression vanishes by its \(X-1\) factor, regardless of an individual repeated dirty head's profile. The common barycentric sum is zero because the numerator has degree at most three, below four. By the genuine moments (2),
\[
                         \int_0^1 t(t-1)H(\tau t)\,dt=0 .
\]
Equation (3) and \(\tau\ne0\) now give \(\int_0^\tau xL_7(x)\,dx=0\).

But the exact shifted Legendre differential equation \((x(1-x)L_7')'=-56L_7\) gives, at the simple interior root \(\tau\),
\[
 \int_0^\tau xL_7(x)\,dx
      =\frac{\tau(1-\tau)L_7'(\tau)(1/56-\tau)}{54}.
\]
All factors except the last are nonzero by simplicity and interiority, and \(L_7(1/56)=-47128151943/215886856192\ne0\) proves the last factor nonzero as well. This contradiction eliminates both possible first-ghost high-mask allocations, including the case of a clean sharing the dirty repeated clock. Thus every \(k\ge5\) is impossible in the fourteen-live chart.

## Replay

Both exact modes verify the new elementary shifted Legendre integral and its rational endpoint guard. All primitive, chronology and rank transfers use the pinned previous mathematical endpoints. This is not a new standalone Lean certificate or an unrestricted stage-count improvement.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
