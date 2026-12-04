# A common-clock quartic stops the nine-slot zero-pool seed-origin and rank-two cases

Use the real width-26 order-16 divided zero-pool nine-effective-offseed-slot chart of the [exact pure flag reduction](../erk16-real-rank-seven-high-offseed-divided-zero-pool-nine-slots/README.md): sixteen original physical seed sites, exactly two original divided offseed copies at \(\xi\), opposite signed entries there, and nonzero proportional ordinary weights on that block. The genuine cyclic fifth, sixth and seventh seed traces are \(J\mathbb R[X]_{\le q-1}, J\mathbb R[X]_{\le q}, J\mathbb R[X]_{\le q+1}\), and the common seed-zero silent kernel \(K\) is invariant of codimension one in the effective silent-axis space. The original nonsilent origin gives the fixed nine-point Lobatto hull. The following remaining nonsilent cases are impossible, even without a matched original fifth lift on the block:
* literal seed origin with \(q=1\);
* literal living offseed origin with \(q=2\).

Only \(q=1\) literal living origin (fixed hull) and \(q=1\) literal silent origin (moving hull) are left in that nine-slot dispatcher. No new unrestricted width claim is made.

## 1. A true pair of scalar masks

Let \(a\) be the first physically nonzero living effective offseed clock, and \(\beta\) the last living effective clock other than one. In both stated branches \(a,\beta\) are different proper Lobatto nodes. All remaining living sites are original retained rows, since the paired block became a silent slot. As in the exact flag reduction, a silent axis whose clock is not \(\xi\) is in \(K\): the sole quotient dimension has clock \(\xi\), as the block slot is missing from \(K\).

In the \(q=2\) living-origin case \(J\) is quartic. Set \(Q=J\). Choose true \(F_5\) lifts \(\mathbf w,\mathbf v\) of \(J,XJ\). Then \(\mathbf v-C\mathbf w\) is in the actual \(F_6\) seed-zero kernel, hence in \(K\), and its \(C\)-mark stays in \(K\). Consequently
\[
                   C(C-\xi I)\mathbf w
                          =C\mathbf v-\xi C\mathbf w-C(\mathbf v-C\mathbf w)
\]
is truly in \(F_6\), and realizes \(X(X-\xi)Q\). Its value is zero at every slot of clock \(\xi\), as is the scalar input there. Every other silent-axis advance lies in the quiet \(AK\), and every earlier living effective clock at the first receiver has clock zero, which is masked. The actual degree-six forward primitive at \(a\) gives \(\int_0^a X(X-\xi)Q=0\).

In the \(q=1\) seed-origin case \(J\) is quintic, \(J(0)=0\), and \(Q=J/X\) is quartic. Use the actual \(F_6\) lift \((C-\xi I)\mathbf w\) of \((X-\xi)J=X(X-\xi)Q\). It and its scalar input vanish on the possible unearned silent clock \(\xi\); all other silent-axis advances are quiet. There are no earlier nonzero living offseed inputs at \(a\). Hence the same true left stop is paid.

For the opposite direction the common input is \(G=(1-X)(X-\xi)Q\), of degree six. When \(q=2\), the genuine marked fit of \(Q=J\) is \(\mathbf gP_0\) on seeds of degree at most three, so the masked signed fit is in \(L_5=\mathbf g\mathbb R[X]_{\le5}(\mathbf c)\). When \(q=1\), the true fit of \(J\) has degree at most four. At the **literal original seed origin**, the actual pure lift is zero, the genuine scalar \(J(0)=0\), and the true \(g_i\) there is nonzero. Thus \(P_0(0)=0\). All sixteen original seed clocks are distinct, so away from this one literal seed origin the weighted fit of \(Q\) is \(\mathbf g(P_0/X)\), with the polynomial coefficient of degree at most three. In the true fitted input at any other original seed the two masks still have degree at most five in that coefficient. The only unaccounted original seed coefficient is at the literal first row and cannot contribute a transpose tap at \(\beta\) by strictness. This is not a division by a repeated scalar clock.

In both cases the original pair inputs are zero **both in the scalar input and in the signed fit**, by \(X-\xi\). Hence there is no reflected discrepancy contributed by the two original copies even when one physically follows \(\beta\). The original signed fitted advance and true reflected primitive discrepancy are in \(P\) and vanish at the original retained column \(\beta\); every later retained living unit is masked by \(1-X\). Thus
\[
                   \int_0^a X(X-\xi)Q=0,\qquad
                   \int_\beta^1(1-X)(X-\xi)Q=0
\tag{1}
\]
are both actual scalar consequences on the original receivers. Neither uses a presumed reverse identity of the folded array at other columns.

## 2. All 210 quartic compatibility minors are nonzero

In both cases \(Q\) is the monic product of four proper interior Lobatto roots, while \(a,\beta\) are distinct proper complementary roots. For literal seed origin \(Q\) is obtained by removing the zero factor of the fixed five-node complement; for literal living origin the four-node complement already avoids both endpoints. Set
\[
           L_j=\int_0^a X^jQ,\qquad R_j=\int_\beta^1 X^j(1-X)Q .
\]
Equation (1) says \(L_2-\xi L_1=R_1-\xi R_0=0\), so that \(L_1R_1-L_2R_0=0\). This minor does not divide by a signed weight, an integral, or \(\xi\).

The attached arithmetic uses the monic derivative of the shifted Legendre polynomial of degree eight to identify the seven interior Lobatto roots. It visits every four-subset of these seven roots and every ordered pair of remaining proper roots (\(\binom74\cdot3\cdot2=210\)). At each of primes \(1033\) and \(100483\) the seven roots are distinct and avoid zero and one, and the rational polynomial and moment denominators are units. Each exact product of the 210 minors is nonzero, with residues \(640\) and \(37632\). In the characteristic-zero splitting field the monic roots are integral at these primes and reduce bijectively to the seven residues. A characteristic-zero zero minor would reduce to a tested zero, impossible. Thus neither asserted original case survives. The two remaining \(q=1\) cases are left open here.
