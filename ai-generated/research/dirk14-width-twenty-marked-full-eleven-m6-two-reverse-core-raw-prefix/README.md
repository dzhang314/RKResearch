# M6-double, two reverse cores: actual raw prefix and fixed-mesh missing-clock restrictions

**Scope.** As in the [virtual-cut implicit-fourth proof](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-implicit-fourth/README.md), take a real ordinary lower triangular twenty-stage order-fourteen tableau in the original rank tuple
\[
                   (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,17,18,19,20),
                         \qquad\dim U_r=2.
\]
We derive a necessary exact three-clock relation in the actual intermediate reverse quotient, exclude an early extra before either of the first two proper debuts of the full quotient, and restrict the remaining early extra to an actual third raw proper label. Independently, if all numerical reverse head pools vanish and \(C(2)\) holds, the omitted local clock must be nonzero, outside the fixed ordinary mesh, and equal to one of the first three intermediate proper labels, with nonzero actual ordinary and marked missing coefficients. There are finitely many explicitly described missing-clock candidates in this scoped fixed-mesh case. No restriction on clock monotonicity or individual weight signs is made. The remaining early-extra/explicit-fourth, off-mesh cases are not excluded by this packet.

## 1. The exact intermediate lower primitive bank

Use the actual reverse bands, clocks \(X=\operatorname{diag}(1-c)\), \(N\) and \(v\) of §1 of the virtual-cut proof; grades are rooted order minus one. The true reflected cubic \(d=D_3\) is localized at one clock \(\tau\ne0\). By the [local reverse cubic second-debut lemma](../dirk14-local-reverse-cubic-second-debut/README.md), \(\tau\) is the first raw physical label with \(v_i x_i\ne0\). Let \(s\) be the first *distinct* nonzero raw weighted label after it (not the total stage count). Choose the genuine head lift
\[
       q=Nd-(\tau/2)d,\qquad
                 \kappa=3(s-\tau)(s-2\tau)/\tau^2.
\tag{1}
\]
That lemma proves \(q=0\) on the entire strict physical prefix before the first weighted \(s\)-row, and \(q_i=v_i\tau^2s^3/[36(s-\tau)]\ne0\) at that row. Thus \(q\notin U_r\) modulo \(\mathbb Rd\), since its actual grade is four and \(M_4\cap U_r=\mathbb Rd\). It is a valid grade-four lift. Also the actual fourth scalar discrepancy is \(D_4=(3\tau/2)d+\kappa q\).

First project on \(\mathbb Rd\) alone by its earliest physical pivot. Write the intermediate triangular matrix, base and head as \(T_0,\beta_0,W_0\), and the remaining localized core direction as \(u_0\) at clock \(\sigma\), normalized at its own earliest physical (intermediate) pivot \(j\) to one. The omitted coefficient of \(v\) in this first projection is \(6/\tau^3\), because at the earliest weighted \(\tau\) the true \(d_i=v_i\tau^3/6\). At this pivot \(q_i=0\). Thus the exact intermediate low formula is
\[
 T_0(\beta_0p)-\beta_0 Jp
  =W_0\left(\kappa[x^3]p-\frac6{\tau^3}p(\tau)\right)
                       \qquad (\deg p\le3),
\tag{2}
\]
where \(Jp(x)=\int_0^xp(t)\,dt\). The primitive error from the omitted \(d\)-part is precisely minus that omitted coefficient times \(\pi_d Nd=W_0\); true discrepancies of degrees at most two die in the cubic line, and the degree-three true discrepancy is (1). The actual degree-four scalar errors and the actual primitive of \(W_0\) are in \(W_0\mathcal P_1\), since grade five is \(\mathbb Rd+q\mathcal P_1\). There is no omitted \(u_0\) in these intermediate laws. The local cubic lemma also gives \(\beta_0=0\) at every nonzero clock before the literal raw second weighted \(s\)-row, and \(W_0=0\) throughout that strict prefix.

In the further causal quotient along \(u_0\), and its subsequent causal numerical pair compression, use \(T,\beta,W\) as in the virtual-cut proof. Put \(\gamma=(\beta_0)_j,\ \lambda=(W_0)_j\), and write \(\pi_u T_0u_0=W L_3(X)\) for its actual cubic multiplier, whose top coefficient is nonzero by that proof. Formula (2) now gives
\[
 T(\beta p)-\beta Jp
  =W\left(\kappa[x^3]p-\frac6{\tau^3}p(\tau)
                         -\gamma p(\sigma)L_3(X)\right)
    \qquad(\deg p\le3,\ p(0)=0).
\tag{3}
\]
The correction is causal and is zero before the missing pivot \(j\). If \(\gamma\ne0\) and \(\sigma\ne0\), this pivot cannot precede the literal raw weighted \(s\)-row, since \(\beta_0\) has no nonzero-clock base before that row. If it is strictly later, the literal raw weighted \(s\)-row is retained with its nonzero base and head and is the first proper debut of the full quotient.

## 2. A three-label identity in the true intermediate array

Let \(a,b,c\) be the first three distinct nonzero base-live labels in the intermediate \(T_0,\beta_0,W_0\), with their chronological representative rows. They exist by scalar quadrature (projecting out the local sum-zero line preserves all moments). Put \(p=x(x-a)(x-b)\). The scalar inputs \(\beta_0p,\beta_0 xp\) vanish strictly before the third proper representative. Their true primitive errors are respectively constant-marked and affine-marked. As in the adjacent two-core proof, the determinant of their primitive values at \(a,b\) is
\[
             \det\begin{pmatrix}Jp(a)&J(xp)(a)\\Jp(b)&J(xp)(b)\end{pmatrix}
                     =a^3b^3(a-b)^3/120\ne0.
\]
Hence both actual heads at \(a,b\) are live. The constant primitive multiplier for \(p\) is nonzero, since otherwise both \(Jp(a),Jp(b)\) would vanish, giving three double roots at zero, \(a,b\) in degree four. In particular each of these two primitive values is nonzero. No fresh head-only or active-zero row may precede the third proper debut: it would force the same constant multiplier zero. Nor may a completed local pair of independent \((\beta_0,W_0)\) traces at either earlier proper clock precede that debut, since the two zero primitive outputs would force the same constant zero. This applies to actual raw rows, even if some dependent or zero pairs remain uncompressed.

The scalar commutator \(K_0=XT_0-T_0X-T_0^2\) on \(\beta_0p\) is in \(W_0\mathcal P_1\): its first scalar error is constant, the next scalar inputs \(xp,Jp\) use grade four, and \(T_0W_0\) is affine-marked. Two earlier live-head zeros make it identically zero. The actual third proper diagonal is therefore zero by its first nonzero input. Consequently \(T_0(\beta_0p)\) is zero on the whole prefix through the third proper representative, and
\[
                    \beta_0 Jp=H W_0
\tag{4}
\]
throughout that prefix for a nonzero constant \(H\), with its sign absorbed. At the third row this allows a dead head, and we never divide by it.

The two inputs of (4) agree on the whole prefix, so by causality their next primitives agree there. Since \(Jp\) has degree four and \(T_0 W_0\) is affine-marked, the scalar \(J^2p\) on the three proper representatives is a common affine polynomial times \(Jp\). Equivalently, for some affine \(L\),
\[
                       J(xp)(r)=L(r)Jp(r)\quad(r=a,b,c),
\tag{5}
\]
by \(J^2p=xJp-J(xp)\). On the first two labels the ratios are well-defined:
\[
 \frac{J(xp)(a)}{Jp(a)}
  =\frac{a(5b-3a)}{5(2b-a)},\qquad
 \frac{J(xp)(b)}{Jp(b)}
  =\frac{b(5a-3b)}{5(2a-b)} .
\]
The nonzero guards \(a-2b,2a-b\) follow from the just-earned nonzero \(Jp(a),Jp(b)\). Interpolating gives
\[
 L(x)=\frac{6(a-b)^2x-ab(a+b)}{5(a-2b)(2a-b)}
\]
and the exact factorization
\[
 J(xp)-L Jp=
 \frac{x^2(x-a)(x-b)\bigl(a^2b+a b^2+(a^2-4ab+b^2)x\bigr)}
                  {10(a-2b)(2a-b)} .
\tag{6}
\]
The replay checks this over the rationals. At the third distinct nonzero label (5) therefore forces the necessary relation
\[
                  a^2b+ab^2+(a^2-4ab+b^2)c=0 .
\tag{7}
\]
The coefficient \(a^2-4ab+b^2\) cannot vanish at an actual solution: that would require \(ab(a+b)=0\), hence \(b=-a\), where the coefficient is \(6a^2\ne0\). Thus the third clock is exactly \(-ab(a+b)/(a^2-4ab+b^2)\). This relation does not presume a mesh, a nonzero third head, or a particular placement of the omitted \(u_0\) coordinate.

If the third head is dead, (4) additionally gives \(Jp(c)=0\). Substitution of (7) yields
\[
 Jp(c)=\frac{a^3b^3(a-2b)(a+b)^2(2a-b)(5a^2-14ab+5b^2)}
                            {12(a^2-4ab+b^2)^4}.
\tag{8}
\]
Since \(c\ne0\) gives \(a+b\ne0\), the dead-third condition is necessarily \(5a^2-14ab+5b^2=0\).

## 3. No early extra before either of the first two final proper debuts

Return to the full compressed quotient. By the virtual-cut proof, strictly before its fourth distinct nonzero proper debut, its initial prefix has the first three distinct proper live-head representatives and at most one extra, necessarily live-head at a distinct fresh head-only label or the active zero. In this paragraph use \(r\) for the extra clock.

If the extra precedes the first proper debut, apply the actual anchored scalar inputs \(x,x^2\) in (3). Their inputs and outputs vanish through that row, so with \(k=6/\tau^3\)
\[
    k\tau+\gamma\sigma L_3(r)=0,qquad
    k\tau^2+\gamma\sigma^2 L_3(r)=0 .
\]
Since \(k\tau\ne0\), these force \(\sigma=\tau\) and \(\gamma\ne0\). But when both eliminated local lines are at \(\tau\), the raw second weighted \(s\)-row (at different clock) is retained with its nonzero intermediate base and head. The intermediate head is zero strictly before this raw row, and causal elimination at \(\tau\) cannot create an earlier head (any eliminated pivot before it has zero head). Hence no head-live extra can precede the first retained proper row. Contradiction.

Suppose the extra occurs after the first final proper label \(a'\) and before the second. Use \(p=x(x-a')\) and \(xp\) in (3); their inputs and outputs vanish through the extra and at the earlier proper row. The two errors at the extra give
\[
 k\tau(\tau-a')+\gamma\sigma(\sigma-a')L_3(r)=0,
 \qquad \kappa=k\tau(\tau-a')(\tau-\sigma).
\tag{9}
\]
The coefficient \(\gamma\sigma(\sigma-a')\) is nonzero: otherwise the first primitive error would be constant and zero by the extra, contradicting its nonzero primitive at \(a'\). At the \(a'\)-row, subtracting \(\sigma\) times the first primitive formula from the second, and using (9), gives
\[
             J(xp)(a')=\sigma Jp(a'),\qquad
                         \sigma=a'/2\ne0 .
\]
Here \(Jp(a')=-a'^3/6\) and \(J(xp)(a')=-a'^4/12\).

The missing pivot \(j\) has nonzero \(\gamma\) at nonzero clock, so cannot precede the actual raw second weighted \(s\)-row, as noted after (3). If it were exactly that row, then \(s=\sigma=a'/2\). Substitution in (1),(9), cancelling \(s-\tau\ne0\), would give \(3(s-2\tau)=6(2s-\tau)\), hence \(s=0\), impossible. Thus \(j\) is strictly later than the raw second row and \(a'=s\) is the first retained proper label. Equation (9), with \(\tau\ne a'\), shows \(L_3(r)\ne0\), so \(j\) is before the actual extra.

In the intermediate chronology through that extra, the missing \(j\)-row is the second distinct nonzero base-live label, at \(\sigma\): any earlier distinct intermediate proper label other than \(a'\) would be unchanged by the further projection and give a second final proper label before the extra. No third distinct intermediate proper label can occur before the extra either, since only the missing clock can change its scalar bases. If the extra is at a clock other than \(\sigma\), it is an actual intermediate head-only or active-zero row preceding the third proper debut, impossible by §2. If it is at \(\sigma\), its projected scalar base is zero and its head nonzero; its actual intermediate pair must be independent of the earlier missing pivot pair. Indeed if that pair were a scalar multiple of the pivot pair, after elimination by \(u_0\) it would remain proportional to that pair; its zero base and \(\gamma\ne0\) would force also zero head. Thus it is an unequal pair before the third proper debut, also impossible by §2. This excludes the extra before the second final proper.

The only remaining early extra can occur **after** the second final proper label \(b'\) (either before or after the third proper, but before the fourth). If it occurs strictly between the second and third, take \(p=x(x-a')(x-b')\) in (3). A zero \(\gamma p(\sigma)\) would make the primitive error constant; the extra forces it zero, and both \(Jp(a'),Jp(b')\) would vanish, contrary to their double roots. Hence \(\gamma\ne0,\ \sigma\notin\{0,a',b'\}\). The missing pivot cannot be after the extra: in that case the actual omitted correction would vanish on both earlier proper rows and on the extra, giving the same contradiction. Thus for this middle placement the three distinct intermediate proper labels through the extra are exactly \(a',b',\sigma\). The order of the intermediate missing pivot among these remains arbitrary. We do not draw this particular three-label census for an extra following an already-retained third proper row.

## 4. Fixed ordinary mesh in the zero-pooled C(2) branch

Assume now the additional two premises that every numerical pool of the escaping reverse head is zero and the original tableau satisfies \(C(2)\). Head pools are invariant under changing its lift by a local core vector, which has zero sum. We can use the orthogonal head lift \(q_\perp\perp U_r\) for the following census; the earlier low arithmetic always uses the true grade-four lift (1).

For completeness the fixed mesh follows from the genuine high-grade geometry **without** using an assumed \(U_r\subset M_4\) or a third-grade hiding theorem. The original \(e_6=13\) gives \(f_6=6\), and \(F_6\) is terminal-zero. The known grade-seven scalar/pure rank relation in the [terminal normalization](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md) gives \(e_7=f_7+8-\delta\), with \(\delta=1\) requiring \(L_7(c)\in F_7\). The literal original first zero under \(C(2)\) excludes that latter scalar polynomial (all pure vectors vanish at that coordinate and \(L_7(0)\ne0\)). Hence \(f_7=7\); noninvariance of \(F_6\) follows from the genuine outgoing three-detector test along an invariant \(F_6\), whose putative exterior rank one is impossible. Thus \(G_7=F_6+CF_6=F_7\) is the rank-seven terminal-zero one-exit advance.

Take the genuine real symmetric clock compression
\[
              F_6=U_f+h\mathcal P_{5-z}(C),\quad
              G_7=U_f+h\mathcal P_{6-z}(C),\qquad z=\dim U_f,
\]
where \(h\perp U_f\). The true local \(E_7=\mathcal P_7(c)+G_7\) trace is generated by its scalar unit, localized \(U_f\), and \(h\). The actual local annihilator is exactly the localized \(U_r\): an element localized in \(M_6=U_r+q_\perp\mathcal P_2\) has zero polynomial coefficient, by the other raw head labels (at least four of them by the common support guard). For any genuinely local terminal-zero column \(w\), the high bands also give the exact criterion
\[
 w\in U_f\quad\Longleftrightarrow\quad
              w\perp U_r,\ q_\perp^{\mathsf T}w=0,\ b\odot w\in U_r.
\tag{10}
\]
For necessity use the true grade-six pure and ordinary pairings with \(M_7^0\) and \(E_7\); the localized ordinary product's head part in \(M_6\) must be zero by the same support comparison. For sufficiency the first two conditions put \(w\in\operatorname{Ann}M_7^0=E_6+\mathbb R e_s\). The third kills its ordinary weighted value. Pair with every \(b(1-c)p(c)\), \(\deg p\le6\): locality gives zero on the left, the pure and terminal parts vanish, and the positive \((1-x)\) scalar Gram clears the degree-six scalar part. Terminal zero clears the separate \(e_s\) coefficient. Thus \(w\) is a localized true grade-six pure vector, proving (10).

If a nonterminal fibre is raw \(q_\perp\)-free, its localized \(h\) satisfies all of (10) by the actual pairings and \(b\odot h\in M_6\). Orthogonality to \(U_f\) forces this local amplitude zero. At a supported fibre the pooled \(q_\perp h\) is nonzero: otherwise the localized \(q_\perp\) would kill the scalar unit by zero-pool hypothesis, the localized \(U_f\) and the head, hence the entire local \(E_7\) trace. It would belong to \(U_r\), contrary to its nonzero local orthogonality.

The actual terminal representation is \(e_s=H_s(c)+u_s+hR(C)\), with \(u_s\in U_f\) and the scalar polynomial of degree at most seven. Pair with each of those localized supported \(q_\perp\) rows. Their ordinary pools and terminal entries are zero, and they kill the localized \(U_f\), so \(R\) vanishes at every supported fibre. At the other fibres \(h=0\) by (10). Thus **pointwise** \(hR=0\), with no need to assume enough roots to make the polynomial \(R\) itself identically zero. Consequently \(e_s=H_s(c)+u_s\). We have \(H_s(1)=1,H_s(0)=0\) by terminal and literal first rows, and orthogonality to \(\mathcal P_5\) under the positive \((1-x)\,dx\) Gram by pairing the true grade-seven pure term. Hence
\[
             H_s(x)=xD(x),\qquad
 D(x)=429x^6-1287x^5+1485x^4-825x^3+225x^2-27x+1
\]
is the normalized shifted-Legendre derivative. Its six roots are distinct and lie in \(0,1\): otherwise the product of its fewer than six sign-changing interior root factors, multiplied by \(D\), would have fixed nonzero sign against the positive weight \(x(1-x)\) on the open interval, contradicting the degree-five weighted orthogonality. The replay checks that orthogonality, normalization and reflection symmetry exactly.

Every noncontributing off-grid nonterminal fibre indicator belongs to \(U_f\) by this terminal relation (also nonterminal repetitions at clock one, with literal terminal omitted). Its ordinary pool is zero. The positive scalar integral with the degree-one terminal factor and a squared hull yields at least seven distinct nonterminal ordinary labels; thus exactly the seven nonterminal roots are contributing. Moreover the ordinary row localized at any off-grid nonterminal fibre annihilates the entire \(E_7\) trace: zero ordinary pool kills its unit, pure pairing kills \(U_f\), and the actual \(b\odot h\in M_6\) kills the localized head after summation because all members of \(M_6\) now have zero numerical pools. Hence that localized ordinary row belongs to \(U_r\) and is zero in the full reverse quotient. All seven nonzero proper base-live labels of the full quotient are therefore precisely
\[
                        \mathcal D=\{1\}\cup\{x:D(x)=0\},
\tag{11}
\]
using reflection and \(D(1-x)=D(x)\). This concerns the full projected bases, not individual raw physical weights. All these labels are distinct and nonzero.

## 5. Exact fixed-label exclusion and surviving missing clock

The intermediate scalar base differs from its final reconstruction only at the one missing clock \(\sigma\). Thus if \(\gamma=0\), or \(\sigma\in\mathcal D\cup\{0\}\), all three first intermediate proper labels are drawn from (11). The same would be true if \(\sigma\) were a nonzero off-mesh label but its first proper occurrence followed the intermediate third proper debut.

This is impossible by (7). For each of the two split primes \(1237,1361\), the six roots of \(D\) reduce to six distinct nonzero residues different from one. The replay checks all \(7\cdot6\cdot5=210\) ordered distinct triples of their union with one. The polynomial
\[
                         F(a,b,c)=a^2b+ab^2+(a^2-4ab+b^2)c
\]
is nonzero in every such role (products respectively \(462,361\)). Its value on any actual fixed triple is therefore nonzero in characteristic zero: the roots are integral at a place over either prime because \(429\) is a unit and \(D/429\) is monic, reduction is injective on the six roots, and a vanishing actual value would give a vanishing checked residue. No arbitrary real coefficient or unknown missing clock is specialized here.

Consequently \(\gamma\ne0\), \(\sigma\notin\mathcal D\cup\{0\}\) and the first three intermediate proper labels include \(\sigma\) and two fixed proper labels. At off-mesh \(\sigma\) the intermediate actual base equals \(\gamma u_0\) (all final bases at that clock are zero), so the literal missing pivot \(j\) is exactly its first proper representative. If it is the first or second intermediate proper label, its head is live by §2. If it is third and its head is dead, (8) would force \(5a^2-14ab+5b^2=0\) for two distinct fixed labels. The replay checks all 42 ordered fixed pairs, both products nonzero (\(1221,829\)). Thus the actual missing marked coefficient \(\lambda=(W_0)_j\) is nonzero in every surviving allocation.

The remaining missing clock is in the following finite explicitly described set. If it is third, it is \(-ab(a+b)/(a^2-4ab+b^2)\) for two distinct \(a,b\in\mathcal D\) (at most 21 unordered pairs). If it is first or second, by symmetry of \(F\) in its first two arguments it is a root of
\[
                     (b+c)\sigma^2+(b^2-4bc)\sigma+b^2c=0
]
for two ordered distinct fixed labels \(b,c\in\mathcal D\) (at most 84 values; the nonzero leading coefficient follows from the positive fixed proper mesh). Exclude the zero and fixed labels as above. This is a finite restriction on actual off-mesh missing clocks, not a claim that all these candidates are feasible or that the entire branch is now closed.

## Replay

The new exact replay checks the rational primitive factorization and fixed-label reductions in two independent split places. The actual low-grade calibration, intermediate chronology and high-band local mesh binding are mathematical. No unrestricted stage-floor increase or whole-tableau Lean certificate is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
