# Fully shared seven labels: six active cubic labels in both directions

**Result.** A real width-20 ordinary DIRK14 tableau with the live literal forward origin, the pinned twelve-dead mask with seven shared labels, and exactly six actual cubic support labels in both directions cannot exist. This does not require a nonzero weighted read at every reflected active label or a hypothesis on the diagonal at the first proper weighted row. Other origin, support and width regimes are not covered.

<a name="the-common-proof-with-actual-weighted-detection"></a>

## Cubic carrier and the actual zero rows

Let \(S\) be the six proper labels, \(\Lambda=\{0\}\cup S\), and
\(d,v\) the true forward and reflected cubic defects. By §15.1
every reflected block has zero total, with one live mate per
nonterminal label; the forward sixth is dead and there is no dead
unit. The [paired-clock budget](../PROOF-CORE.md#paired-clock-dimensions-and-an-invisible-plateau)
then counts a nonzero reflected block by its dead restriction,
even if its weighted read vanishes.

Seven paid moments give \(\langle d_x,v_x\rangle=0\) at every
label. Each common active label therefore costs a dead dimension
beyond its first. There are exactly five common labels and only
five extras, so the common blocks are dead doubles and the two
exclusive blocks singletons. Five paid square moments now separate
\(\langle d_x^{\odot2},v_x\rangle=0\) on the common labels. On a
common double two unequal nonzero \(d\)-values would give two
independent forward tests against the nonzero reverse line,
which would cost a third dead site. Thus the nonzero original
cubes are uniform within every block; an equal active pair is
allowed. If the common block's weighted \(v\)-read is nonzero,
equal nonzero forward values would kill the total dead \(v\)-read
by the linear test, so that block has one active forward cube.

Put \(D_0=\bigoplus_{d_x\ne0}\mathbb R d_x\) on the dead sites.
The six genuine block components of \(v\) come from
\(v\mathcal P_5(Y)\) at grade eight. Their six independent dead
tests have annihilator \(D_0\) by dimension and the local linear
tests. The actual \(5+8\) pairings put \(F_5^+\) in \(D_0\).
If \(F_6^+\subset D_0\), its first clock advance would fill
invariant \(D_0\) in \(F_7^+\), contrary to §3 (an already
invariant sixth is also forbidden). So \(F_6^+\cap D_0=d\mathcal P_3\);
the preceding clock advances give \(F_5^+=d\mathcal P_2\) and
\(F_4^+=d\mathcal P_1\). The original rooted square is in \(D_0\),
giving \(d^{\odot2}=d\,h(C)\), \(\deg h\le3\). In particular
\(h(0)\ne0\) if a nonliteral zero has nonzero cube.

Seek the first five distinct active proper rows, and stop at the
first deviation from that sequence after literal zero. A new
proper silent row is excluded by the short/840/720 tests in
§§18.44 and 18.50a. At a proper repeat subtract the earlier
original same-clock row: a silent repeat becomes an active
seedless raw tied to an earlier proper seed, excluded by the
actual tied §18.23 tests; an equal active repeat becomes
fifth-clean and seedless. At a nonliteral zero subtract literal
row one, which clears its seed and leaves its cube unchanged.

A fifth-clean seedless row before the fifth proper seed has
its taps to the literal origin and at most four distinct proper
seeds killed by scalar moments of degrees zero through four.
If the cut has a sole preceding active zero raw, the actual
\(Ad\) zero kills that last tap. With zero seed and no earlier
tap, every word vanishes at this row, contrary to full
\(E_{11}^+\).

For two equally dirty zero copies \(j<k\), use the simultaneous
shear \(I-E_{j,1}-E_{k,j}\): the second subtraction is from
the **original** row \(j\). This gives both seeds zero and cubes
\(d_j,0\). With a silent second zero, subtract literal row one
at that row instead. All these changes are causal, clock-commuting
word similarities with contragredient outputs; they preserve the
diagonals. No rooted product is taken after a shear. The proper
seeded rows and their original \(h\)-values are unchanged.

## The active raw at numerical zero

Assume this raw interrupts the first five proper seeds, after \(k<5\) distinct earlier active proper rows and no earlier raw. At most one prior proper seed cannot produce the nonzero degree-two discrepancy, by the first scalar moment. Normalize the proper cubes by \(c=r^3/6\) at the first proper row \(r\); \(H_r=1\). The true ratios \(E=\Delta(X^3)/d\), \(D=\Delta(X^4)/d\), and \(T=A(Cd)/d\) on active reads are affine, quadratic and quadratic, respectively.

* **Two earlier, \(r,s\).** At the actual raw zero, \(E(0)=r+s\), \(D(0)=r^2+rs+s^2\), by the first two moments on the two proper donors. At the first intervening row before the next distinct proper seed, another zero or an equal proper repeat is fifth-clean after the above shear, with just the original active zero raw to kill by \(Ad\). A silent proper repeat becomes a second active raw at a different clock; it has the same \(E=r+s\) from the two seeded donors, making \(E\) constant against \(E(r)=3r/2\) and the checked \(2s\ne r\). Thus no intervening row is possible. At the next distinct proper clock \(w\), the actual \(-J[XP_{\{r,s,w\}}](w)\ne0\) in the fifth makes it active. Put \(K=XP_{\{r,s\}}\). The fourth \(\Delta K/d\) vanishes at zero; its two seeded readings give \(H_s=r(JK)(s)/(s(JK)(r))\). The raw's two donor taps divided by its actual \(d\) are \([X^2]L_i^{0,r,s}\), \(i=r,s\), giving \(T(0)=c\sum iH_i[X^2]L_i^{0,r,s}\); its own \(Cd\)-read is zero. Thus \(D,T\) are fixed by \(0,r,s\). The genuine degree-one through degree-three moments uniquely solve the actual scalar taps at \(w\), including its diagonal, on \(r,s,w\). The unknown \(H_w\) must satisfy the affine \(D(w)\) and quadratic \(T(w)\) comparisons. The homogeneous resultant is nonzero without cutting on the affine coefficient.

* **Three earlier, \(R=\{r,s,w\}\).** Let \(\bar h\) interpolate their normalized cubes in degree two. Through the raw, \(X\bar h(C)g=Cd/c\), including the masked current zero. Both \(\Delta(XP_R)\) and \(A(Cd)/c-\Delta(X\bar h)\) are true fifths, with zero at the raw. Their seeded ratios, interpolated quadratically at zero, give two equations. The first is \(b_r UV+b_s V+b_w U=0\), with \(U=H_s,V=H_w\), and checked \(b_w\ne0\). Substitute \(V=-b_w U/(b_s+b_r U)\), whose denominator cannot vanish at an actual \(U\ne0\). The actual first-three cubic and the second ratio equation are each homogeneous cubic before \(H_r=1\), with no single-variable cube, hence coordinate degrees at most two. After clearing the square denominator each has degree at most four in \(U\) and an exact factor \(U\). Divide only this actual nonzero factor. The padded cubic Sylvester excludes both equations.

* **Four earlier.** The actual four proper cubes identify the original \(h/c\) via cubic interpolation on those four nonzero clocks, **not** by imposing a zero value at numerical zero. The genuine fifth \(A(Cd)/c-\Delta(Xh/c)\) matches the scalar primitive through all four and the zero raw and vanishes at the raw. Its quadratic ratio from the first three active rows taken at zero is the target. The existing monic first-four and exact monomial-deflated degree-six algebra gives its nonzero norm. Removed monomial parameters already make the recovered cubic \(h\) a nonzero monomial on the first four, hence identically, contradicting the actual \(h(0)\ne0\).

Thus the first five proper rows are active, distinct, with only the literal origin preceding or interposed. Now apply the same **scalar** cyclic marked-fifth test of §18.50: the fifth cube is the cubic interpolation of the first four, and \(Xh/c\) has degree four and vanishes at the literal origin whether or not \(h(0)=0\). The \(ACd\) comparison therefore has no current-diagonal term; its old unit excludes the degree-six profile. Removed monomial cases either contradict the dirty zero's nonzero \(h(0)\), or, if zero is cubic-silent, give the usual exact diagonal contradiction. In the latter case \(u=h(C)\mathbf1-d\) for the monomial degree \(m=1,2,3\) has genuine fourth and fifth identities \(Au=Cu/(m+1)\), \(A(Cu)=C^2u/(m+2)\): the differences are pure in those grades and vanish on the first matching active seeds. Some weighted proper site is silent, so the first nonzero \(u\)-read is at a proper clock and cannot have both diagonals.

## Exact replay and scope union

The accompanying replay adds the numerical-zero tests to the pinned §18.50 implementation, sharing its first-four and scalar fifth provider. At \(100931\), after two and three there are 120 ordered roles each, with products \([12509,12509,65988,40904,41254]\) and \([6309,82097,51850,78567]\); after four the 360 roles give \(79170\). The old 720 marked-fifth roles are unchanged, including \([13439,37925,40197]\). The fixed polynomial degrees, exact \(U\) divisions and §13 split lift precede reduction.

If the forward support has six labels and all six **proper weighted**
reverse reads are nonzero, then the reverse support has six or seven
labels. Seven would force six common blocks and exceed the five
extras already by the linear test. Thus this corollary, in particular
the no-late case, needs no diagonal condition. The [separate
nonzero-diagonal determinant](DIRK14-NO-LATE-SIX-WEIGHTED-NONZERO-DIAGONAL.md)
retains its broader forward-count and dead-label hypotheses.
No unrestricted width claim is made.

## Removing the weighted-detection assumption

The proof above uses the dead restriction of each active reverse
block, not a nonzero weighted read; it includes equal active repeats
and the simultaneous zero shears. The exact replay is unchanged.

From the repository root, run `python3 -B ai-generated/research/dirk14-seven-shared-both-six-replay.py ai-generated/research/dirk14-six-proper-current-repeat-replay.py`.

## Support counts from the uniform-cubic ingress

**Scope/result.** Real ordinary width-twenty DIRK14, twelve dead rows, a live literal forward origin, and all seven nonterminal live Lobatto labels shared by dead rows (\(m=e=7\)). Write \(k_+,k_-\) for the numbers of actual forward and reflected cubic support labels. If \(k_-\ge6\), then \(k_+\le3\). Separately \((k_+,k_-)=(5,5)\) is impossible. No weighted detection, receiver position or diagonal restriction is assumed. This uses only the tracked forward ingress and no new arithmetic.

### Earn the uniform original cube on four or five forward labels

At each label every reflected pure through seven has total zero, and the forward sixth is dead (§15.1). Let \(D,R\) be the forward and reflected active label sets, and \(D_0=\bigoplus_{x\in D}\mathbb R d_x\) on the dead coordinates. The true mixed linear tests separate every \(\langle d_x,v_x\rangle\) by the scalar moments. Every common label needs at least two dead sites: a sole such read of \(v\) would be killed by \(d_x\), and then total zero kills the entire reflected block. There are five extras beyond one dead site at each of the seven labels. Thus \(k_-\ge6,k_+\ge6\) is already impossible by the common-label count, except for the \((6,6)\) case excluded in the both-six proof above.

In the proposed remaining exclusions \(k_+=4\) or \(5\). The five paid square moments separate all the individual \(\langle d_x^{\odot2},v_x\rangle\) on \(D\). A common double with unequal nonzero \(d\)'s therefore has zero reflected block; an actual common label with two unequal nonzero \(d\)'s needs a third dead site. At a forward-exclusive label nonuniformity also costs one extra beyond its minimum singleton. Thus the number of nonuniform forward labels is at most \(5-|D\cap R|\le2\) in every case claimed here.

Suppose there is one or there are two nonuniform labels. Then \(d^{\odot2}\notin D_0\) and \(F_6^+=d\mathcal P_3(C)+\mathbb R d^{\odot2}\) by rank five. The true seventh contains all of \(D_0=d\mathcal P_4(C)\), and also \(d^{\odot2},C d^{\odot2}\). On the one or two nonuniform labels their clock projections modulo \(D_0\) are separated by the constant/linear Vandermonde. Consequently \(D_0\) plus those one or two local square lines is a \(C\)-invariant space between \(F_6^+\) and \(F_7^+\). The §3 invariant-enlargement guard uses \(j=6,r=3\) and \(f_7^+-f_6^+=2<3\), and excludes it (including equality at a band). All active forward cubes are therefore uniform on their nonzero reads, and the original rooted square is in \(D_0\).

In fact \(F_6^+\cap D_0=d\mathcal P_3(C)\): it is immediate for \(k_+=4\), and if it had dimension five for \(k_+=5\), the sixth would equal invariant \(D_0\), again barred by §3. Thus the original square equals \(d\,h(C)\) for a polynomial of degree at most three.

### Earn the actual cyclic fourth and fifth

There is room only for \(f_5^+=3\) or \(4\): the true \(d\mathcal P_2\) already has rank three, and a fifth of rank five would equal the sixth and make it invariant under the clock.

* **Six reflected labels.** Their six actual reflected block components define six independent dead tests, by total zero and nonzero numerical support. All forward fifths annihilate those tests individually by six paid moments. If \(f_5^+=4\), then \(F_6^+=F_5^++CF_5^+\) by the §3 \(j=5,r=2\) guard and rank gain one. This sixth lies in the invariant six-dimensional dead annihilator. Its first clock enlargement fills that annihilator within the seventh, again violating the \(j=6,r=3\) guard.

* **Seven reflected labels.** The seven actual block tests on \(F_5^+\) have just the constant cofactor line, from six paid moments on seven labels. If \(f_5^+=4\), again \(F_6^+=F_5^++CF_5^+\). If the cofactor is zero, this sixth equals the invariant five-dimensional dead annihilator \(V\), impossible. Otherwise the sixth image has rank two, generated by the cofactor and its clock advance; thus \(F_5^+\cap V=F_6^+\cap V\) has dimension three and is clock-invariant. It contains \(d\) by the local mixed tests, hence also its entire cyclic clock hull, of dimension \(k_+\ge4\). This is impossible.

* **The separate \((5,5)\) case.** The one-clock functional argument of §18.50a applies with all seven blocks. If \(f_5^+=4\), some true fifth \(f\notin D_0\) exists: a fifth in \(D_0\) and its clock advance are in \(F_6^+\cap D_0=d\mathcal P_3(C)\), so over five active labels its multiplier must have degree at most two. Thus \(F_6^+=d\mathcal P_3(C)+\mathbb R f\) and \((C-\theta)f\in d\mathcal P_3(C)\). Let \(W\) be the reflected **block-zero-total** space killing the five actual \(d_x\)'s; dead restriction identifies it with the corresponding seven-dimensional local annihilator. It is clock-invariant and contains \(F_6^-\) by five mixed moments. The nonzero functional \(f|_W\) acts at only one numerical clock \(\theta\), because each other block of \(f\) is a multiple of \(d_x\). The true \(5+7\) pairings put \(F_6^-+YF_6^-\) in this invariant six-dimensional kernel. It has rank at least six by the reflected \(j=6,r=3\) guard and therefore fills it, an impossible invariant enlargement.

Thus \(F_5^+=d\mathcal P_2(C)\) by dimension three. A fourth in it clock-advances within it, so its degree-two multiplier has zero quadratic coefficient: a degree-three discrepancy cannot vanish on the at least four distinct active labels. The two true advances give \(F_4^+=d\mathcal P_1(C)\).

### Apply the existing ingress; no bound on earlier equal copies is needed

Use the numerical-zero and uniform marked-fifth proof above. Its head needs only the real forward carried seed at literal zero, proper clock labels in the same six-root set, the cyclic fourth/fifth, and the original \(d^2=d\,h(C)\) with \(\deg h\le3\). It does not need the both-six count once these are earned. In particular before the first five distinct proper seeds consider the first zero/repeat or first new proper silent: the new silent/tied active and fifth-clean equal-repeat guards are local. If the first interruption is an active zero, the after-three/four cuts end at that raw. After two, at the first possible interposed repeat before the next distinct proper seed, an equal proper or zero repeat (or a silent numerical zero) is made seedless fifth-clean by subtracting its earlier same-clock mate. All preceding seeded taps and the lone active zero-raw tap are killed by the already-paid scalar moments and \(Ad\). A proper silent repeat becomes instead an active raw at a distinct clock and fails the same constant-\(E\) check. This induction never needs a cap on the total number of later copies. The preliminary census therefore supplies exactly the old first-five carrier, and its final marked comparison excludes it. The same 120/120/360 numerical-zero roles and 720 marked-fifth roles apply unchanged.
