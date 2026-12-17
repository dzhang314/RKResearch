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

The following result excludes five forward cubic labels in the same
live-origin mask without any reflected-support assumption. It strengthens
the earlier separate \((5,5)\) case, whose proof is kept above.

## Five forward cubic labels fail the already-paid tied first-raw test

**Scope.** Real ordinary width-twenty DIRK14, twelve dead rows, **live literal forward origin**, and all seven nonterminal Lobatto labels shared by dead rows (\(m=e=7\)). Exactly five global forward cubic labels are impossible, with no hypothesis on reflected support, weighted detection, receiver position or diagonal. The only exact arithmetic used below is already tracked.

Let \(d\) be the original forward cubic, \(D_0=\bigoplus_{d_x\ne0}\mathbb R d_x\), and \(\dim F_6^+=5,\ \dim F_7^+=7\). The five active labels give \(F_6^+\cap D_0=d\mathcal P_3(C)\): otherwise \(F_6^+=D_0\) is invariant, forbidden by §3 at \(j=6,r=3\). The one-clock-functional proof of §18.50a, as reproduced in the tracked support argument, now gives \(F_5^+=d\mathcal P_2(C)\) **independently of reflected cubic support**. Indeed the seven-dimensional reflected block-zero-total annihilator \(W\) of the five \(d_x\)'s contains \(F_6^-\) by five paid mixed moments. A fifth outside \(D_0\) would give \(F_6^+=d\mathcal P_3+\mathbb R f\), \((C-\theta)f\in d\mathcal P_3\), and a nonzero one-clock functional \(f|_W\). Its invariant six-dimensional kernel contains \(F_6^-+YF_6^-\), contradicting the same guard. A fifth in \(D_0\) has a cubic multiplier which must clock-advance within that same cubic band; five distinct labels force degree at most two. The identical advance from the fourth gives \(F_4^+=d\mathcal P_1(C)\).

If the cubes are uniform on their nonzero reads in each fibre, the **original** rooted square belongs to \(d\mathcal P_3\) and the tracked uniform ingress of the both-six note excludes them. This ingress uses the earned cyclic bands, not the opposite support count. If there were only one or two nonuniform labels, \(D_0+\mathbb R d^{\odot2}+\mathbb R C d^{\odot2}\) would be invariant between \(F_6^+\) and \(F_7^+\): the two shifts split the local square directions modulo \(D_0\). The same \(j=6,r=3\) guard excludes this. In the remaining nonuniform case we have
\[
 F_6^+=d\mathcal P_3+\mathbb R d^{\odot2},\qquad
 F_7^+=d\mathcal P_4+d^{\odot2}\mathcal P_1 ,
\]
since the two square shifts are independent modulo \(D_0=d\mathcal P_4\).

### The actual first six proper reads

Every cubic-silent row is now genuinely seventh-clean. At the first proper silent row \(j\), if at most five proper labels \(R\) have occurred through \(j\), the degree-at-most-six hull \(XP_R\) has zero input on that actual cut. Its seventh discrepancy has nonzero read \(-J(XP_R)(c_j)\) by the pinned length-at-most-five tuple guard (§13 and the generic shared-clock note). Numerical zeros do not affect the hull; the unique literal unit is later. Therefore all six proper labels occur through \(j\). In particular numerical zero is **globally** cubic-silent, \(D=S\setminus\{y\}\) consists of five active proper labels, and \(j\) is the first actual \(y\), preceded by all five labels of \(D\).

Before the fifth distinct proper seed, an earliest numerical-zero extra or equal proper repeat is made seedless by subtracting its earlier original same-clock mate. The relevant rows agree on all original seventh pures (the displayed seventh is a function of \((C,d)\)); the new row is truly seventh-clean. Its input moments kill all earlier seeded taps, and no earlier raw exists. Its entire word row would vanish. An unequal proper repeat becomes active seedless, and the existing **tied** §18.23 gates exclude it before the fifth seed (zero/one predecessor by the short moments; two/three by the tied primitive; four by the actual marked fourth comparison). There is no proper silent row yet. Thus the first five proper stages are consecutive after literal zero, all active distinct, and their forward seeds are exactly one.

The next actual row cannot be numerical zero or an equal proper repeat: after the same causal subtraction its scalar moments through degree six kill all earlier taps into the six seeded rows \(0,D\), and its own seed is zero. If the next row is \(y\), it is the unique seventh-clean current on \(0,D,y\). Put \(\beta=e_j^\mathsf T A,\ \omega_x=(J L_x^{0,S})(y),\ H=XP_S\), and \(\mathfrak w=\beta A-\beta(yI-C)\). Its actual diagonal is \(\omega_y\ne0\). The true \(\beta C^i d=0\), \(i=0,\ldots,3\), give \(\omega_x d_x=\eta/P_D'(x)\) on the five actual singleton predecessors, with \(\eta\ne0\). Its true scalar primitive through degree six makes the \(\mathfrak w\)-pools \(\kappa/H'\), with \(\kappa=\omega_y^2 H'(y)\ne0\) by the literal current. The true \(\mathfrak w d=0\) gives
\[
                  \sum_{x\in D}\frac1{\omega_x H'(x)P_D'(x)}=0 ,
\]
the already excluded unmasked six-role sum of §§16.1/18.32 (split \(1237\), product \(1197\)). No global receiver or weight premise is used at \(j\). The next row is consequently the first genuinely unequal proper repeat \(\tau\in D\).

### The same tied first-raw determinant, in the forward word

Causally subtract the earlier \(\tau\)-row from the actual repeat by a unit lower triangular similarity commuting with \(C\). It preserves word grades, scalar seed/output pairing, and the actual diagonal. The literal and five earlier seeds are unchanged; the repeat seed is zero and its cubic contrast nonzero. In these coordinates \(F_6^+\) has basis \((\text{transported }d)\mathcal P_3+\mathbb Rw\), where \(w\) is the transported original rooted square, **not** a newly squared shear.

Use \(C,A,g\) instead of \(Y,N,g_-\) in the tracked §18.58 reverse-five ingress. Here \(D=S\setminus\{y\}\) is the actual ordered set of five proper seeds, \(g\) the actual carried forward seed, \(c=r^3/6\) at the first proper seed \(r\), \(u=(\text{transported }d)/c\), and \(h_i=u_i/g_i\) at the five proper seeds. The primitive discrepancy is
\[
              \Delta(p)=A p(C)g-(Jp)(C)g,\qquad
              \Delta(X^2)=c\,u.
\]
The actual scalar positive moments and the cyclic ratios of \(\Delta(X^3),\Delta(X^4),Au,A(Cu)\) pay the same first-four and dense-fifth computations: first moments exact, \(\Delta(X^2)=c u\), the next ratios affine/quadratic, and the current proper seeded coefficient included in each solve. The six physical seeds through the fifth are literal zero and the five unit proper seeds, with no earlier raw.

For \(Q_j=(X-\tau)X^j,\ j=0,1\), let \(p_j\) fit \(Q_j(i)h_i\) on \(D\), and zero at literal zero, in degree at most five. The true sixth \(U_j=A(Q_j(C)u)-\Delta(p_j)\) is \(Jp_j\) at those seeds. At the actual first raw its read is zero: \(Q_j(C)u-p_j(C)g\) matches zero throughout the cut, **including the diagonal input** \(Q_j(\tau)u_{\rm raw}-p_j(\tau)g_{\rm raw}=0\), and the remaining primitive read has zero seed. Write \(U_j=u P_j(C)+\lambda_j w\), \(\deg P_j\le3\). Dividing at the actual active raw and at the active earlier \(\tau\)-seed (but not by a diagonal), \(Jp_j(\tau)/h_\tau\) is a common constant times \(\lambda_j\). The quartic cofactor of \((Jp_j)(i)/h_i\) across \(D\) is another common constant times \(\lambda_j\), since \(P_j\) is cubic. The two-by-two determinant is therefore exactly the tracked tied first-raw test, with no use of the reverse mixed-\(d\) cofactor, later raw, or weights.

Use the pinned `dirk14-six-proper-current-repeat-replay.py --six-proper-reverse-five-ingress` first-raw part only: the symmetric six proper roots supply the same 720 ordered seed roles and all five ties (3600 roles, norm product \(28671\) at \(100931\)). It uses the same exact monomial deflation, marked fifth and padded \((2,3)\) comparison. At an excised monomial parameter, its first-four recovery gives \(h_0=(X/r)^m,\ m=1,2,3\). The first matching seeds already detect the true fourth/fifth differences, hence \(z=h_0(C)g-u\) satisfies \(Az=Cz/(m+1)\) and \(A(Cz)=C^2z/(m+2)\) globally. This \(z\) is nonzero at the actual raw and is zero at **every** numerical-zero site, since \(d\) is zero there and \(h_0(0)=0\). At its first nonzero actual row the single diagonal cannot have both ratios. This completes the five-label exclusion without changing any replay bytes or the unrestricted stage interval.

## Four forward cubic labels

**Scope.** Real ordinary width-twenty DIRK14, twelve dead positions, live literal forward origin, and all seven nonterminal live Lobatto labels shared by dead rows (\(m=e=7\)). Exactly four forward cubic support labels are impossible, independently of reflected support, actual diagonals or receiver position. No new arithmetic is required.

Let \(d\) be the actual forward cubic and \(D_0=\bigoplus_{d_x\ne0}\mathbb R d_x=d\mathcal P_3(C)\). The last equality uses four distinct active clocks. Thus \(D_0\) is invariant and four-dimensional inside the true sixth. The fifth has rank three or four: \(d\mathcal P_2(C)\) already has rank three, while \(F_5^+=F_6^+\) would make the sixth invariant. If \(f_5^+=4\) and \(F_5^+\subseteq D_0\), then \(F_5^+=D_0\) violates §3 at \(j=5,r=2\) with gain one. Otherwise choose \(f\in F_5^+\setminus D_0\). Now \(F_6^+=D_0+\mathbb Rf\) and \(Cf\in F_6^+\) make that whole sixth invariant, violating §3 at \(j=6,r=3\) with gain two. Hence
\[
                   F_5^+=d\mathcal P_2(C),\qquad F_4^+=d\mathcal P_1(C).
\]
For the fourth, advance a quadratic multiplier into the fifth and compare on all four distinct actual active labels; the cubic discrepancy must vanish identically.

If nonzero cubes within each fibre are uniform, the original rooted \(d^{\odot2}\) equals \(d\,h(C)\) by cubic interpolation on the four labels. The uniform-cubic ingress above then excludes it. This uses only its stated forward cyclic/primitive carrier, not a reflected support count.

Otherwise the true rooted square is outside \(D_0\); hence \(F_6^+=D_0+\mathbb R d^{\odot2}\). Every original cubic-silent site is sixth-clean. At the first proper silent row \(y\), if at most four proper labels \(R\) have occurred through it, the degree-at-most-five hull \(XP_R\) has zero true input on the entire cut, including the current row and all zero-clock sites. Its discrepancy is in \(F_6^+\) and has nonzero read \(-J(XP_R)(y)\) by the pinned length-at-most-four guard. There is no earlier unit. Thus all four support clocks are proper, they occurred strictly before \(y\), and \(y\) is a new label. In particular every numerical-zero site is cubic-silent.

There is no repeat before \(y\). At the first numerical-zero extra or equal-cube proper repeat, use a causal clock-commuting shear subtracting the earlier original same-clock mate. The resulting seed is zero. Its true sixth is zero since every original sixth is a function of \((C,d)\); this is a statement about transporting the original flags, not recomputing a rooted square. The actual scalar moments through degree five kill all taps into the earlier distinct seeded sites (literal zero and at most four proper labels), and the diagonal acts on zero seed. Then all word reads there are zero, impossible. At the earliest unequal proper repeat the same shear instead produces a nonzero true cubic contrast and hence an active seedless raw tied to an earlier label. The actual tied §18.23 gates before the fifth seed exclude it, using the already-earned cyclic F4/F5; the preceding literal zero and at most four active proper seeds are untouched. Thus the four consecutive proper seeds \(u,v,w,x\) after literal zero are active, distinct, with original unit forward seeds; \(y\) is the next actual row and is fifth-clean.

**Use the actual all-proper first-clean test.** Take the paired equations of §§15.23/16.8 at the actual row \(y\), not a substituted weighted receiver. Its six input sites are \(0,u,v,w,x,y\), all seeded. Let \(\ell_i\) be the degree-four cardinals on the five earlier labels. For \(\delta=A_{yy}\), the true degree-zero through degree-four scalar moments give the earlier taps \(J\ell_i(y)-\delta\ell_i(y)\). The true \(Ad=A Cd=0\) at \(y\) have no cubic input at its own site, since \(d_y=0\). Thus eliminating their common actual diagonal gives the determinant \(S_y(D)=s_0+s_1D\), \(D=d_x\), of the two primitive and interpolation rows on \(d,Cd\). The \(D^2\) term cancels because both \(D\)-columns are proportional to \((1,x)^\mathsf T\). The old genuine leading-four scalar and marked comparisons give \(q_0=q_1D\); the tested polynomial \(H=tz(s_0q_1+s_1q_0)\) is the same degree-at-most-three polynomial in the third cubic as in §15.23 (there \(t,z\) denote the two earlier cube parameters). No unknown diagonal or \(q_1\) is divided. The same \(t^3F_2\) deflation, padded retention of finite actual profiles, and exact monic norm apply to the same 720 ordered all-proper roles at \(100279\), product \(64359\). This excludes \(y\), completing the four-label exclusion without changing any replay.

## A shared three-axis rank argument

Use either chronological word orientation \(N,X,g\) and the true discrepancy \(\Delta p=Np(X)g-(Jp)(X)g\). Assume \(\dim F_5=4,\ \dim F_6=5\), and the paid enlargement \(F_6=F_5+XF_5\). Suppose \(K\subset F_5\) is an invariant three-dimensional clock subspace. There are originally six distinct proper seeded labels, the pinned proper set \(S\), with no restriction on the position of a seeded unit row. All other labels on the actual word belong to \(0,S,1\). Then the existing three-passive-read test contradicts these hypotheses.

Indeed \(K\) splits into its actual numerical clock components, with at most three support clocks. In each such block keep the first sequentially independent rows of the restriction to \(K\), and subtract their linear combinations at each later dependent row. This is a causal unit lower triangular word similarity that commutes with \(X\). The independent kept reads now lift three true fifth coordinate axes. Rows at all other clocks, including their seeds, are untouched, so at least three of the six original proper seeded labels still have seeded passive rows. The operation affects only later rows from earlier rows at the same clock. It need not preserve individual live rows or any rooted product, neither of which is used after conjugacy.

The passive restriction removes exactly the three genuine axes from
each bank. Thus the fifth restricts to \(f\mathcal P_0\) and the
sixth to \(f\mathcal P_1\) by the paid clock enlargement. Take the
first three distinct nonzero seeded passive labels in physical order.
The occurring triples contain three proper nodes or two proper nodes
and the unit. Apply the [paid whole-cut test of §16.7a](DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#167a-three-actual-passive-reads-exclude-a-rank-one-fifth)
using the three genuine fifth lifts. This covers the unit even when
seeded before any proper clock; neither an unseeded-unit assumption
nor another passive similarity enters.

## Three forward cubic labels are impossible

This uses the same live-origin, fully shared seven-label mask and does not require level uniformity, a hypothesis on the opposite support, or any premise on the first weighted receiver's position or diagonal.
The three cubic block columns give a clock-invariant fifth subspace \(D_0=d\mathcal P_2(C)\) of dimension three. The [cyclic argument below](#three-forward-cubic-labels-the-cyclic-case-and-the-noncyclic-residual) excludes fifth rank three. If the fifth has rank four, take \(K=D_0\) in the [shared three-axis argument](#a-shared-three-axis-rank-argument).

## Exactly six reflected cubic labels are impossible

**Scope.** Real ordinary width-twenty DIRK14 with twelve dead stages, live literal forward origin, and all seven nonterminal pinned Lobatto clocks shared by dead stages (\(m=e=7\)). The actual reflected cubic cannot have exactly six numerical support labels, irrespective of the forward count, first receiver or diagonals. No new arithmetic.

The six actual reflected \(v_x\)'s are genuine eighth columns (\(v\mathcal P_5(Y)\)); each has a nonzero dead restriction by block total zero. The true forward fifth lies in their invariant six-dimensional dead annihilator \(V\) by \(5+8\). If \(f_5^+=4\), the true sixth is \(F_5^++CF_5^+\) by the \(j=5,r=2\) invariant guard. It then lies in \(V\), and its first clock enlargement fills invariant \(V\) in the true seventh, violating the \(j=6,r=3\) guard. Hence \(f_5^+=3\) by the tight pure dimensions and strict growth. The tracked support bound leaves \(k_+\le3\); the audited cyclic three-support argument excludes \(k_+=3\) at this rank. It remains to check the local forward one- and two-axis ingress, including dead numerical zero.

**The leading physical forward seeds.** The second actual clock \(u=c_2\) is nonzero: if \(c_2=0\), the first two actual word rows agree on every word by lower triangularity, \(A\mathbf1=c\), and the shared zero clock. The unique unit is the literal terminal, so \(u\) is proper; the true degree-two condition gives \(a_{22}=u/2\) and \(d_2=u^3/6\ne0\). The third actual clock \(v_0=c_3\) is proper and distinct from \(u\). If it were zero, \(Ac=c^2/2\) would kill the only proper earlier tap, again giving literal-zero word equality. If it were \(u\), the two \(u\)-rows have the same pooled taps at \(0,u\), by the exact first two scalar moments, so the causal clock partition on three rows makes their complete word rows equal. This contradicts full \(E_{11}^+\). These arguments do not assume either row weighted.

**Two forward labels.** Causally concentrate each cubic block at its earliest nonzero site by word similarity, carrying its seed. The two actual coordinate lifts are genuine fourths from \(d,Cd\). Choose the first two distinct proper **seeded non-axis** labels \(x,y\) (a repeat of an axis clock can qualify), at their first such physical sites. There are at least four available proper labels outside the axis clocks. Through \(y\) the scalar inputs of \(p=X(X-x)(X-y)\) and \(Xp\) vanish except at the two actual axes, where they are matched by genuine fourth lifts. The compensated fifths therefore read \(Jp,J(Xp)\) at the two non-axis sites with their actual nonzero seed factors. Their determinant is \(-x^3y^3(y-x)^3/120\). Together with the two axis lifts this forces fifth rank four, impossible. Any number of old numerical-zero sites is harmless in this test.

**One forward label.** Concentrate \(d\) at the actual first proper head \(u\), using a clock-commuting causal shear, so \(d=d_u e_u\) in the carried word. Normalize each surviving nonzero seed by diagonal similarity; the first three actual seeds are unchanged. Put \(Z=Ae_u\); its head read is \(Z_u=a_{22}=u/2\). The actual second proper row \(v_0\) has
\[
           Z_{v_0}=-v_0^3/[6u(u-v_0)]\ne0
\]
from the true degree-one and degree-two moments at \(0,u,v_0\), with \(d_{v_0}=0\). The fourth is \(\langle d,Z\rangle\). If \(CZ\) belonged to it, \((C-v_0)Z\in\mathbb R d\); the first seeded non-axis proper label \(x\ne v_0\) would be fourth-clean with zero head tap. The marked degree-three \(X(X-v_0)(X-x)\) through that exact row would have zero image and nonzero primitive, impossible. Thus the fifth is \(\langle d,Z,CZ\rangle\).

These are exactly the real small flags in the typed transfer of §§15.25/16.10. At non-axis sites \(\Delta X^3=\alpha Z\), \(\Delta X^4=L(C)Z\) and \(A Z=T(C)Z\) with \(L,T\) affine; the first two proper rows give \(\alpha=u(u-v_0)(2u-v_0)/2\ne0\). In addition to the old seedless sites, any **nonliteral numerical-zero row** before the third distinct seeded non-axis proper label \(x\) has \(Z=0\), even if its forward seed is nonzero. If at most two nonzero scalar donor labels precede it, homogeneous positive moments one and two kill their pools: the receiver clock and its \(d\)-read are both zero. The degree-three discrepancy is then zero, hence \(Z=0\). If three such donor labels precede it, they are \(u,v_0,w\), with the head the unique seeded input at \(u\) (otherwise \(u\) would already be a seeded non-axis label). The marked \(X(X-v_0)(X-w)\) yields both \(\alpha Z\) and \(u(u-v_0)(u-w)Z\) at numerical zero. Their difference is nonzero times \(Z\) by the same old \(w\ne v_0/2\) guard. Thus all extra numerical-zero rows contribute no positive scalar mark or \(Z\)-input, and their degree-zero taps pool at literal clock zero. This does not claim that the numerical-zero row itself has zero seed or zero word rank.

The actual seeded \(v_0,w\) copies therefore give exactly the old typed pools, with the head kept separate even when a non-axis clock equals \(u\), and the actual first \(x\)-row retains its real current diagonal times \(Z_x\). The [existing 1260-role replay](dirk14-twelve-dead-leading-triple-replay.py) of §15.15/§16.10 (product \(27711\) at \(100279\), all proper roles included) applies without a new input, receiver, or weight premise. Thus one forward label is impossible as well, and zero was already excluded by \(d_2\ne0\).

## Exactly seven reflected cubic labels are impossible

**Result.** A real ordinary width-20 DIRK14 tableau with the live literal forward origin, the twelve-dead fully shared seven-label mask \(m=e=7\), and exactly seven reflected cubic support labels cannot exist. Use the existing scalar guards only. Combined with the independently proved exact-six exclusion, the same mask has at most five reflected cubic support labels. No receiver position or diagonal premise is used, and no unrestricted bound is asserted.

**Earn such a \(K\) from the actual seven reflected blocks.** Let \(\Pi:Z\to\mathbb R^\Lambda\) be the seven local pairings with the true reflected cubic \(v_x\), using only the dead coordinates \(Z\) and writing \(\Lambda=\{0\}\cup S\) in forward clocks. Each reflected block has total zero with exactly one live mate, hence if its block is nonzero its dead test is nonzero. The tests have disjoint supports, so \(V=\ker\Pi\) is a clock-invariant five-dimensional subspace of the twelve-dimensional dead space. The actual forward fifth satisfies the six true moment conditions \(\sum_x x^j\Pi(f)_x=0\) for \(0\le j\le5\) by the paid \(5+(3+j)\) pairings. Thus \(\Pi(F_5^+)\) is contained in the one-dimensional cofactor line, all of whose coordinates are nonzero for any nonzero vector.

If \(\dim F_5^+=4\), again \(F_6^+=F_5^++CF_5^+\). A zero image would force \(F_6^+=V\), forbidden by the degree-six invariant guard. Otherwise the cofactor and its clock multiple are independent over the seven distinct clocks, so the sixth image is exactly rank two. Consequently
\[
       K=F_5^+\cap V=F_6^+\cap V,\qquad \dim K=3,
       \qquad CK\subset F_6^+\cap V=K.
\]
The [shared three-axis argument](#a-shared-three-axis-rank-argument) applies in the forward orientation: the original seed is one on every proper label, and the only unit label is the terminal stage. No root value or choice of sole axis carrier was needed to obtain this invariant subspace.

**The lower fifth rank.** The tight flag bounds give \(3\le f_5^+\le4\). At rank three use the already-reviewed *forward* ingress in “Exactly six reflected cubic labels are impossible” of the tracked fully-shared support note. The tracked \(k_-\ge6\) bound gives \(k_+\le3\); \(d_2\ne0\) excludes zero. The rank-three one-axis typed \(1260/27711\) test (including numerical zero), the two genuine fourth axes and two-hull determinant, and the cyclic three-label first-clean \(840/90187\) test only use the earned \(f_5^+=3\) and the common live-origin seven-label mask. Their proof no longer uses the number of reflected labels once rank three is given. These exhaust the branch without using the pending full two-forward result or the rank-four argument above.

## Seven forward cubic labels force reflected fifth rank three

The tracked §19 rank-four analysis with seven forward cubic labels already earns a true three-dimensional \(Y\)-invariant \(K=F_5^-\cap W=F_6^-\cap W\) and \(F_6^-=F_5^-+YF_5^-\), in the **actual** reflected word, not only its dead restriction. Apply the same lemma in this orientation without assuming the reflected fifth or sixth is pointwise dead. The reflected seed is the reversed output vector \(b\), so there are exactly six distinct proper seeded labels. The proper set is unchanged by \(Y=1-C\), by the symmetry of the pinned Lobatto roots. The numerical unit may occur early and may be seeded. The shared argument allows it as one of the three nonzero interpolation labels, so this rank-four exclusion holds for either status of the literal forward origin. With a live origin, the rank-three §19 result gives exactly five reflected cubic labels. No analogous reflected-support or stage-position conclusion is claimed for the dead origin.

## Two forward cubic labels, with either literal origin

**Result.** Real ordinary width-twenty DIRK14 with twelve dead stages and all seven nonterminal Lobatto clocks fully shared (\(m=e=7\)) cannot have exactly two forward cubic support labels. The literal forward origin may be live or dead. This exploits only the actual forward word, the pinned inventory and its tight flag dimensions; no reflected rank, receiver position or diagonal condition is used.

### Two honest fourth axes and four untouched scalar labels

The six distinct proper clocks \(S\) all occur with original forward seed \(1\), and the unique unit is the literal terminal. The numerical-zero sites may repeat. On each of the two cubic support clocks concentrate its true cubic block at its first nonzero read by causal same-clock similarity \(T\). Because the two numerical block columns are obtained from \(d,Cd\), the resulting two coordinate inputs \(B_0\) lift genuine fourths. The word is carried with primitive \(A^\sharp=TAT^{-1}\), clock \(C\), seed \(g=T\mathbf1\), and true discrepancy \(\Delta p=A^\sharp p(C)g-(Jp)(C)g\). Only the two active clock blocks have changed seeds. There are therefore at least four distinct proper seeded passive labels (coordinates other than the two axes) before the unique terminal. This availability is independent of weighted sites and of the original literal-zero status.

Take the first two distinct proper seeded passive labels \(x,y\). The scalar inputs \(p=X(X-x)(X-y)\), \(Xp\) are supported only at the two axes through the actual first \(y\)-read, including any current marks and all original or carried numerical-zero seeds. Match their full inputs by real fourths. The two compensated fifths give \(gJp,gJ(Xp)\) on that cut. Their two seed-divided reads have determinant \(-x^3y^3(y-x)^3/120\ne0\). Thus \(f_5=4\) by the tight \(f_5\le4\) bound, and its passive restriction \(W\) is rank two. The invariant guard and \(f_6=5\) give \(F_6=F_5+CF_5\), so \(W+CW\) has rank three.

If \(W\) has a clock eigenline, lift it to a genuine fifth and subtract its two fourth-axis marks. Its lift is supported at one numerical clock. Together with \(B_0\) it gives a true invariant three-dimensional \(K\subset F_5\). This is exactly the [shared three-axis lemma](DIRK14-SEVEN-SHARED-BOTH-SIX.md#a-shared-three-axis-rank-argument), already with the original six proper seeds and no early seeded unit. There is no condition on the eigenclock and no new replay for this branch.

### The four-read bank without passive seed clearing

Otherwise let \(z\) span the kernel of the single clock exit \(W\to(W+CW)/W\). Then \(z,Cz\) are independent, so the passive fifth and sixth are \(z\mathcal P_1,z\mathcal P_2\). Take the first four distinct proper seeded passive labels \(R\), with first three \(T\). For \(U=T,R\), match the entire actual scalar input \(XP_U\) with the two genuine fourth axes through the actual final selected seed of the respective cut. The compensated columns are respectively a fifth and a sixth, with their true primitive reads. In particular on the fourth cut
\[
              z_i q(c_i)=g_i(J[XP_R])(c_i)
\]
on all passives for an actual quadratic-or-lower multiplier \(q\). The pinned nonzero \(J[XP_R](x)\), \(x\in R\), make \(q\ne0\) on \(R\), so \(z_i/g_i\) is constant among all seeded repeats within each proper label on the cut. A passive \(z_i\ne0\) with \(g_i=0\) or \(c_i=0\) forces a root of \(q\) outside \(R\). Call those distinct numerical roots exceptional clocks. In particular numerical zero can be exceptional **whether its seed vanishes or not**.

No exceptional clock gives the two actual anchored scalar fits of \(z,Cz\) through the entire fourth cut, and hence §18.42's no-raw test. One exceptional \(\tau\) gives the actual degree-four scalar fit of \(h=(C-\tau)z\) through that cut; its true fifth is obtained with the full hidden inputs restored. Both the \(XP_R\) and scalar \(h\) compensated sixth multipliers are divisible by \(X-\tau\), since each has zero read at an actual site with \(z_i\ne0\) there, including at a seeded numerical-zero site. Their ratios divided by \(h\) are affine on \(R\); the earlier \(XP_T\) fifth has affine ratio divided by \(z\) on \(T\). This is exactly the checked §18.42 one-clock reciprocal system and final affine test. Two exceptional clocks give the old mod-\(5\) quadratic coefficient obstruction, unchanged if one is zero since their masked factor is still monic quadratic. Three distinct exceptional clocks are impossible by the degree of \(q\).

The old all-proper no-/one-raw arithmetic is unchanged. The sole role enlargement is \(\tau=0\) in the already implemented determinant, with all 60 roles at \(100279\) giving \([51856,19407,28638,89111,67743]\) (fixed hull rows, minors, two affine conditions). Run `python -B dirk14-rank-two-passive-zero-replay.py dirk14-six-proper-current-repeat-replay.py` from this directory to check those 60 cases with the existing supplier. The exact §13 split-place nonvanishing lift applies to the expanded, still fixed-clock role family. No independent replay of the older source algebra is added.

## Forward support exclusions for either origin status

**Scope-only result.** Keep the real ordinary width-twenty, twelve-dead, fully shared \(m=e=7\) DIRK14 mask. The already tracked exclusions of \(k_+=3,4,5\) and of \((k_+,k_-)=(6,6)\) do not require the literal forward origin to be live. No exact reflected-support bound or remaining rank-three/late-receiver statement is widened. There is no new arithmetic, replay, or unrestricted stage-count claim.

**Common facts, independent of literal \(b_1\).** Section 15.1 gives the pinned eight live Lobatto clocks with one live mate per numerical label and the unique physical unit as the literal terminal; the dead labels are exactly \(\{0\}\cup S\). From \(z=12\), §1/§13 gives \(F_6^+\subset Z\) and the tight \(f_6^\pm=5,f_7^\pm=7\) for both origin statuses. Do **not** infer \(F_7^+\subset Z\) in the dead-origin case. Every actual reflected seventh still has total zero on the seven blocks and zero at the reflected literal origin by the terminal read and seven moments. All forward word suppliers start with the original \(g=\mathbf1\), in particular \(g_1=1,\ c_1=0,\ A_{11}=0,\ d_1=0\), even if \(b_1=0\). There is no seeded or unseeded unit before the terminal. Only the designated earlier same-clock raw rows have their seeds changed in each local causal word comparison; all prescribed proper seeded inputs come from actual rows with the original forward seed \(1\). No weighted seed \(b_i\) is used in these forward arithmetic suppliers.

**Three and four forward labels.** For three and \(f_5^+=4\), the actual invariant paid fifth \(K=d\mathcal P_2(C)\) gives the tracked shared three-axis obstruction, whose six proper seed premise is purely forward here. At \(f_5^+=3\), the actual fourth/fifth are \(d\mathcal P_1,d\mathcal P_2\), independent of weights. A proper cubic-silent row exists since \(S\) has six labels and only three carry cubes. At its first such read the old degree-four anchored hull forces at least four distinct proper labels through that row, so all three earlier active labels are proper and numerical zero is globally cubic-silent. The local earliest-zero/equal-repeat folds use only full \(E_{11}^+\) and the original literal seed. For a first unequal tied repeat, pad the earlier proper labels to a triple \(U\). The genuine fifth discrepancy of \(XP_U\) then reads zero at the seedless tied row but nonzero at its original seeded mate, by the §18.42 triple primitive units. This is incompatible with \(d\mathcal P_2\) on one clock with both cubes nonzero. The degree-four scalar cardinal at the first clean row and the genuine \(Ad,A Cd\) reproduce 840/\(90187\). The row does not have to be weighted. At four labels, the clock-invariance proof and degree comparison earn the same cyclic fourth and fifth. For nonuniform cubes the pure sixth is \(d\mathcal P_3+\mathbb R d^{\odot2}\), so the first proper silent row is sixth-clean from its real zero cube, whether weighted or not. The same anchored hull forces all four proper active labels earlier and global numerical-zero silence. The tied folds, actual degree-four old cardinals, both marked reads, and true current-diagonal cancellation in §§15.23/16.8 use precisely \(0,u,v,w,x,y\) with preserved forward seeds. The 720/\(64359\) proper roles are the same. Uniform cubes use the common scalar head below.

**Five forward labels.** Its only reverse structural input is the actual block-zero-total annihilator \(W\) of the five \(d_x\)'s. Dead restriction identifies it with the seven-dimensional local annihilator regardless of which zero-clock row is live; the unique live mate is minus the dead sum. The entire forward fifth is dead because \(F_5^+\subset F_6^+\), so a nonlocal fifth outside \(D_0=d\mathcal P_4\) defines the same nonzero one-clock functional on \(W\) using the actual \((C-\theta)f\) relation. Its invariant six-dimensional kernel contains \(F_6^-+YF_6^-\) by the paid \(5+6,5+7\) pairings, the same impossible invariant enlargement. Thus the actual cyclic fourth and fifth are funded without using any forward pointwise seventh silence at weighted rows. For the nonuniform branch, the \(1/2\)-varying-label exclusion uses just invariant square lines in the true seventh; with three or more varying labels the actual seventh is the stated \(d\mathcal P_4+d^{\odot2}\mathcal P_1\). Consequently a cubic-silent row is **actually** seventh-clean regardless of its weight. The first new silent \(y\) would require six proper labels, giving global numerical-zero silence and the exact preceding five active seeds. The unmasked case with \(y\) immediately following them uses its strictly local actual scalar/adjoint moments (1197); if instead the next row is the tied raw, the full \(Q_j(\tau)=0\) match removes the actual diagonal term. Both \(A\)-side first-five primitive suppliers and the 3600/28671 tied comparison use forward \(g=1\) on those exact proper seeds and a zero carried raw seed independent of \(b_1\). The excised monomial mismatch is nonzero on an actual proper raw and zero on every numerical zero; no reverse chronology is imported.

**The common uniform scalar head and the exact both-six case.** With the real cyclic fourth/fifth and the original rooted \(d^{\odot2}=d h(C)\), \(\deg h\le3\), the first-clean/tied tests in the tracked uniform forward head need only the literal seed \(g_1=1\), the actual proper nodes and the earliest same-clock fold. Any first proper silent read is tested by its exact cleanliness and true row gives the same short/840/720 roles. At a numerical-zero deviation, subtract literal row one, with \(d_1=0\); if two equal active numerical-zero copies are present, the same simultaneous shear uses their **original** row difference to make the second copy silent and seedless. With \(b_1=0\) and \((k_+,k_-)=(6,6)\), a common numerical-zero double contains the dead literal zero and one other dead zero, so there is at most one original cube-active zero besides the literal one (which is itself silent); the unique live zero is cubic-silent. A reverse-exclusive zero singleton is just the dead literal zero. A forward-exclusive zero singleton with \(b_1=0\) cannot be active. Thus the same zero-copy guards suffice; in the \(k_+=4,5\) uniform heads the existing first-interposer induction already handles any later multiplicity with no numerical-zero census beyond the local preceding active raw. For the final marked fifth and the monomial removals the genuine \(Xh(C)g\) remains zero on numerical zero, and a nonzero proper weighted row gives an original silent cube for the monomial contradiction. None of these computations uses the original literal-zero weight.

For both-six, the actual mixed linear and square block tests give exactly five common dead doubles and two exclusive singletons and uniformity on nonzero cubes; they use the invariant local paired-clock budget and actual reflected block totals, not a nonzero individual weighted reflected read or a live literal forward origin. The six actual reflected eighth block tests annihilate \(F_5^+\) and have dead kernel \(D_0\); here \(F_5^+\) is dead from the **sixth**. The clock advance and exact invariant-enlargement guard give \(F_6^+\cap D_0=d\mathcal P_3\), thus the true cyclic fourth/fifth and original cubic \(h\). All existing 120/120/360 zero-role and 720 marked-fifth receipts are identical. This proof uses \(F_7^+\) only as a genuine grade for already-paid clock advances and never as a space all of whose weighted reads are zero.

The earlier exact reflected counts, reverse proper-seed chronology, and all conclusions at a specified weighted receiver retain their existing origin hypotheses.

## The low reflected supports in the fully shared live-origin chart

**Result/scope.** Keep the real ordinary width-20, twelve-dead, fully shared \(m=e=7\) DIRK14 mask and the **live literal forward origin**. Then the only remaining necessary pairs of cubic support counts \((k_+,k_-)\) are
\[
                 (1,1),\quad (1,5),\quad (6,5),\quad(7,5).
\]
No pair is asserted feasible. A reflected five-support has true fifth rank three, and a reflected one-support has rank four, in this exact mask. No dead-origin, other receiver, or unrestricted stage claim is made.

### Reflected two-support: the same true four-seed argument

Use exactly the tracked two-forward proof in the reflected word \((N,Y,g_-)\), with \(g_-\) the reversed weight seed. The two actual cubic block columns from \(v,Yv\) are genuine fourths. Causal same-clock concentration can be made even when one of their original reads is live: only transported word flags and valid primitive discrepancies are used afterward, not rooted products. At most two numerical blocks change their seeds, so at least four of the six originally seeded proper labels are untouched. The sole nonzero seed at reflected numerical unit is original \(b_1\), at the very last reflected row. Earlier copies of that unit stay seed-zero under the causal same-clock change. Thus every actual selected read of the four-seed cut is proper; the proper root set is \(1-S=S\). The literal reflected zero is the unique original terminal clock, with zero read for all reflected pures. No earlier unit row is dropped.

The same two-hull rank gives \(f_5^-=4\); the passive eigenline case yields the same genuine three invariant fifth axes and is excluded by the old shared proof. Otherwise the passive fifth/sixth are \(z\mathcal P_1,z\mathcal P_2\). On the whole leading cut through the fourth seeded proper label, the compensated \(XP_R\) sixth has actual read \(g_- J(XP_R)\). Its quadratic multiplier is nonzero on the four seeded labels, so it gives the same seed-divided equality at every actual proper seeded repeat. Every active unseeded site forces a root; this includes a reflected **numerical unit** before its actual seed. The cut then has the same no-exception, one-exception affine, and two-exception mod-\(5\) tests. The latter only needs a monic quadratic mask and the proper measured set, unchanged by a root at \(1\). A numerical-zero anomaly cannot occur, since that literal reflected origin is unique and all pures vanish there. For a sole exceptional unit, the genuine \(h=(Y-1)z\) fit matches all actual raw inputs, including any unit copy and the current, so both compensated sixth multipliers are divisible by \(Y-1\), as required by the old algebra. This is the only new fixed-clock role: \(\tau=1\) in the tracked §18.42 one-clock loop, not a new determinant.

Its exact results at split \(1237\) and \(100279\) are 60 roles with \([1077,713,58,308,1115]\) and \([51856,19407,57096,88296,39039]\), respectively, in the existing fixed-hull, signed-minor and affine-coefficient order. The associated companion extracts only the pinned shared function and changes that tuple domain. The split-place units lift by §13, with the unit clock rational and all actual role differences nonzero. All old claims about the forward numerical-zero role remain unchanged.

### Other low supports and the cyclic reflected five

Zero reflected support is impossible: at the first nonzero seeded reflected clock \(r\), the true \(D(2)\) identities with only the literal origin earlier give \(N_{rr}=r/2\); hence \(v_r=r^3g_r/6\ne0\). The width-twenty leading two-clock lemma gives this actual seed (physical 19). The receiver-free §18.17 five-support minimum applies whenever \(f_5^-\le3\) under the current live-origin mask, with actual proper seeded physical 19/18 and the advertised seed-zero unit roles. Thus at \(k_-=1\) the fifth must have rank four.

If \(k_-=3\) and \(f_5^-=4\), the true \(v\mathcal P_2\) is a clock-invariant rank-three fifth and the shared three-axis proof applies. The remaining rank three is impossible by the receiver-free minimum. If \(k_-=4\), the invariant four-dimensional space \(D_0=v\mathcal P_3\) lies in the sixth. A rank-four fifth would either equal \(D_0\) (forbidden invariant fifth), or give \(F_6^-=D_0+\mathbb R f\) for a true fifth \(f\notin D_0\). Since \(Yf\in F_6^-\) that sixth is invariant, again forbidden. So the fifth rank is three by its actual cubic powers, and the minimum excludes it. These are only word steps, with no reflected rooted square.

If \(k_-=5\), the mirrored one-clock-functional argument forces \(f_5^-=3\). Put \(D_0=v\mathcal P_4=\bigoplus_x\mathbb R v_x\); all its five block columns are genuine reflected sevenths. Since the sixth cannot be invariant, \(F_6^-\cap D_0=v\mathcal P_3\). Any fifth in \(D_0\) has a multiplier of degree at most two, because its advance must still be cubic on the five distinct labels. Otherwise take a genuine \(f\in F_5^-\setminus D_0\). Then \(F_6^-=v\mathcal P_3+\mathbb R f\), and \((Y-\theta)f\in v\mathcal P_3\) for a real scalar \(\theta\). Let \(W\) be the forward dead-coordinate annihilator of the five actual dead \(v_x\)-tests. Each test is nonzero by block-total zero and its unique live mate, so \(W\) is invariant of dimension seven. True \(F_6^+\) is dead and lies in \(W\) by its five paid mixed moments. Since the literal dead restriction is injective on all of \(F_7^-\), \(f|_Z\) is not in the span of the five \(v_x|_Z\); thus \(f\) acts as a nonzero functional on \(W\). The clock equation makes that functional act only at \(\theta\) (using the same physical clock label in either orientation). Its six-dimensional invariant kernel contains \(F_6^++CF_6^+\) by genuine \(6+5,7+5\) pairings. The old grade-six cap forces equality and forbids that invariant enlargement. This proves rank three; in particular the old actual five-clock band follows, without assuming the first proper weighted row's position.

### Final census

For exact \(m=e=7\) and live literal forward origin, the old actual second proper cube excludes \(k_+=0\); the tracked forward scope exclusions remove \(2,3,4,5\). The already independently audited exact-six and exact-seven opposite exclusions remove \(k_-=6,7\) in this same mask. The new arguments above remove \(0,2,3,4\) in reflection, so only \(k_-=1,5\) remain. At \(k_+=6\) the tracked seven-shared six-forward argument already forces \(f_5^-=3\); at \(k_+=7\) the tracked mirrored three-axis obstruction does the same. The live-origin receiver-free minimum then forces \(k_-=5\) in both. This leaves exactly the four necessary pairs stated at the top. Nothing in this census uses the pending dead-origin scope transfers.

Replay the unit exception with `python -B dirk14-rank-two-passive-unit-replay.py dirk14-six-proper-current-repeat-replay.py` in this directory.

## Five reflected cubic labels: paying the old terminal tests

**Result/scope.** In the real ordinary width-20, twelve-dead, fully shared \(m=e=7\) mask with live literal forward origin, \(k_-=5\) is impossible. This transfers the existing §18.59 *reverse-five first-raw / no-raw* proof after explicitly earning its actual reflected prefix, not its former six-forward or no-dead-endpoint hypotheses. No new arithmetic. Together with the separate audited support census, the only remaining necessary pair in this exact mask is \((k_+,k_-)=(1,1)\). No feasibility or unrestricted width conclusion is made.

### True bands; actual first five seed rows

By the live-origin five-support lemma, \(f_5^-=3\). Equivalently for this application one may assume just the true rank-three fifth and five actual support labels. Thus the genuine clock powers and tight ranks give
\[
 F_4^-=v\mathcal P_1(Y),\qquad F_5^-=v\mathcal P_2(Y),\qquad
 F_6^-=v\mathcal P_3(Y)+\mathbb Rw .
\]
Nothing is assumed about the forward support or the mixed cofactor of \(w\). Use the actual reflected primitive \(N\), seed \(g=b\) in reverse order, and \(\Delta p=Np(Y)g-(Jp)(Y)g\). The literal reflected zero (original terminal) is a nonzero seed with \(v=0\) and is the unique physical numerical zero. The six proper clocks are the same pinned set \(S\); they each have one seeded occurrence. The only seeded unit is remote, the last actual row in reverse. Thus a numerical-unit copy before the proper probes is seed-zero. Physical 19 and 18 give the original distinct proper seeded inputs.

Before a first raw, the first silent proper seed among the first five would be fifth-clean. The existing anchored short, three-predecessor \(840/90187\), and four-predecessor \(720/64359\) tests used in §18.44 apply: only literal zero and the actual proper seeds occur, and the real fourth/fifth profiles are cyclic. A first raw before five proper seeds cannot be silent: the genuine scalar moments through input degree four at that clean seed-zero row kill each of its at most five preceding individual seeded taps, leaving a zero word row. A raw with fewer than two proper seeded predecessors is already excluded by actual physical 19/18 (or the short moment argument).

If a first active raw \(\tau\) follows exactly two proper seeds \(u,s\), there is no other raw before the third proper seed. To see this it suffices to inspect the very next row if it is another raw. If it is silent, its scalar moments kill the earlier three seeded taps, and its true \(Nv=0\) kills the sole remaining earlier active raw tap. If it is active at another clock, both active raws have the true ratio \(\Delta(Y^3)/v=u+s\) by their scalar positive moments on only \(u,s\); this affine ratio would be constant against its first seed value \(3u/2\) and the pinned \(s\ne u/2\) guard. If it is active at the same clock as the first raw, subtract \(v_{\rm second}/v_{\rm first}\) times the first raw from the second using a causal clock-commuting similarity. Both original raw seeds were zero, so the second remains seed-zero and is now truly fourth/fifth-clean, since the transported cube vanishes there. Its real scalar taps into the same three seeded inputs vanish, and its actual transported \(Nv\) kills the first raw tap, again a zero word row. Thus the next row is the third distinct proper seed; the marked degree-four anchored hull has zero input through it and checked nonzero primitive there, so its cube is active too. The true §18.23 after-two tied or distinct comparison now matches its entire actual crop, with the one first raw masked by \(Y-\tau\).

For a first raw after three or four seeded proper rows, the corresponding §18.23 checks use exactly that first current row. Their own raw diagonals cancel as already paid; there is no future raw premise. With proper \(\tau\) use the old tied/distinct records; with \(\tau=1\) use the previously tracked physical-thirteen **unit-only** companion, whose after-two/three/four formulas use just the actual cyclic reads above. Thus every first raw before the fifth proper seed is excluded. The first five actual proper seeded rows are contiguous after literal zero (physical 19 through 15), and their five proper clocks \(I\) are active. This has already spent all five support labels, so the sixth seeded proper \(r\) is omitted and every reflected numerical-unit read of \(v\) is zero. In particular the first forward weighted proper row is \(r\); the claim about its omitted read does not need its physical index.

### Transfer of the old terminal alternatives

Normalize the cube by its first nonzero seed-divided value \(c=u^3/6\). Write \(h_i=v_i/(c g_i)\) at the five seeds \(i\in I\), and \(H\) at the fifth. All arguments use the **next actual row** after these five, not a substituted row or an assumed absence of later numerical-unit copies. It is either a raw or the omitted **proper** seeded \(r\), since the only other nonzero seed is the literal forward origin at the end.

*If the next raw is silent*, the real moments of degrees zero through four leave a scalar tap cofactor on the only six previous rows, the seeds \(0,I\). It is nonzero or all actual old taps would vanish. Fit \(p\) to the anchored scalar cube values \(0,h_i\) in degree at most five. The true \(Nv=N(Yv)=0\) at this raw kill the two top coefficients via that cofactor: first \([Y^5]p\), then \([Y^4]p\). On the five matching actual seeds the true fourth \(N(v/c)-\Delta p\) gives \(Jp/p\) affine. Thus \(Jp=(A+BY)p\) identically, by degree at most four and five nodes. A nonzero anchored \(p\) satisfying this has \(A=0\) by its lowest degree and exactly one monomial \(p=\alpha Y^m\), \(m=1,2,3\), by coefficients. This applies equally to a silent unit raw; the row has seed zero and no current cube input, and the argument never requires its clock to be proper.

The same monomial veto disposes of each exactly excised old prefix parameter: the recovered nonzero monomial \(p=\alpha Y^m\) matches the actual first four proper seeded cubes through those rows (five in the silent-raw proof). The true fourth \(N(v/c)-\Delta p\) and fifth \(N(Yv/c)-\Delta(Yp)\), divided by \(v/c\) there, determine their global cyclic ratios as \(Y/(m+1)\) and \(Y^2/(m+2)\). Thus \(u=p(Y)g-v/c\) has \(Nu=Yu/(m+1)\) and \(N(Yu)=Y^2u/(m+2)\) globally. It is nonzero at the actual omitted seeded proper \(r\); its first nonzero site cannot be numerical zero because the unique such site is literal reflected zero. The two triangular diagonal equations there are incompatible, even if that first site were a numerical-unit read. No recovered fifth value is required at an excised parameter.

*For the remaining two terminal alternatives*, for any \(Q\in\mathcal P_2\) form the true anchored degree-five fit \(p_Q\) of \(Q(i)h_i\) on \(0,I\), and the true sixth \(U_Q=N(Qv/c)-\Delta p_Q\). On each of the five earlier seeds its exact seed-divided read is \(Jp_Q\). Let \(L_Q\) be \(H\) times the fourth interpolation coefficient of those five ratios \(Jp_Q(i)/h_i\). It is a common scalar times the actual \(w\)-coefficient of \(U_Q\), from the true \(v\mathcal P_3+w\) basis. No nonzero property of the common scalar or of any weighted \(w\)-read is needed.

* At an active next raw, its clock \(\tau\in I\) is tied, since \(I\) already exhausts the support. For \(Q_j=(Y-\tau)Y^j\), \(j=0,1\), the actual inputs of the sixth agree through the raw, including that current masked zero, and \(U_{Q_j}=0\) there. Comparing its actual raw and prior seeded reads at the same \(\tau\) cancels the cyclic polynomial. Thus \(Jp_{Q_j}(\tau)\) and \(L_{Q_j}\) are common scalar multiples of the same vector of two \(w\)-coefficients, giving exactly the old padded \((2,3)\) determinant. There is no division by a raw diagonal, mixed cofactor or contrast, and no second raw is used.
* At the next seeded proper \(r\), take \(Q_j=Y^j,\ j=0,1,2\). Here \(v(r)=0\) and no raw intervenes. The seed-divided \(U_{Q_j}\) at that actual row is \(Jp_{Q_j}(r)-N_{rr}p_{Q_j}(r)\), a common scalar times its \(w\)-coefficient. Taking the determinant with the row \(L\) and the fit row \(p_{Q_j}(r)\) removes the true diagonal, giving exactly the old padded \((2,4)\) comparison. This works whether or not \(N_{rr}\), \(w(r)\) or any old forward moment pool is nonzero.

The normalized first-four solver, the dense fifth \(s(H)\) and its monic parameter deflation are the old actual scalar and \(Nv,N(Yv)\) comparisons on consecutive proper seeded rows with literal zero and no earlier raw. They use only the true cyclic fourth/fifth bands and their first proper value \(u^3/6\), not any forward square, dead-endpoint prohibition, or \(k_+=6\). The unchanged \((2,3)\) and \((2,4)\) padded Sylvester units against \(s(H)\) have counts \([3600,720]\) and products \([28671,41868]\) at \(100931\), in the pinned degree-six residual algebra; the exact monomial-deflation products are \(13439,37925\). These are the [existing shared replay](dirk14-six-proper-current-repeat-replay.py) checks with `--six-proper-reverse-five-ingress`. The [pinned physical-thirteen unit-only replay](dirk14-seven-shared-rank-three-physical-thirteen-replay.py) supplies the earlier \(120/23386\), \(20/83001\), and \(360/[95178,68765,46387]\) roles; nothing new is checked modulo the prime.

This excludes the entire five-reflected-support live-origin chart independently of \(k_+\) or the old weighted receiver position. There is no mirrored continuation at a dead literal forward origin, where the actual seeded proper order or location of the unit seed could differ.

## Three forward cubic labels: the cyclic case and the noncyclic residual

The remainder records the earlier split proof, including its exact nonuniform replay. The three-forward exclusion above now supersedes the residual restrictions in this exact mask.

**Scope.** Real ordinary width-twenty DIRK14, twelve dead rows, live literal forward origin, all seven nonterminal Lobatto labels shared by dead rows (\(m=e=7\)), exactly three actual forward cubic labels. The forward fifth has rank four, its fourth is cyclic, and the residual inventories below are necessary only. The nonuniform case is eliminated in the next section; the uniform case remains open. No new arithmetic is used.

Let \(D\) be the three forward active clocks, \(R\) the reflected active clocks (both in forward coordinates), \(D_0=\bigoplus_{x\in D}\mathbb R d_x=d\mathcal P_2(C)\), and \(Z\) the dead coordinates. The true fourth has rank two and equals \(d\mathcal P_1(C)\). Indeed rank three with fifth rank three violates the §3 invariant-enlargement guard. If both ranks are three and four respectively, a rank-three fourth in \(D_0\) is invariant, and one having \(f\notin D_0\) makes \(F_5^+=D_0+\mathbb R f\) invariant since \(Cf\in F_5^+\). Both alternatives violate the §3 guards (\(j=4,r=2\) or \(j=5,r=2\), gain one). Rank two is paid by the two distinct clock advances \(d,Cd\).

**Cyclic fifth is impossible.** If \(f_5^+=3\), it is \(d\mathcal P_2\). The first proper cubic-silent row is fifth-clean. It must see at least four distinct proper labels through its own cut, else the anchored hull of the proper labels seen has degree at most four and zero true marked input through current but nonzero primitive. Thus it is a new proper clock \(y\) after all three distinct proper active clocks, and the whole numerical-zero block is cubic-silent. An earliest numerical-zero extra or equal proper repeat is seedless fifth-clean after subtracting its earlier original same-clock mate; the actual moments through degree four kill every earlier seeded tap. An unequal proper repeat becomes the first active seedless tied raw, with at most three earlier proper seeds and the actual cyclic fourth/fifth; the already-paid §18.23 tied guards exclude it. Consequently the three actual seeded proper rows \(r,s,w\) immediately follow the literal origin, and \(y\) follows them. Its actual degree-four primitive on the five seeded inputs \(0,r,s,w,y\) fixes the cardinal taps. The genuine \(Ad=A Cd=0\) at \(y\), with \(d_y=0\), recover the two later nonzero cubes from the first \(d_r=r^3/6\) using the two nonzero old taps. This is exactly the all-proper subset of the §15.10 first-clean 840-role test, product \(90187\). No current diagonal or reflected ingress is inferred separately.

**The actual noncyclic quotient.** Therefore \(F_5^+=D_0+\mathbb R f\) for some \(f\) outside \(D_0\); the one-gain \(j=5,r=2\) guard gives \(F_6^+=D_0+f\mathcal P_1(C)\). In the clock-invariant quotient \(Z/D_0\), \([f]\) must have at least four clock components. At one or two components its clock hull already makes \(F_6^+\) invariant; at three, \(F_6^++CF_6^+\) gives a forbidden invariant enlargement inside \(F_7^+\) (\(j=6,r=3\)). The old six-reflected-label part of the tracked support argument is independent of \(k_+\): six reflected components make the true fifth lie in an invariant dead annihilator of dimension six; rank four then makes the sixth and its advance fill that annihilator, forbidden. Thus \(k_-=6\) is impossible here even in the uniform case. We do not exclude the remaining uniform inventories.

**If the original cubes are nonuniform, all three blocks vary.** Write \([d^{\odot2}]=(\alpha+\beta C)[f]\) in \(Z/D_0\), using the genuine sixth. A nonzero left side has support among at most three labels, while \([f]\) has support at least four. Thus \(\beta\ne0\), every one of \(D\) is nonuniform, and \([f]\) has exactly four components, at \(D\) and one \(\theta\notin D\), where \(\theta=-\alpha/\beta\). In original coordinates \(f_x\) is in \(\operatorname{span}(d_x,d_x^{\odot2})\) on \(D\), and \(f\) is zero elsewhere off \(\theta\). All cubic-silent sites off \(\theta\) are consequently **sixth-clean**.

The reflected block-zero-total annihilator of the six local columns \(d_x,d_x^{\odot2}\), \(x\in D\), has dimension six by dead-coordinate restriction (the unique live coordinate is minus the dead sum). It contains \(F_5^-\) by the three paid square moments and the linear moments. If \(f_5^-=4\), then \(F_6^-=F_5^-+YF_5^-\) lies there, and its first clock enlargement fills that invariant six-space in \(F_7^-\), impossible. Therefore \(f_5^-=3\); the receiver-free §18.17 minimum, including actual proper seeded rows 19/18 and the typed unit role, gives \(k_-\ge5\). We already excluded six. Seven would make all three nonuniform labels common and cost six extra dead sites beyond one per label: a common nonuniform label needs a third dead site, since on a double the two independent local linear and square tests would kill the entire reflected block. Hence **\(k_-=5\)**.

There are just five extras. If \(c=|D\cap R|\), then \(1\le c\le2\): each common nonuniform clock costs two extras and each forward-exclusive nonuniform clock costs one. The five true components \(v_x\) span \(v\mathcal P_4(Y)\) in \(F_7^-\); their dead annihilator has dimension seven, contains the six original \(d_x,d_x^{\odot2}\) lines, and contains \(f\) by paid pairing. Its one-dimensional local spare must therefore be at \(\theta\).
* If \(c=2\), the common clocks are triples, the forward-exclusive clock a double, and every other block a singleton. The spare is exactly the singleton clock outside \(D\cup R\).
* If \(c=1\), the common clock minimally is a triple and the two forward-exclusive clocks doubles; there is one further extra. Since \(\theta\notin D\), it must be spent on a reverse-exclusive clock, making that unique double \(\theta\); the other reverse-exclusive blocks are singletons.

Finally, at the first proper cubic-silent row off \(\theta\), true sixth cleanliness forces at least five distinct proper labels through that row by the degree-at-most-five anchored hull. The only possible earlier proper labels are \(D,\theta\), so all four are proper and already seen, and all numerical-zero sites are cubic-silent. In particular \(\theta\) is the first proper silent label. At the first such off-\(\theta\) row the six-node degree-five cardinal taps to each old \(D\) label are nonzero; the paid \(A C^j d=0\), \(j=0,1,2\), kill each of its three cubic pools. Since every earlier proper occurrence at \(D\) is nonzero and has nonzero total scalar tap, each of the three \(D\) fibres already has two unequal nonzero old values. These are actual chronology restrictions, not by themselves an exclusion of either residual.

## A scalar bank excludes nonuniform cubes

**Scope.** Real ordinary width-twenty DIRK14, twelve dead rows, a live literal forward origin, and all seven nonterminal pinned Lobatto labels shared by dead rows (\(m=e=7\)). If there are exactly three actual forward cubic labels, all nonzero forward cube values in each fibre must agree. This does not exclude the uniform branch or require a hypothesis on reflected support, diagonals or the first proper weighted row.

### The paid scalar bank

Use the three-forward structure above up to its nonuniform quotient and first off-\(\theta\) observation; the opposite-support census is not needed. In detail \(D_0=\bigoplus_{x\in D}\mathbb R d_x=d\mathcal P_2(C)\) on the three active labels \(D\), \(F_5^+=D_0+\mathbb Rf\), and \(F_6^+=D_0+f\mathcal P_1(C)\). Since the clock quotient of \(f\) has at least four components, a nonzero rooted \([d^{\odot2}]=(\alpha+\beta C)[f]\) forces all three \(d_x^{\odot2}\notin\mathbb R d_x\) and one extra \(\theta=-\alpha/\beta\notin D\). At each \(x\in D\), \(f_x\) is an original linear combination \(a_x d_x+b_x d_x^{\odot2}\) with \(b_x\ne0\); outside \(D\cup\{\theta\}\), \(f\) vanishes. All cubic-silent sites off \(\theta\) are sixth-clean.

Let \(y\) be the first proper cubic-silent site off \(\theta\). Its true sixth cleanliness forces at least five proper labels through it by the nonzero pinned anchored hull integrals. Thus all four labels \(T=D\cup\{\theta\}\) are proper and precede \(y\), and there is no other proper label on the strict cut; all numerical-zero sites have \(d=f=0\). At \(y\) the actual degree-five scalar moments give the nonzero pooled taps \(\omega_t=(J L_t^{0,T,y})(y)\), \(t\in T\). Its genuine \(A C^j d=0\), \(j=0,1,2\), separate the three actual old \(D\)-pools. Their scalar sums \(\omega_x\ne0\) and individually nonzero old cubes force at least two unequal nonzero actual values on each \(x\in D\).

Set \(K=XP_T\). Its genuine sixth discrepancy \(\Delta K\) reads \(-JK\) throughout the strict cut, including all copies, because the input is zero there. All \((JK)(t)\) for \(t\in T\) are nonzero. On a strict \(D\)-block every sixth read is a quadratic in the original cube with zero constant term, so a nonzero fixed value of \(-JK\) permits **at most two** original cube levels there. There are therefore exactly two distinct old nonzero values \(d_{1,x},d_{2,x}\) on each \(D\)-block. At \(\theta\), \(\Delta K\) is one constant times \(f\); consequently every strict \(\theta\)-read of \(f\) is the same nonzero number.

Subtract from \(f\) its actual \(D_0\) coefficients \(a_x+b_x(d_{1,x}+d_{2,x})\) on the three \(d_x\)'s. The result \(h\) is a genuine **fifth**, scalar on each strict clock, with value \(-b_xd_{1,x}d_{2,x}\ne0\) on \(D\), the same \(f\)-read at \(\theta\), and zero at numerical zero. The entire sixth is \(D_0+h\mathcal P_1(C)\). Its actual scalar-strict profiles are precisely \(h\mathcal P_1(C)\) on the cut: a \(D_0\) term would otherwise give a nonzero contrast between the two true old values on some \(D\)-label. Therefore
\[
                h(t)L(t)=-(JK)(t)\quad(t\in T)
\]
for one affine \(L(X)=A+BX\), coming from the true \(\Delta K\). In particular \(L(t)\ne0\) at all four labels.

Let \(p\) interpolate \(h(t)\) on \(T\), and zero at zero, in degree at most four. The actual \(A h\) is sixth, hence zero at \(y\). Since \(h_y=0\), the paid pooled moments give \(\sum_T\omega_t p(t)=0\); the diagonal does not enter. Also \(A h-\Delta p\) is a true sixth reading \(Jp\) on the **entire** strict cut by full matching, not just on one representative per fibre. Thus \(Jp(t)/h(t)\) is affine on \(T\). This establishes the two independent requirements using unchanged original coordinates and no transported product.

### One homogeneous scalar guard

Clear the nonzero \(P=\prod_{t\in T}L(t)\) and put \(n_i=-(JK)(i)\prod_{t\in T\setminus\{i\}}L(t)\), so \(n_i=P p(i)\). The actual \(y\)-balance is the homogeneous cubic
\[
                         F=\sum_{i\in T}\omega_i n_i=0 .
\]
On any three distinct \(Q\subset T\), the zero divided difference of \(Jp/h\) gives the homogeneous quartic
\[
 G_Q=\sum_{t\in Q}\frac{L(t)}{(JK)(t)P'_Q(t)}
                    \sum_{i\in T}(J L_i^{0,T})(t)n_i=0 .
\]
Every denominator here is a fixed clock unit. The companion reuses the tracked external-clock helper's cardinals, integrals, determinant and homogeneous product builder. At \(1237\), all 120 proper roles \((T,y,Q)\) give the padded \((3,4)\) Sylvester unit. The products of fixed hull integrals, actual degree-five cardinals, cubic leading coefficients and resultants are \([330,532,777,584]\). No clock chronology or unknown tableau coefficient is reduced modulo the prime.

For the characteristic-zero lift, take the finite-free ordered-root algebra over \(\mathbb Z_{(1237)}\) of the monic six-root Lobatto polynomial (leading coefficient \(429\) and the root discriminant are units). Its split reduction is the product of fields indexed by all ordered distinct assignments of the six roots. A role may take the first four roots for \(T\), the fifth for \(y\), and any three of the four for \(Q\); the stated checks cover every split component. All root-difference and integration denominators are units, as are the tested \(JK(t)\) denominators by the same finite-free multiplication check. The padded resultant has unit determinant of multiplication in this algebra, since it is nonzero arithmetic in every split component. Evaluating at the actual ordered real Lobatto roots carries that unit to a nonzero real number. This rules out a common projective \((A,B)\) even for transcendental tableau entries; no embedding of the unknown tableau into a finite or local field is assumed. The padded degrees are 3 and 4 from the displayed exact forms, and the checked cubic leader also directly excludes the chart \(A=0\).

Canonical replay from this directory: `python -B dirk14-three-forward-nonuniform-replay.py dirk14-external-clock-replay.py`. The shared helper has SHA256 `96a5b69898425c135b2d9c89cff5ae32b8a31eb47c92bf5c29872006259e509d`.
