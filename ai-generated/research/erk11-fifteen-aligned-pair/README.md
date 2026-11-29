# One real explicit staircase: three shifts on fourteen stages, two on fifteen, one on sixteen

**Theorem.** There is a single strictly explicit real-algebraic tableau with the following actual nested readouts, in chronological order. We use $\ell_k(f)=\int_0^1(1-X)^kf(X)\,dX/k!$. “Size” means ordinary rooted-tree vertex count for the **weighted** readout; it does not turn a positive shift into ordinary Runge–Kutta order.

| Physical prefix | Actual rows on that same prefix | Sizes paid | Conditions |
|---|---|---:|---:|
| 14 | $\ell_1,\ell_2,\ell_3$ | through 8 | $3\cdot200=600$ |
| 15 | $\ell_1,\ell_2$ | through 9 | $2\cdot486=972$ |
| 16 | $\ell_1$ | through 10 | $1\cdot1205=1205$ |

This realizes the last three **necessary weighted prefix targets** for a hypothetical ordinary seventeen-stage order-eleven method on one actual nested tableau. This theorem neither supplies its ordinary output nor asserts extendability of this particular tableau. The [earlier fourteen-stage triple](../erk11-fourteen-joint-positive-shifts/README.md) has a different pure-high architecture and a different rank profile. No dense-six first-eleven claim about that earlier witness is imported here.

The [rational circuit](circuit.py), the [certified defining root](root.json), the [seven-core polynomial taps](head.json), and the [two literal stage extensions](extend.py) specify all coefficients exactly. The output-zero high tap at the penultimate endpoint is deliberate. All scalar sites here are in $[0,1]$; no all-stage abscissa or weight positivity is asserted.

## Clock mesh, old response and the seven defining equalities

Use seven old rough stages followed by seven high stages. In chronological order the high clocks are $x=(r,a,b,d,1/2,1,v)$. The eight scalar sites $S$ also include the old true origin. Fix the antepenultimate clock to $1/2$; the isolated unknowns $(a,b,d,w,h,r,v)$ have center approximately
\[
 (.1862251295423,.3184026424622,.6502084042772,\ 3.298814721982,.1617101553084,.0802869112100,.8446611709884).
\]
Write $N=\prod_{z\in S}(X-z)$, $\omega_i=1/N'(x_i)$ (also at zero), $Y_i=1-x_i$ and $V=1-v$. The first two equations are $\ell_1(N)=\ell_2(N)=0$. The eight interpolatory masses $q_{1i}$ for $\ell_1$ then pay degree nine: its first two polynomial-division remainders vanish since both $\ell_1 N$ and $\ell_1(XN)$ are zero. Put $q_{ki}=q_{1i}Y_i^{k-1}/k!$ for $k=1,\ldots,4$. On the actual stages use the origin and the seven high coordinates, with zero on the other six rough rows. These formulas pay scalar polynomials at least through degree $10-k$ respectively. Every $q_{1i}$ is nonzero; the higher rows are zero at the physical clock one.

The seven strictly explicit old rows are those in the circuit with raw doubled clock $w$, scaled by $h$. For the normalized physical derivative $\Phi_t$, the ideal is $X^{|t|-1}$, a unary extension of a size-$n$ child is $nA\Phi_t$, and adding a root leaf multiplies by $C=\mathrm{diag}(c)$. At unscaled low clocks write $\Delta_t=\Phi_t-c^{|t|-1}$ and $E=2e_4^T+e_5^T$. Through size six $E\Delta_t$ can be nonzero only on a unary over a size-five child. Write $d_t=E\Delta_{[t]}/5$ on size-five old children and zero on smaller ones. The exact symbolic check over $\mathbb Q(w)$ proves all seventeen identities
\[
       B(s)\Phi_t-L_*(s)d_t=s^{|t|}/|t|,\qquad
 L_*(s)=5ws^2/4-5(3w+2)s^3/12+5(w+3)s^4/16-s^5/4.
\]
Here $B$ is a row of seven degree-at-most-five polynomials. On scale $h$ the old incoming coefficients are $hB(x/h)$ and the five-child error $d_t$ scales by $h^5$. The symbolic source data are regenerated from the literal seven low rows, not postulated model values. The low pure flag through six has dimension five.

For arbitrary strict high couplings $T_{ij}$ ($j<i$, high indices $0,\ldots,6$), choose desired leakages $L_i$. Require the first leakage $L_0=L_*(x_0/h)$ and make
\[
 T_{i0}=\frac{h(L_*(x_i/h)-L_i)-\sum_{1\le j<i}T_{ij}L_*'(x_j/h)}{L_*'(x_0/h)},\qquad
 A_{i,\rm low}=hB(x_i/h)-\sum_{j<i}T_{ij} B'(x_j/h).
\]
Differentiate the seventeen displayed polynomial identities and induct on the physical high rows. Every high derivative is honest through five, and its grade-six defect at tree $t$ is exactly $L_i h^5 E\Delta_t$. At a nonunary six there is no defect, since every immediate child is of size at most four. This proves the base of the correction scheme without assuming local sixth-order purity.

Set $L_i=(\omega_i x_i/q_{1i})[s_0+s_1(x_i-r)]$ on the scalar sites (zero at the origin). The first-high leakage fixes $s_0$. Therefore for $k=1,\ldots,4$ one has $q_k C^jL=0$ whenever $k+1+j\le6$: this is the barycentric annihilation of a polynomial of degree at most six. A tree with every child of size at most five is called **flat**. Within size eight, $q_1,q_2,q_3$ pay all flat trees: at most one five-child occurs, and a high error is just its scalar leakage times $C^jL$, $j\le2$. Likewise $q_4$ pays flats through seven. Later we also use $q_1,q_2$ on flats through nine and $q_1$ on flats through ten, covered by the same degree count.

### The shared flat-null row

There is a second low physical row
\[
 H=(0,0,0,\,2t,t,\,-(w^2-6w+4)/(w(w-2)),\,1),
 \qquad t=w^2(w-1)(w^2-6w+4)/24 .
\]
It kills all old pure defects on roots with children at most four through size seven. On unary lifts of a five-child and on their products with the unscaled clock its residuals are $U_0E\Delta$ and $U_1E\Delta$, respectively, where
\[
 U_0=\frac{w^2(w-1)(w^3-2w^2-14w+32)}{24(w-2)},\quad
 U_1=\frac{w^2(w-1)(4w^3-23w^2+36w-8)}{12(w-2)} .
\]
The [symbolic verifier](head_verify.py) proves these assertions for every actual input tree. Form the negative scalar interpolation weights of $H$ on the seven sites $S\setminus\{1\}$, through degree six; equivalently interpolate its two clock masses at $2h,wh$. Put these at the origin and high sites in addition to the old row $H$, leaving the high endpoint weight zero. Call the resulting raw row $\widetilde\theta$; write $\tau_i$ for its added scalar coordinates. The slope $s_1$ is chosen linearly to make $U_0+\sum\tau_iL_i=0$. The **third** root equation is $hU_1+\sum\tau_i x_iL_i=0$. Hence the normalized $\theta=\widetilde\theta/\tau_v$ annihilates every actual flat rooted profile through size seven. It vanishes at the penultimate high coordinate and has terminal coordinate one.

### Adjoint taps, and why just four more scalar equations suffice

For a high donor write $R_i=q_1(v)\theta_i/q_{1i}$; thus $R_6=1,R_5=0$. Put $W=Y_4/V$, $X=Y_3/V$, and $\beta=-1/(4-3W)$. The **fourth and fifth** equations are
\[
 R_4=W^2(4-3W),\qquad
 (4X+W-3W^2)R_3=(4-3W)X^2((1-3W)X+4W).
\]
For each high donor $j=1,\ldots,5$ let $u_i=q_{1i}T_{ij}/q_{1j}$ on its future high sites. Demand four moments:
\[
 \sum_{i>j}u_iY_i^l=\frac{Y_j^{l+1}-R_jV^{l+1}}{l+2}\quad(l=0,1,2),
 \qquad \sum_{i>j}u_iR_i=\beta(V-Y_j)R_j .
\]
At $j=5$ all are zero. At $j=4$ solve the first two; the other two are exactly the displayed $R_4$ and $\beta$ identities. At $j=3$ solve the first three; on its three future normalized coordinates $0,W,1$ the quadratic interpolant of $R$ is $(1-3W)z^2+3Wz$. The fourth equation is precisely the displayed $R_3$ condition after clearing denominators. At $j=2$ solve all four; $j=1$ has one free mode on its five successors. All divisions used in those literal strict solves are separated from zero by interval arithmetic.

The first three moments impose $q_kA=q_{k+1}-q_{k+1}(v)\theta$ for $k=1,2,3$ on all columns after the first eight. They are global **literal row identities**: on all trees through size five the left side already pays the next functional by unary grafting of the known flat payout, and the right side does too; the first eight physical coordinates are injectively tested there by a certified nonzero minor. The fourth moment imposes $\theta A=\beta\theta(C-vI)$ on the same late coordinates. Both sides vanish through size five from the flat null row, so the identical first-eight argument proves this as a global vector identity too. In particular $\theta A$ annihilates every size-six tree: $\theta$ kills both that tree and its one-leaf root graft, which are flat through size seven.

It remains to make $q_4 A$ pay $\ell_5$ on all trees through size six. It already does through size five by the flat $q_4$ payout. The joint physical/model space through six has dimension at most $6+5=11$: the six bush models are independent and every high pure defect is a scalar times the single old row $E$ on the old pure flag of dimension five. Eight independent smaller-size columns and **three additional actual size-six tests** (catalog indices 36,25,27) are independent already on eleven selected physical coordinates of the first thirteen. The [interval minors](guards.py) verify this without asserting the first eleven coordinates are dense. Thus those eleven columns determine the entire joint space, so these are exactly the remaining three tests.

At the zero choice of the free tap their three residuals are $F_i$. On the first adjustable donor all tap variations give multiples of one three-vector $G_i$: subtract its grade-five prediction from its high sixth derivative, as in the circuit's `edge` row. For transparency, the old primitive of each source is the displayed degree-five polynomial in [the seven-core data](head.json), obtained by applying $B$ to that actual old tree. Its high sixth value is $x^5+L h^5 E\Delta$, which accounts for the physical horizon factor. The **last two root equations** are $F_1G_0-F_0G_1=F_2G_0-F_0G_2=0$. The scalar $G_0$ and the $q_4$ payout of the one free four-moment-annihilating tap row are both nonzero on the root box. Choosing the specified multiple $-F_0/G_0$ on this mode pays all three residuals without changing any of the four preceding adjoint identities.

## Completion at fourteen, fifteen, sixteen

At fourteen, besides the flat payouts, an isolated six-child is paid by $q_kA=q_{k+1}-q_{k+1}(v)\theta$ on every size-six profile. On a six-child plus one leaf, $q_kC=q_k-(k+1)q_{k+1}$ uses the same size-seven unary payout, up to $q_4 A$ for the last shift. A unary above a flat seven is paid by the literal adjoint and flat null. The remaining shape is a unary above a unary of six; the child unary is already paid by $q_{k+1}$ and its $\theta$ evaluation is zero because $\theta A=\beta\theta(C-vI)$ kills the six-child. These are all 200 rooted trees per shift. This proof is algebraic following the seven root equalities, not an inference from tiny numerical discrepancies.

At fifteen, append stage $A_{15}=A_{14}+\theta$, with the old incoming row padded to width fourteen. Its clock is $v$, since $\theta\mathbf 1=0$. Write $\delta_v=e_{15}^T-e_{14}^T$, $\alpha=q_2(v)$, $\gamma=q_3(v)$. The actual new outputs are $p_1=q_1+\alpha\delta_v$ and $p_2=q_2+\gamma\delta_v$. By the physical vector identities, $p_1 A_{15\text{-stage}}=q_2$ and $p_2 A_{15\text{-stage}}=q_3$ (padded), paying every size-nine unary. The two same-clock stages agree through eight and on all nonunary size-nine trees, since no such child exceeds seven. The old flats through nine are paid as above. A size-six child plus two vertices has the payout of its size-seven unary multiplied by $C^2$ at the output sites, using $q_m,q_{m+1},q_{m+2}$ through seven. A size-seven child plus a leaf uses $q_m C$ and its consecutive size-eight rows. These exhaust the ninth order, proving both actual 486-condition payouts.

At sixteen, write $u=c_{13}=1$, $\delta_u=e_{16}^T-e_{13}^T$, and $B_0=\gamma/(u-v)$. Append $A_{16}=A_{13}+\theta+(u-v)\delta_v$ on the first fifteen coordinates, all older vectors padded. Its clock is $u$. Use the literal output
\[
                p=q_1+(\alpha-B_0)\delta_v+B_0\delta_u .
\]
Both clone differences vanish through size eight. At size nine both vanish on nonunaries and both give the same $8\theta\Phi_t$ on a unary above an eight-child, since $\delta_v$ vanishes through eight. Thus $p$ retains every ninth-order payout of $p_1$. Moreover $pA=p_2$ (padded): the two $\theta$ coefficients sum to $\alpha$, and $B_0(u-v)=\gamma$. This pays every tenth-order unary exactly. For the nonunaries:
* The flats through ten already pay by the cardinal/leakage degree count. For a six-child with three other vertices, $q_1C^3$ on its size-seven unary uses $q_1,\ldots,q_4$ through seven. At the output sites the other small children give exactly the same clock cube. A seven-child with two further vertices uses $q_1 C^2$ and $q_1,q_2,q_3$ through eight. The clones have no differences on these cases, since all children have size at most seven.
* The only remaining case is an eight-child and a leaf. On the old sites $q_1 C=q_1-2q_2$; the two old size-nine unary defects are respectively $-8\alpha\theta\Phi_t,-8\gamma\theta\Phi_t$. The two new clone contributions have coefficient $(\alpha-B_0)v+B_0u=\alpha-2\gamma$, since $(1-v)\alpha=3\gamma$. They cancel that remaining defect exactly.

This covers all 1,205 trees through size ten. The three real readouts are related by the actual shared stages, not three independent fitted methods.

## Existence, independent replays and exact scope

[certify.py](certify.py) encloses all seven rational equations and their full Jacobian by outward-rounded dyadic integer arithmetic at 496 bits. On the radius-$2^{-150}$ box in [root.json](root.json), the displacement of the center under the fixed preconditioned map is less than $2^{-308}$ times this radius and its Jacobian defect norm is smaller than $2^{-104}$. This yields a unique fixed point; the defect proves the preconditioner and root Jacobian are invertible. All denominators needed for the proof and physical row assembly are nonzero throughout this box. An isolated nonsingular zero of a rational polynomial system after clearing these denominators is real algebraic. Interval arithmetic proves existence and guards; the shape arguments above prove the equalities.

Run `python3 -B head_verify.py` (SymPy), `python3 -B certify.py`, `python3 -B guards.py` (both standard library only), `python3 -B graft.py` (mpmath), and `sha256sum -c manifest.sha256`. The independent leaf-insertion verifier reads the certified dyadic center, builds each unnormalized tree factorial and recomputes the literal sixteen-stage recurrence rather than importing the discovery multiset generator. It checks exactly $600+972+1205=2777$ actual shifted conditions; the center residual is a numerical cross-check, not the mathematical certificate. No ordinary seventeen-stage order-eleven witness or native Lean all-tableau assertion is made.
