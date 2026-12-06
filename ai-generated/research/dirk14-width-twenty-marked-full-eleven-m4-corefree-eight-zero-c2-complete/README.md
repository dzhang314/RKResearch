# M4-double core-free: the complete C(2) eight-label zero-pool case is impossible

**Scoped theorem.** No original real ordinary lower triangular 20-stage order-fourteen tableau in the rank tuple
\[
                   (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
with zero maximal reverse invariant core and \(C(2)\) can have every numerical \(q\)-pool zero. The preceding dispatch excluded the nine-label zero-pool count, including non-\(C(2)\); here we exclude the entire \(C(2)\) eight-label count without any assumptions on the number of clean rows, physical pair/triple multiplicities, or which local mask directions occur at grade five. The non-\(C(2)\) eight-label zero-pool branch and the live-pool branches remain separate. This generalizes the unpublished two-clean-only proof; no narrower duplicate certificate is needed.

## 1. A fixed-grid causal quotient with one actual degree-five cut

Use the [M4-double low-product and zero-pool dispatch](../dirk14-width-twenty-marked-full-eleven-m4-corefree-low-products-nine-zero-regular-singleton/README.md). It pays the exact terminal \(b_s\ne0,c_s=1,Ae_s=0,q_s=0\), the true bands \(M_6=q\mathcal P_4,\ M_7^0=q\mathcal P_5\), and actual dirty-label count eight or nine from the zero-pool projection. Nine are excluded there. At eight with \(C(2)\), the ordinary pooled quadrature is supported on the fixed eight-node Lobatto grid, all eight of those ordinary pools are nonzero, and on every nonterminal coordinate outside the seven nonterminal grid nodes the ordinary weight is zero *pointwise* (including nonterminal copies at one). Here \(D=L_7'/56\) has six distinct proper roots, the nonterminal grid is \(\{0\}\cup\{D=0\}\), and one is the terminal. The actual invariant core \(U=U_f\) of \(F_6\) has rank four with
\[
                    F_6=U+h\mathcal P_1,\qquad F_7=U+h\mathcal P_2.
\]
The prior rank dispatch excludes \(f_5=5\) and invariant \(f_5=4\). The only remaining fifth cases have \(f_5=3,F_5\subset U\), or \(f_5=4,\dim(F_5\cap U)=3\). In either case
\[
                           \dim(F_5\cap U)=3.
\tag{1}
\]
No additional low-degree pointwise \(qF_4\) or fifth product cap is being used.

Use the actual clock-commuting causal projection along \(U\) with earliest local pivots, zero reinsertion \(E\), omitted projection \(Q=I-E\pi\), retained matrix \(T=\pi AE\), scalar base \(\beta=\pi\mathbf1\), and head \(g=\pi h\). Every \(U\)-vector is pointwise ordinary-zero by the local characterization of the prior dispatch. In particular all ordinary weighted coordinates are retained with base one and the scalar moments transfer exactly with the retained covector \(bE\). The physical first row at origin remains zero, base one and head zero.

We claim that **every nonzero-base retained nonterminal label lies on the seven-node nonterminal grid**. Indeed at a clock outside that grid all nonterminal ordinary weights vanish individually. The exact invariant-core characterization gives every literal joint-zero axis there, and the full \(q\)-kernel on the local physical dirty block. As its numerical \(q\)-pool is zero, this local \(q\)-kernel contains the constant vector on the dirty block. Thus the constant on all physical nonterminal coordinates there belongs to \(U\); its retained base vanishes. The argument is also valid at clock one, where the actual terminal is not eliminated, but all other coordinates with that clock have ordinary weight zero and the nonterminal dirty \(q\)-pool is zero. Therefore any remaining nonterminal row at one has zero base, and the only base-live coordinate at one is the literal actual terminal. On each of the six proper interior grid nodes the nonzero pooled ordinary weight gives an untouched base-live coordinate. Consequently the first five distinct nonzero base-live labels in physical retained chronology are five distinct proper roots of \(D\), regardless of interposed zero-base residuals, numeric-zero rows, or repeated labels.

The actual local \(E_7\)-trace is full at every clock. Otherwise a nonzero clock-local covector annihilating it belongs to \(M_6=q\mathcal P_4\), impossible since its multiplier would vanish at the other seven dirty labels. Using \(E_7=\mathcal P_7(\mathbf c)+F_7\), its projected local trace is spanned by \(\beta,g\). Thus at most two physical retained rows occur per label; each zero-base row has nonzero head, and two nonzero-base peers at a clock have unequal heads after normalizing their bases. Normalize all nonzero bases to one by diagonal similarity of the actual projected matrix, head and covector; the literal origin and lower triangularity are preserved. These are exact statements about the retained linear system, not a claim of smaller RK order.

The true grade-six advances in this quotient give
\[
       T(\beta p)-\beta Jp\in g\mathcal P_2\quad(\deg p\le6),\qquad
                   Tg,\ T(Cg)\in g\mathcal P_2,
\tag{2}
\]
where \(Jp(x)=\int_0^x p(t)\,dt\). Indeed the omitted correction \(-\pi A Q\) is in the projected \(F_7\), since \(U\subset F_6\). When \(\deg p\le5\) and its actual omitted part satisfies
\[
                              Qp(\mathbf c)\in F_5,
\tag{3}
\]
the primitive error is instead in \(g\mathcal P_1\), by \(AF_5\subset F_6\). Condition (3) is a single homogeneous linear cut \(\lambda(p)=0\) by (1). On that cut, expanding with the affine first primitive and the true degree-six and two marked laws of (2) gives
\[
                  (CT-TC-T^2)(\beta p)\in g\mathcal P_2
                       \quad(\deg p\le5,\ \lambda(p)=0)
\tag{4}
\]
using \(xJp-J(xp)=J^2p\). We do not require that this actual cut be evaluation at a named mask clock.

## 2. The fourth proper debut cannot be explicit

Let \(t_1,\ldots,t_5\) denote the first five distinct nonzero base-live clocks in retained physical chronology, and \(V_a=\prod_{i=1}^a(x-t_i)\). For the family \(xV_3\mathcal P_2\) of degree at most six, the entire numerical scalar input is zero through the strict fourth proper prefix, including any copies of previous base-live clocks and any zero-base residual. Its actual outputs are zero there. The three primitive values at \(t_1,t_2,t_3\) are independent, by the four double-root test for \(Jp\) in degree at most seven. In (2) therefore all first-three heads are live and the multiplier image spans the full quadratic space. A zero-base residual anywhere in that prefix would force all those multipliers to have a common root there. A completed base-live repeat there (including a copy of the literal origin) would also force that root, by the equal scalar values and unequal normalized heads. Both contradict rank three. Thus the first three proper debuts are uninterrupted in the actual retained order, and so is the strict fourth prefix.

We now verify the generic explicit-fourth obstruction for this retained bank, including both kinds of possible extra rows *after* fourth and before the distinct fifth. The calculations below are exactly the pinned direct-stop calculations after just paying their actual prefix and quadratic scalar/marked hypotheses; neither the affine cut nor a fixed head numerator is used.

Suppose first the fourth proper diagonal is zero and its head is dead. Normalize that clock to one. The [dead-fourth calculation](../dirk14-width-twenty-marked-c2-dead-fourth-direct-exclusion/README.md) with \(\eta=0\) uses only the first-three uninterrupted live donors, the scalar exactness through degree six at the dead fourth, and the two marked zero reads there. These are precisely (2) and the assumed dead head. It gives the normalized cubic hull
\[
               U_3=x^3-12x^2/7+6x/7-4/35 .
\]
For the probes \(f=x(x-1)U_3, xf\), the exact quadratic primitive multipliers (also checked in the [one-cut proof](../dirk14-width-twenty-marked-full-eleven-m3-corefree-zero-pool-complete/README.md#5-one-residual-and-an-evaluation-cut-an-actual-fifth-primitive-obstruction)) are
\[
                  R_f=(14-15x)/220500,\qquad
                  R_{xf}=-x^2/8575+13x/102900-13/771750 .
\]
They have no common root: the only candidate \(14/15\) is not a root of \(R_{xf}\). If any extra row occurs before the distinct fifth, at the first such extra both scalar inputs and their actual outputs are zero. At a zero-base residual its live head forces both multipliers zero. At a base-live repeat the same scalar primitive values at the earlier copy and the unequal heads force both multipliers zero, including a copy of origin or dead fourth. Thus no extra row can occur. With the uninterrupted distinct fifth, the dead-fourth direct-stop cross, using (2) to compare the known scalar head interpolant with the marked inputs, is nonzero there. Its factor \(x^3(x-1)^2 (x-1)U_3(x)/84\) has only previously seen roots and zero. This contradiction excludes an explicit dead fourth.

Suppose instead the explicit fourth has live head. The [live-fourth direct-stop calculation](../dirk14-width-twenty-marked-c2-live-explicit-fourth-direct-stop/README.md) on the uninterrupted first four uses only (2), their live heads, and the explicit fourth. With fourth normalized to one, its parameter \(\sigma\notin\{0,1,\ldots,7\}\) gives exact normalized multipliers
\[
 Q_f=-\frac{3\sigma-7}{15(\sigma-3)(\sigma-2)}
                       +\frac{x}{6(\sigma-2)},\qquad
 Q_{xf}=-\frac{7\sigma-13}{105(\sigma-3)(\sigma-2)(\sigma-1)}
       -\frac{(7\sigma-13)x}{42(\sigma-2)(\sigma-1)}
       +\frac{x^2}{7(\sigma-1)}
\]
for \(f=xV_4\) and \(xf\) in the normalized clock. If any first extra occurs before the distinct fifth, its own base is zero or it copies an earlier base-live label; both multipliers must vanish at that clock as in the dead case. The exact pinned simultaneous-root identity is
\[
       Q_{xf}\!\left(\frac{2(3\sigma-7)}{5(\sigma-3)}\right)
                       =\frac{(\sigma+1)^2}{175(\sigma-3)^2(\sigma-1)} .
\]
Thus a first extra is possible only at the fourth clock one with \(\sigma=-1\). There cannot be a second extra, since every extra before the distinct fifth would likewise require that same clock, and local multiplicity is at most two. Without an extra, the uninterrupted direct-stop cross already contradicts the distinct fifth.

For the one-extra possibility, use the adjusted marked comparison in §5 of the [same pinned one-cut proof](../dirk14-width-twenty-marked-full-eleven-m3-corefree-zero-pool-complete/README.md). At \(\sigma=-1\) its normalized first-three hull and first-four head interpolant are
\[
       U_3=(2x-1)(7x^2-7x+1)/14,\qquad
       W_4=-x(35x^3-60x^2+30x-4)/14,\quad
       M=(x-1)W_4 .
\]
The genuine adjusted input \(\beta M-(C-I)g\) vanishes on every earlier row, including the literal origin and the four proper donors. It also vanishes at the sole extra because its clock is one: this is true **whether its base is one (a repeated fourth) or zero (a residual)**, with no restriction on its nonzero head. The quadratic primitive multipliers from that calculation are
\[
           R_M=-(x-1)(9x-7)/18,\quad
           R_f=-(x-1)/18,\quad
           R_{xf}=-(x-1)(9x-1)/126 .
\]
Both marked inputs \(g,Cg\) have exactly the genuine law (2), and all their compensated scalar parts have allowed degree. If \(x\) denotes the actual distinct fifth clock, \(\delta\) its diagonal, and \(g_x\) its head (possibly zero), the zero preceding numerical inputs give
\[
  g_x B=G,\quad
  \delta f=Jf-g_x R_f,\quad
  \delta(x-1)(W_4-g_x)=JM-g_x R_M,\qquad
                     B=xR_f-R_{xf},\ G=J^2f .
\]
The first relation is obtained from the two scalar probes by cancelling the fifth diagonal. Multiply the remaining cross by \(B^2\) and substitute \(g_xB=G\); no division by head or \(B\) is made. The exact pinned polynomial identity is
\[
 f(JM\,B-GR_M)B-(Jf\,B-GR_f)(x-1)(W_4B-G)
       =x^4(x-1)^6(2x-1)^2(7x^2-7x+1)^2/691488 .
\]
It would vanish at the distinct fifth by the true equations, but its only roots are zero and the actual first-four clocks. This covers also the zero-base fourth-clock extra, since the only additional input used was the adjusted mark whose numerical value there is exactly zero. Thus the explicit live fourth is impossible.

The actual fourth proper diagonal is therefore nonzero, with no assumption on whether the fourth head is live or dead.

## 3. The arbitrary cut forces an explicit fifth and an impossible fixed-grid primitive fit

On the two-dimensional family \(xV_3\mathcal P_1\) any input satisfying the actual cut (3) has quadratic commutator by (4), and its three earlier values vanish at the three live heads. Hence the commutator vanishes identically. At the fourth proper physical pivot the preceding numerical inputs are all zero; its value is minus the square of that nonzero fourth diagonal times \(p(t_4)\), since the fourth base has been normalized to one. Thus \(p(t_4)=0\). The cut kernel has dimension at least one, while evaluation at \(t_4\) is a nonzero linear functional on this two-dimensional family. Their kernels must coincide. In particular \(f=xV_4\) passes the cut.

Now all numerical values of \(\beta f\) vanish before the distinct fifth proper debut, including any copied earlier proper or origin rows, or zero-base residuals, interposed after fourth. Its commutator vanishes at the first three live heads and hence identically. The fifth's nonzero numerical input therefore forces the fifth diagonal zero. Both scalar inputs \(\beta f,\beta xf\) have zero actual outputs through fifth, whatever interposed rows occurred. By the actual affine law on the cut and full quadratic law,
\[
                         Jf=-g A_1,\qquad J(xf)=-g A_2,\qquad
                            \deg A_1\le1,\quad \deg A_2\le2
\tag{5}
\]
at the **first physical base-live debut** of all five distinct proper clocks. Equation (5) does not divide by any head; the fourth or fifth head is allowed zero.

These are five distinct proper roots of \(D\) by §1. Let \(r\) be the sixth, omitted proper root (not necessarily any actual clean clock), and \(t=t_5\). The monic \(V_4\) is proportional to \(Z=D/[(x-r)(x-t)]\). Put \(P=D/(x-r)\). By (5) the polynomial \(J(xZ)A_2-J(x^2Z)A_1\) vanishes at all five roots of \(P\); its remainder modulo \(P\) is zero. The multipliers are not both zero because otherwise \(Jf\) has five nonzero distinct roots and a double origin root in degree at most six. Thus the coefficient matrix of the five polynomial columns
\[
       \operatorname{rem}_P J(xZ),\quad
       \operatorname{rem}_P xJ(xZ),\quad
       \operatorname{rem}_P x^2J(xZ),\quad
       \operatorname{rem}_P J(x^2Z),\quad
       \operatorname{rem}_P xJ(x^2Z)
\tag{6}
\]
must be singular.

The new exact rank check shows its determinant nonzero at every ordered pair of distinct proper roots \(r,t\) of \(D\). At both split primes 1237, 1361 the six roots are distinct, the leading coefficient 429 and all primitive denominators are units, and every one of the thirty ordered determinant roles is nonzero. Their products are respectively 1119 and 1324. In a splitting field of \(D\) at a prime above either split prime, all actual roots are integral with distinct reductions and the fixed polynomial remainder and primitive coefficients are integral. A zero characteristic-zero determinant would reduce to a forbidden zero determinant among those thirty roles. This proves the real linear incompatibility of (6) with arbitrary moving affine/quadratic multiplier coefficients, without reducing any such unknown or tableau entry.

The contradiction excludes the complete eight-label \(C(2)\) zero-pool branch. With the previous nine-label exclusion (which did not assume \(C(2)\) initially), all \(C(2)\) zero-pool cases of the specified M4-double zero reverse-core tuple are now impossible. Live pools, non-\(C(2)\) eight-label zero pools, nonzero reverse cores, and other rank tuples remain separate.

## Replay

Both exact independently implemented paths check (6) at all fixed ordered roles. The shared verifier pins the actual prior M4 low-product and rank dispatch, live/dead direct-stop endpoints and their common-root/adjusted-mark extension. The proof is mathematical with exact arithmetic, not a smaller RK realization, native Lean certificate, or unrestricted stage-floor improvement.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
