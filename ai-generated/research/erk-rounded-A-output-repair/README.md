# Exact output-only repair after rounding the stage matrix

Status: independently audited written proofs and exact arithmetic replay (PASS); not native Lean. No numerical ODE solves. This concerns an actual fixed mathematical rounded stage matrix \(A\), with output weights allowed to be rational or real. It is not a claim of repair within one fixed binary mantissa or of optimal execution roundoff.

## 1. Feasibility, minimum adjustment, and preservation of the stability polynomial

For fixed \(A\), every normalized order condition is linear in \(b\). Through order \(p\), stack the rows \(t!\Phi_t(A)^T\) into \(M\), with target \(y=\mathbf1\). If some output slots are to stay zero, restrict to the other columns. Then exact repair is precisely
\[
                              Mb=y.                              \tag{1}
\]
It is feasible if and only if \(\operatorname{rank}M=\operatorname{rank}[M\ y]\), equivalently every linear relation among the rows also annihilates their targets. For rational \(A,y\), real feasibility is equivalent to rational feasibility by exact elimination. This is much weaker than requiring a binary-representable repaired output. The previously established finite-radix exact-order barrier still applies to the latter problem.

Additional linear preservation requirements can simply be appended. In particular for an explicit tableau of \(s\) stages, preservation of the entire intended stability polynomial is the set of rows
\((A^{k-1}\mathbf1)^T\), \(1\le k\le s\), with targets the original coefficients of \(z^k\). If every adjacent subdiagonal entry is nonzero, these chain vectors form a triangular basis: the \(k\)-th has its first \(k-1\) entries zero and its \(k\)-th entry the product of the first \(k-1\) such entries. Thus in that case imposing the whole stability polynomial **uniquely fixes** \(b\); nonlinear repair has no further degrees of freedom. We make no analogous unconditional feasibility assertion for a rank-deficient chain system.

Given a reference output \(b_0\), preserve its zero support, and write \(b=b_0+B x\) where \(B=\operatorname{diag}(b_0)\) on the nonzero support. Put \(N=MB\), \(r=y-Mb_0\). The exact least componentwise relative output adjustment is
\[
 \boxed{\ \mu=\min_{Nx=r}\|x\|_\infty
       =\sup_{\lambda:\|N^T\lambda\|_1\le1}|\lambda^Tr|\ .\ }     \tag{2}
\]
If infeasible the minimum is \(+\infty\); a left-null witness with nonzero dot product against \(r\) makes the dual unbounded as well. On feasibility, the right side is the dual norm of the induced quotient norm on the range of \(N\) (or follows by standard finite linear-program duality). Both optima are attained: primal sublevel sets are compact, and on the dual one may quotient out \(\ker N^T\), which annihilates \(r\). Rational feasible data have rational optimal LP certificates. For unrestricted formerly zero weights one can instead minimize the absolute adjustment, using \(N=M\). Requiring positive weights is an additional inequality constraint, not implied by linear feasibility. A relative correction less than one preserves initially nonzero signs.

Equation (2) is an exact backward-error quantity for the specified output-only repair and is not the forward conditional perturbation norm studied earlier. The latter concerns variations obeying preserved identities to first order, rather than changing weights to satisfy equations broken by a rounded \(A\).

## 2. Rational binary phases: eventual exact repairability and its sharp cost exponent

We now distinguish small residuals from actual availability of nearby repairs. For a fixed rational tableau, in unbounded-exponent binary RNE with \(q\) significant bits put \(u=2^{-q}\). As before, for sufficiently high \(q\) each nonzero coefficient's normalized error is periodic in \(q\): after the dyadic denominator part is removed from the scaled mantissa, its remainder is a power of two modulo the odd denominator, and no nondyadic halfway tie occurs. A common period \(L\) is the least common multiple of the multiplicative orders of two modulo the odd denominators; dyadic entries are eventually exact. Thus in each fixed phase \(\ell\) the rounded matrix is exactly
\[
                       A_\ell(u)=A+uD_\ell,\qquad
                           u=2^{-q},\quad q\equiv\ell\bmod L .
\tag{3}
\]
If necessary include the reference outputs in this common period as well.

For any fixed finite collection of order or chain conditions, \(M_\ell(u)\) has polynomial entries in \(u\) over \(\mathbb Q\); the targets \(y\) are fixed rationals. Over \(\mathbb Q(u)\), compute the two ranks of \(M_\ell(u)\) and its augmented matrix. Each rank is attained by a nonzero minor polynomial, which remains nonzero at all sufficiently small nonzero \(u\); all larger minors vanish identically and hence at every specialization. Therefore the specialized ranks eventually equal these generic ranks. In particular:

**Eventual phase theorem.** Exact feasibility in a rationally rounded tableau is eventually periodic in the binary precision. In each phase it is decided by the corresponding polynomial matrix rank test over \(\mathbb Q(u)\), not by checking an unbounded number of precisions. This applies also with original output support fixed and/or the whole intended stability polynomial preserved. We do not compute every potentially long period for the archived panel below.

Even feasible phases can have no nearby weight repair. There is an exact local algebraic exponent for (2). Let \(\mathcal O=\mathbb Q[u]_{(u)}\), the ring of rational functions regular at \(u=0\), and use its order-of-vanishing valuation \(\nu\), with \(\nu(0)=+\infty\). In a fixed phase the relative matrix \(N(u)\) and residual \(r(u)\) of (2) are regular. By finite invertible row and column operations over \(\mathcal O\) one can obtain
\[
 U(u)N(u)V(u)=\operatorname{diag}(u^{e_1},\dots,u^{e_d},0),
                 \qquad e_i\ge0.                               \tag{4}
\]
For completeness, take a nonzero entry of least valuation \(e\), move it to the first pivot, divide by its unit factor to make it \(u^e\), and clear its column and row using exact multiples in \(\mathcal O\) (all entries are divisible by this pivot). Recurse on the remaining block. All operations and their inverses are regular, so \(U,V\) are bounded and invertible at zero. This is the ordinary valuation diagonalization in one parameter; no numerical singular-value threshold is involved.

Write \(s(u)=U(u)r(u)\). In a generically feasible phase, the rows beyond the nonzero pivots are identically zero in \(s(u)\). After substituting \(x=V(u)z\), the first \(d\) coordinates are forced to be \(z_i=u^{-e_i}s_i(u)\) while the others are free. Because \(V,V^{-1}\) are uniformly bounded near zero, the minimum infinity norm in the original coordinates is bounded above and below by fixed positive constants times the maximum of the magnitudes of these forced coordinates. If the residual is not identically zero, this proves the sharp exponent law
\[
 \boxed{\ \mu(u)=\Theta(u^\kappa),\qquad
              \kappa=\min_{i:s_i\ne0}(\nu(s_i)-e_i)\ .\ }        \tag{5}
\]
If \(r\equiv0\), the minimum is zero. A nonzero tail \(s_i\) beyond the pivots instead gives eventual infeasibility. The same argument applies to absolute adjustments. Thus exact feasibility, decreasing adjustment, nonvanishing adjustment, and divergent adjustment are distinct possibilities. If the nominal rank equals the generic rank, all pivot exponents are zero, and a paid nominal reference residual \(r(0)=0\) ensures \(\mu=O(u)\). But a new independent constraint on rounding may have a much smaller pivot than its residual. This can force a macroscopic or divergent weight change even when every original normalized residual is \(O(u)\).

## 3. Classical RK4 versus the rounded 3/8 tableau

Classical RK4 has a dyadic, exactly stored \(A\) at every \(q\ge2\). Restoring its original rational \(b\) restores order four and the whole stability polynomial. Its independently rounded outputs all scale by \(\lambda_q=1+(-1)^q u/2\), so the unique exact repair on its support costs \(|1/\lambda_q-1|=u/2+O(u^2)\).

For the 3/8 rule the situation is different. Let \(t=\operatorname{RNE}_q(1/3)\), so \(t\ne1/3\), \(1/4<t<1/2\), and \(e=t-1/3=(-1)^q u/6\) for \(q\ge2\). Its stored strict rows are \([t],[-t,1],[1,-1,1]\), hence
\(\mathbf c=(0,t,1-t,1)^T,\ A\mathbf c=(0,0,t,1-2t)^T\).
Set
\[
 d=1-2t,\quad v=\frac1{12t(1-t)},\quad w=\frac12-v,
 \quad K=(1-t)(4t-1),\quad L=t(1-t)d,\quad
 D=\frac{(3t-1)d^2}{12t(1-t)} .
\]
The three quadrature conditions \(b^T\mathbf1=1,\ b^T\mathbf c=1/2,\ b^T\mathbf c^{\odot2}=1/3\) force
\[
                       b=(w+dz,v-z,v+z,w-dz)^T                  \tag{6}
\]
for a real parameter \(z\): subtract the quadratic moment from the first to determine \(b_2+b_3=2v\), then use consistency and the first moment. Substitution gives
\[
 b^TA\mathbf c-\frac16=D+Kz,\qquad
 b^T\mathbf c^{\odot3}-\frac14=-Lz.                            \tag{7}
\]
Here \(K,L>0,\ D\ne0\). If order four held, the second equality would force \(z=0\), making the paid chain of order three fail. Thus **no real output vector restores order four**. The unique exact-order-three repair is \(z=-D/K\); it tends to the original output as \(t\to1/3\). All its order-four normalized defects can be read explicitly:
\[
\begin{array}{c|l}
\text{weight vector}&t_{\rm tree}!\,b^T\Phi-1\\ \hline
\mathbf c^{\odot3}&(3t-1)d^3/[3(1-t)(4t-1)]\\
C A\mathbf c&(3t-1)(8t^3-4t^2-3t+1)/[3(1-t)^2(4t-1)]\\
A\mathbf c^{\odot2}&(3t-1)d^2/[(1-t)(4t-1)]\\
A^2\mathbf c&-(3t-1)(8t^2-7t+1)/[(1-t)^2(4t-1)] .
\end{array}
\tag{8}
\]
These are \(e/6,-e,3e/2,9e\) at leading order, respectively. The last has strictly largest magnitude on \(1/4<t<1/2\): write \(Q=8t^2-7t+1<0\), \(P=8t^3-4t^2-3t+1=tQ+(1-t)(1-3t)\). On the closed interval \(-Q\ge1/4\), \(d^2(1-t)\le3/16\), and \(|P|\le |Q|/2+3/8\le2|Q|\). The first two other defects are thus smaller than the chain defect, as is the third. Consequently the maximum order-four normalized residual of exact-order-three repair is \(9|e|+O(e^2)=3u/2+O(u^2)\). The required relative weight adjustment itself is only \(u+O(u^2)\): differentiating (6) with \(z=-D/K\) at \(1/3\) gives output derivatives \((3/8,0,-9/8,3/4)\), or relative derivatives \((3,0,-3,6)\) on the dyadic original weights.

If instead we insist on preserving the *entire* classical order-four stability polynomial, the chain basis makes the output unique:
\[
 b_4=\frac1{24t},\quad b_3=\frac{6t-1}{24t^2},\quad
 b_2=\frac{1/2-(1-t)b_3-b_4}{t},\quad b_1=1-b_2-b_3-b_4.
\]
Its order-three bush has normalized defect \((3t-1)Q/(8t^2)\ne0\). Thus with the stability polynomial fixed, this rounded tableau can recover only order two.

There is also a simple exact constrained minimax tradeoff under the three quadrature equations (6):
\[
 \min_{z\in\mathbb R}\max(6|D+Kz|,4L|z|)
                       =\frac{24L|D|}{6K+4L}.                 \tag{9}
\]
The lower follows from \(6|D|\le6|D+Kz|+6K|z|\), and equality is attained at \(z=-6D/(6K+4L)\). It is \(3|e|/22+O(e^2)=u/44+O(u^2)\). This bounds the maximum over all order-three/four residuals under those quadrature constraints; it is **not** a claim of a full unconstrained minimax optimum.

## 4. Actual rounding can make exact repair nonvanishing or divergent

To show why the rank/valuation guard matters even for actual RNE, not merely toy matrices, consider these exact order-three explicit tableaux.

### 4.1 A macroscopic adjustment despite arbitrarily small residual

Use strict rows \([1/2],[-1,2],[-2/3,4/3,1/3]\) and \(b=(1/6,2/3,1/12,1/12)^T\). Its clocks are \((0,1/2,1,1)\) and \(A\mathbf c=(0,0,1,1)\), giving all four order-three conditions. It fails the order-four chain (weight \(1/36\), not \(1/24\)). On rounding, the first two strict rows stay exact and the third scales coherently by \(\lambda=1+(-1)^q u/2\) (all its entries are signed powers-of-two multiples of \(1/3\)). The two last clocks and chain-stage values are \(1,\lambda\) respectively. The determinant of the four profile rows \(1,\mathbf c,\mathbf c^2,A\mathbf c\) is nonzero: its last three rows after removing the origin column have determinant \(\lambda(1-\lambda)/2\) up to transpose sign. Thus the unique exact-order-three output repair is
\((1/6,2/3,1/6,0)^T\), already supported by the first three unchanged stages. All original output weights also scale by \(\lambda\), so the exact minimum relative adjustment from the rounded reference is
\[
               \max(1,|2/\lambda-1|,|1/\lambda-1|)\longrightarrow1 .
\]
The residual tends to zero at rate \(O(u)\), but one must remove a nonzero output weight. This is an actual rank-gain example of exponent zero in (5).

### 4.2 A divergent adjustment with positive original weights and bounded clocks

A stronger example has nominal positive weights and clocks in \([0,1]\). Set \(a=3/13,\ c=15/19\), and strict rows
\[
 [a],\quad [-4125/6137,\,8970/6137],\quad
 [175853/92055,\,-40274/18411,\,16/15]
\]
with output
\[
                    b=(4/135,\ 1183/2484,\ 6137/24840,\ 6137/24840)^T .
\tag{10}
\]
The last two clocks are both \(c\), and their \(A\mathbf c\) values agree. Direct substitution gives all four order-three moments; the order-four chain normalized weight is \(32/15\), so order is exactly three. The odd-denominator period of the nonzero matrix entries is \(1368\). In the phase \(q=24+1368j\), \(j\ge0\), the exact matrix perturbation divided by \(u\) has strict rows
\[
 [1/52],\quad[-176/6137,-3054/6137],\quad
 [-46568/92055,-17560/18411,14/15].
\tag{11}
\]
These follow by integer nearest rounding at \(q=24\) and the periodic remainder law; the replay checks the higher phase instances exactly.

Write \(a(u)=a+u/52\), \(c(u)=c-10u/19\) for the second and the **common** last two clocks. Denote the entries in the second column of the last two rows by \(x(u),y(u)\), and the third entry of the final row by \(z(u)\), each affine from (10)–(11). Their last two chain-stage values differ by
\[
 A\mathbf c|_3-A\mathbf c|_4
  =a(u)(x(u)-y(u))-c(u)z(u)=u^2/2                         \tag{12}
\]
exactly (the constant and linear terms cancel). The three quadrature equations fix the total output on their common clock to
\[
 W(u)=\frac{2-3a(u)}{6c(u)(c(u)-a(u))}.
\]
The chain condition then fixes the fourth output uniquely:
\[
                   b_4^{\rm repair}(u)
                      =\frac{W(u)a(u)x(u)-1/6}{u^2/2}.
\tag{13}
\]
The numerator vanishes at zero. Its derivative there is
\((1/6)(818483/609960)\): differentiate the logarithm of
\(W a x=a x(2-3a)/(6c(c-a))\) using the affine derivatives in (11). Consequently along this genuine RNE phase
\[
               b_4^{\rm repair}(u)
                    \sim\frac{818483}{1829880}\,u^{-1},
               \qquad b_3^{\rm repair}=W-b_4^{\rm repair}
                    \ \longrightarrow-\infty .                 \tag{14}
\]
The exact order-three matrix is invertible for each phase value since the three distinct clocks determine the group weights and the nonzero difference (12) separates the two remaining weights. This is the only real repair. The rounded reference weights converge to the positive nominal ones, so the minimum relative adjustment diverges as \(\Theta(u^{-1})\) despite an \(O(u)\) nominal residual. In particular nonnegative output repair is impossible for all sufficiently high precisions in this phase, although the original output is positive and its clocks are bounded. The example does not conflict with the generic rank theorem: a pivot of order \(u^2\) is responding to a residual of order \(u\).

## 5. A family where output repair always works: perturbed Euler extrapolation

There is a useful structural positive result, explaining the full-order repairs in the archival census. Consider the ordinary explicit Euler-substep extrapolation structure through order \(p\). Branch \(m=1,\ldots,p\) has \(m\) stages indexed \(k=0,\ldots,m-1\); its row taps each earlier stage of that branch with a common nonzero coefficient \(\alpha_m\). The branch origin rows may be shared without changing any stage profiles. Take the \(\alpha_m\) pairwise distinct, not necessarily equal to the nominal \(1/m\). In particular they may be independently rounded values of those rationals.

For a tree of order \(n\), grade \(g=n-1\), the stage weight at such a branch node is
\[
                       \Phi_t(\alpha_m,k)=\alpha_m^g P_t(k),
\]
where \(P_t\) is a polynomial of degree at most \(g\), leading coefficient \(n/t!\), and \(P_t(0)=0\) for nonleaf trees. This follows by induction: an extension replaces a child polynomial by its discrete sum from 0 to \(k-1\), raising degree by one and dividing its leading coefficient by the old degree plus one; root products multiply the results. Thus each nonleaf stage-weight row lies in the span of the monomial evaluations \(\alpha^{g-j}c^j,\ 1\le j\le g\), with \(c=k\alpha\), and its \(\alpha^0 c^g\) coefficient is \(n/t!\).

Give those monomials the target functional
\[
             \alpha^i c^j\ \mapsto\
          \begin{cases}1/(j+1),&i=0,\\0,&i>0,\end{cases}
                   \quad j\ge1,\quad i+j\le p-1 .              \tag{15}
\]
This is evaluation at \(\alpha=0\) followed by integration in \(c\) on \([0,1]\). It gives every tree of order at most \(p\) its exact weight. It suffices to realize (15) as weighted evaluations at the nonorigin branch nodes and adjust the origin output for consistency.

There are \(\sum_{m=2}^p(m-1)=p(p-1)/2\) nonorigin nodes \((\alpha_m,k\alpha_m)\), \(1\le k<m\). Divide their feature evaluations by the nonzero \(c\); the feature space then consists of all bivariate polynomials of total degree at most \(p-2\), with exactly that dimension. These nodes are unisolvent: a polynomial vanishing there restricts on the largest vertical line \(\alpha_p\) to a degree-\(\le p-2\) one-variable polynomial with \(p-1\) distinct roots, hence is identically zero on that line and divisible by \(\alpha-\alpha_p\). Continue in decreasing \(m\), lowering the degree by one each time, to conclude zero. Thus (15) has an exact unique solution for the nonorigin weights; take the total origin output to make the total one. For rational distinct \(\alpha_m\) all these outputs are rational. The longest strict dependency path has length at most \(p-1\), so the recovered order-\(p\) conditions also recover the entire Taylor stability polynomial of degree \(p\).

Moreover there is a repair **near the original** extrapolation weights. At nominal \(\alpha_m=1/m\), the usual branch weights are constant \(\lambda_m/m\), where \(\sum_m\lambda_m=1,\ \sum_m\lambda_m\alpha_m^r=0\) for \(1\le r\le p-1\). Their monomial moment for grade \(g\) and \(j\ge1\) is
\(\sum_m\lambda_m\alpha_m^{g+1}\sum_{k=0}^{m-1}k^j\).
The last sum is a polynomial in \(m\) of degree \(j+1\), zero constant, leading \(1/(j+1)\). The extrapolation moments annihilate all powers of \(\alpha_m\) except the constant when \(g=j\), giving precisely (15). Therefore the nominal nonorigin outputs are the solution of the square feature system. Its inverse depends analytically on the \(\alpha_m\) near their distinct nominal values, so sufficiently small coefficient rounding has a nearby full-order output repair. Separate origins can retain their original distribution except for a consistency adjustment. The rounded \(\alpha_m\) remain distinct and nonzero at all sufficiently high precisions, and the repair does not require rounding the outputs back to one binary word.

## 6. Exact archived rational classification

Use the existing `erk-accuracy-geometric-continuum-holdout/tableaux.json.gz` (SHA-256 `d0b10032ca3aebe000e7956b2b0dc9a225a3a4a8f0384bcb9b1cc09b07967924`, pinned in the replay). This is a fixed set of 40 rational tableaux, orders 4–8, including published methods, research constructions, extrapolations, and rationalized order-four optimizer representatives. We rechecked their declared nominal conditions exactly. There are no new applications or ODE solves.

For each tableau and binary precision \(q=11,24,53,113\), round \(A\) and the reference \(b_0\) exactly, with no exponent clipping. Check increasing order grades by exact rational linear algebra, under four models: all output entries adjustable; original zero support fixed; all output entries adjustable with the whole intended \(R\) preserved; original zero support fixed with \(R\) preserved. Feasibility is certified by exact particular solutions and infeasibility by an exact left row relation with nonzero target. The last attainable order is capped at the declared nominal order. The results at the four tested precisions are:

| Maximum repaired order | Unrestricted output | Original zero support fixed | Unrestricted output, exact intended \(R\) |
|---|---:|---:|---:|
| 2 | 0 | 0 | 19 |
| 3 | 14 | 31 | 13 |
| 4 | 19 | 2 | 3 |
| 5 | 3 | 3 | 1 |
| 6 | 2 | 2 | 2 |
| 7 | 1 | 1 | 1 |
| 8 | 1 | 1 | 1 |

Only **5 of 40** regain their full nominal order in any of these models: classical RK4 and Euler extrapolation orders 5–8. All five do so even with original zero support and entire intended stability polynomial preserved. In the panel every unrestricted full stability polynomial is individually feasible. However preserving it on the original output support alone is impossible for 23 of 40 at \(q=11,53,113\), and for 24 of 40 at \(q=24\). The differing case is Butcher 5; this is a genuine precision-specific feasibility change. Among the six rationalized order-four optimizer representatives and the 3/8 rule, none recovers order four; the explicit structural explanation for 3/8 is in §3. Only classical RK4 has exactly stored \(A\) in this particular panel. We do not elevate these four precision samples to an eventual-phase classification for all methods: §2 states how one could certify that using each full rational phase period, which may be enormous.

These are unrestricted rational/real repairability diagnostics, not claims that a near-original, positive, or same-format output vector exists in every feasible case. Sections 2 and 4 show why those are genuinely stricter questions. The Euler family proof separately guarantees nearby repairs under its stated structure. No fitted score or empirical accuracy-ranking conclusion follows from the matrix rank census.

## Exact replay and materialization

Run `python -B verify.py` from this research packet (it reads the pinned neighboring `../erk-accuracy-geometric-continuum-holdout/tableaux.json.gz`, or accept its explicit path as the first argument). Only the Python standard library and exact fractions/integers are used. The replay verifies 640 archive feasibility systems, 560 exact left-row inconsistency certificates and 547 exact particular solutions; the compact `expected.json` retains all method/format maximum orders plus the SHA-256 of the complete exact rank/failure ledger, rather than duplicating a large transcript. It also checks 127 binary 3/8 formats, 65 exact primal/dual optimal relative-adjustment certificates, 63 nonvanishing-repair formats, four actual high-period divergent formats, and 35 Euler feature systems (1,765 exact paid tree coordinates and 91 nominal weights). These finite checks supplement the unrestricted mathematical proofs, without trajectory simulation.
