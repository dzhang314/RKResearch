# The actual low-degree reads in the same-clock two-late survivor

Use exactly the original ERK16 two-late chart and notation of the [conditional fold](../erk16-width26-maximal-nine-pairs-two-late-conditional-fold/README.md): real strictly explicit width 26, maximal midpoint \(f_8=11\), nine quadratic reverse-seed pairs (eighteen raw sites), and either \(r=8\) with pooled-dead origin pair or \(r=9\) without terminal overlap. The two actual late silent offseed rows \(j<k\) have common clock \(\delta\), nonzero \(\ell_j,\ell_k\), and \(K=\mathbb R(\ell_k e_j-\ell_j e_k)\subset F_5\). Here \(\ell\) is the actual annihilator of \(W_6=F_5+CF_5\) on the seven-dimensional silent axis span \(G\); \(F_5=\ker(\ell,\ell C)\) on \(G\). Write \(S\) for the other five silent offseed sites, all strictly before the first nonzero seed opening. There are no other silent offseed sites between the first two openings. Use rooted grade \(|\tau|-1\).

Let \(i_1,i_2\) be the actual first two distinct nonzero seed openings, with clocks \(a_1,a_2\), and \(w\) the genuine grade-six extra direction. The [two-opening proof](../erk16-width26-maximal-nine-pairs-second-debut-two-silent-axes/README.md) earns nonzero \(w\)-reads at both sites and \(F_6=W_6+\mathbb R w\). In the actual six-donor strict bank for \(i_1\), after handling at most one zero seed peer as below, the ranks of the original pure crops through grades two, three, four, five are exactly
\[
                                  (1,2,3,4).
\]
In particular if the whole original \(f_3=3\), then \(K\subset F_3\). Consequently in the nonzero-total case \(\ell_j+\ell_k\ne0\), a surviving first profile difference at grade three forces \(f_3=2\) and an actual one-clock quadratic defect. If there is no earlier same-clock anchor, a first difference at grade two additionally forces five distinct active old clocks and \(a_2=3a_1/4\). These are necessary restrictions, not a complete exclusion or an unanchored zero-total fold.

## 1. The top two crops and the actual receiving bank

Put \(\mu=\ell(C-\delta I)\) on \(G\). It vanishes on both late axes and is nonzero by independence of \(\ell,\ell C\). Projection \(\pi_S\) to the earlier five gives
\[
                              \pi_S F_5=\ker\mu|_{\mathbb R^S}.
\]
Indeed for any early \(x\) in the kernel, solve the one actual condition
\(\ell_j v_j+\ell_k v_k=-\ell|_S(x)\) on the late coordinates; owing to their common clock, the \(\ell C\) condition then follows. Thus the early rank of \(F_5\) is four.

The image of \(AW_6\) on the two original rows \(i_1,i_2\) has rank two. To see the exact source, take \(p=X(X-a_1)Q(X)\) with \(\deg Q\le1\), and its fixed scalar input on \(G\), zero elsewhere. It matches \(p(c)\) on the strict prefixes of both rows except for seed entries, which are zero by the two mask roots. The terminal is future. Adjust along \(e_j\), using \(\ell_j\ne0\), to land in \(W_6\) without changing either actual \(A\)-read. Since \(A p(c)-Jp(c)\in F_4\subset G\), both discrepancy reads vanish there. The remaining primitive map has rank two by the double roots at \(0,a_1\) and the simple root at \(a_2\) of any degree-at-most-four primitive in its kernel. This is a statement about \(AW_6\), not just about the containing rank of \(F_7\).

Now \(W_6/F_5\) has dimension one, while the two \(AF_5\) reads belong to the single line with values \(w_{i_1},w_{i_2}\) because \(AF_5\subset F_6\). Thus their image is a nonzero line, and its first-coordinate read is nonzero. In contrast \(AF_4\subset F_5\) vanishes at \(i_1\). The literal tap row of \(i_1\), restricted to \(S\), annihilates the early crop of \(F_4\) but not that of \(F_5\). (Every vector in either space is supported on \(G\); later axes are causally invisible.) In particular the early crop of \(F_4\) has rank at most three.

The strict bank for \(i_1\) contains \(S\), the literal origin and possibly its one clock-zero seed peer. Since \(F_5\subset G\), this peer has the same elementary weights as the literal origin through rooted size six. Redirect all its taps in the retained strict bank and its receiver tap to the earlier literal origin. This remains strictly causal and preserves all retained tree profiles through size six by induction on their child sizes, and the full receiver reads through size five. Normalizing the six-row bank and the receiver taps by \(a_1\ne0\) makes it a true ordinary order-five explicit tableau, by the unary-root test for each input tree. Normalizing multiplies each size-\(n\) defect generator by \(a_1^{-(n-1)}\), so does not change these crop spaces. Denote the normalized matrix and weights by \(B,\alpha\). Its literal origin defect entries are zero. For \(q\le4\), the cropped pure spaces \(U_q\) satisfy \(BU_q,C_0U_q\subseteq U_{q+1}\), where \(C_0\) is the normalized bank's clock matrix. The six-row stage profiles have not been assumed identical at the omitted peer beyond the paid size.

## 2. The middle ranks and the grade-three consequence

The rank of \(U_2\) is one. Its sole generator is the quadratic deficit \(g_2=Bc-c^2/2\) in normalized clocks. It is nonzero at the first nonzero bank clock \(\lambda\): that row has \(-\lambda^2/2\), and a nonzero bank clock is required by the actual scalar order-five moments.

If \(U_3=U_2\), then \(C_0g_2=\lambda g_2\) and \(Bg_2=0\); the latter follows from strict nilpotence on this invariant line. At every \(\lambda\)-row before a first other nonzero numerical clock, induction gives the same deficit \(-\lambda^2/2\). In fact \(Bg_2=0\) makes the sum of that row's taps into the preceding \(\lambda\)-rows zero, hence its \(Bc\) read zero. The same reasoning at a hypothetical first different nonzero clock makes its deficit nonzero, contradicting support at \(\lambda\). Therefore there could be only clocks \(0,\lambda\) in the normalized bank. The scalar order-five condition on the degree-four polynomial \(X^2(X-\lambda)^2\) gives zero quadrature and strictly positive integral, impossible.

There is also no rank plateau \(U_3=U_4\) of rank at least two. Such a space is \(B\)-invariant and its output under \(\alpha\) is zero by the actual order-five rooted conditions. The induced nilpotent matrix on the quotient of the six-dimensional bank has dimension at most four. Its fourth power is zero; thus \(\alpha B^4\mathbf1=0\), contradicting the tall order-five condition \(1/120\). Combined with the upper rank three of \(U_4\), the ranks are exactly \(2,3\) at grades three and four.

The kernel of the early crop on \(F_5\) is exactly \(K\), so \(f_3=3\) implies \(K\subset F_3\). For \(\ell_j+\ell_k\ne0\), if the first profile difference were at grade three in this case, the paid \(K\subset F_m\) fold with \(m=3\) would contradict width 26. A grade-three survivor with nonzero total therefore has \(f_3=2\). If the two original columns \(g=Ac-c^2/2\) and \(Cg\) were independent, they would span the whole \(F_3\). Agreement through grade two and the same clock give equality of both columns' reads at \(j,k\), contradicting a first difference in \(F_3\). Hence \(Cg=\lambda_0 g\), with \(\lambda_0\) the first nonzero original donor clock, so the genuine quadratic defect is supported on that one numerical clock.

## 3. A necessary \(E_2\) filter without an earlier anchor

Assume now that no retained raw before \(k\) has clock \(\delta\). Continue to use the original unnormalized clocks and put \(g=Ac-c^2/2\) and \(L=e_j^{\mathsf T}A-e_k^{\mathsf T}A\). The exact \(E_2\) comparisons are
\[
  \Delta g=Lc,\qquad
  \Delta(Ac^2-c^3/3)=L(c^2),\qquad
  \Delta(Ag)=L(Ac)-\tfrac12L(c^2),
  \qquad \Delta(Cg)=\delta\,\Delta g .
\]
Here \(\Delta\) is the literal \(j-k\) read and \(L\mathbf1=0\). The four pure columns shown span \(F_3\), and \(E_2=\operatorname{span}(\mathbf1,c,c^2,Ac)\); thus annihilating \(E_2\) by \(L\) is exactly vanishing of the grade-two and grade-three contrasts, not just a scalar primitive condition.

On the earlier five silent raws, call a clock active if some actual \(\mu_i\ne0\) there. The actual moments \(\mu(C^qg)=0\) for \(0\le q\le3\) are paid by \(C^qg\in F_{2+q}\subset F_5\). The moments \(\mu(C^q g^2)=0\) for \(0\le q\le1\) are paid by \(g^2\in F_4\) and its first mark in \(F_5\). Each sum uses only the early five raws because \(\mu\) vanishes on both late axes.

If there are at most four active clocks, the first four moments force every \(\mu g\)-pool to be zero. Its vanishing at an active singleton implies \(g_i=0\) on that active raw. Consequently a nonzero \(\mu g^2\)-pool requires at least two active raws at its clock, so there are at most two such clocks among the five physical raws. The two square moments force these pools to vanish too. As no early clock equals \(\delta\), the identity \(\ell_i=\mu_i/(c_i-\delta)\) now gives \(\ell|_S(g)=\ell|_S(g^2)=0\). The original \(\ell(g)=\ell(g^2)=0\) then gives on the pair
\[
         \ell_j g_j+\ell_k g_k=0,\qquad
         \ell_j g_j^2+\ell_k g_k^2=0.
\]
If the total is zero, the first equality gives \(g_j=g_k\); otherwise both values are zero (substitute the first equality into the second using \(\ell_j\ell_k\ne0\)). Thus \(Lc\ne0\) requires five distinct active clocks on the five early raws.

At five distinct active clocks \(x_i\), the row \(\nu_i=\mu_i g_i\) is nonzero because the first nonzero original donor has \(g_i=-c_i^2/2\ne0\) and itself has \(\mu_i\ne0\). Its four moments make it a nonzero barycentric row; in particular all five entries are nonzero. The row \((\mu_i g_i^2)_i\) lies in the three-dimensional nullspace of the constant and linear moments. That entire nullspace is \((\nu_i H(x_i))_i\) with \(\deg H\le2\), by the four moments of \(\nu\) and the distinctness of the five clocks. Hence the actual \(g_i\) equal \(H(x_i)\) on all five early raws, with \(H\) nonzero of degree at most two.

At the first and second nonzero seed openings, the true \(A(C^t g)\) reads vanish for \(t=1,2\) because their grades \(3+t\) are at most five and \(F_5\subset G\). The scalar input \(X^t H\) has degree at most four, so its actual primitive is exact at each of these receivers. The only possible earlier seed input at the first is clock zero and is killed by \(X^t\). Thus \(J(XH)(a_1)=J(X^2H)(a_1)=0\). After the change \(X=a_1 Y\), these two moments force
\[
                  H(X)=\kappa(X^2-6a_1X/5+3a_1^2/10),\qquad
                  \kappa\ne0 .
\]
Indeed the displayed quadratic satisfies both moments by integrating monomials, and the two linear functionals are independent on degree at most one by the positive integral with weight \(Y\) on \([0,1]\). The change of variable is valid also for \(a_1<0\).

There is no silent offseed row between the first and second openings in the two-late chart. The only possible additional seed inputs are the actual prior raws at \(a_1\) and at zero. If \(T\) is the true sum of taps of the second row into the prior \(a_1\)-raws, then \(J(X^tH)(a_2)=T a_1^t H(a_1)\) for \(t=1,2\), with no claim about the individual taps. Eliminating \(T\) without division gives
\[
               0=J\bigl(X(X-a_1)H\bigr)(a_2)
                 =\frac{\kappa}{20}\,a_2^2(a_2-a_1)^2(4a_2-3a_1).
\]
Because \(a_2\) is distinct and nonzero, \(a_2=3a_1/4\). No sign, spacing, or ordering by numerical value of the seed labels is used.

For the zero-total case with no anchor, five distinct active clocks actually force \(m=2\). For \(\Omega(X)=\prod_{i\in S}(X-x_i)\), the barycentric row satisfies \(\nu_i=\eta/\Omega'(x_i)\), \(\eta\ne0\). Since \(\delta\) avoids the five roots, the elementary partial fraction identity gives \(\ell|_S(g)=\sum_i\nu_i/(x_i-\delta)=-\eta/\Omega(\delta)\ne0\). Then \(\ell(g)=0\) and \(\ell_j=-\ell_k\ne0\) imply \(g_j\ne g_k\). This direction is a grade identification, not an exclusion of zero total.

For an actual \(f\in F_3\), only \(\mu(C^q f)=0\) through \(q=2\) follows by the same marks. Its square is in \(F_6\cap G=W_6\) and therefore has the one paid \(\ell\)-moment. But \(C f^2\) is only earned in \(F_7\), not in \(W_6\), so there is no automatic \(\mu\)-moment on this square. In particular the argument on repeated early pools cannot be applied to claim \(L(c^2)=L(Ac)=0\). The five-distinct grade-two filter, the nonzero-total one-clock grade-three restriction and the unanchored zero-total questions are distinct; none broadens the result to one late axis or changes the stage-count bound.
