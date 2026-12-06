# A minimal interior donor requires a fixed abscissa with varying clean cubic

**Theorem.** In the real nineteen-stage neutral aligned, full-spread late-surplus chart with one head-one adjoint escape and a single-clock second adjoint, suppose an interior compensated donor has exactly three nonzero pooled recipient abscissae. At some **fixed numerical abscissa** the normalized cubic defect takes different values on two actual clean stages. This is a necessary condition on a surviving chart, not a construction or an unrestricted nineteen-stage exclusion.

The [finite catalogue](../erk12-late-surplus-one-adjoint-fixed-resonance-free-clock-exclusion/README.md) has a fixed changing clean fibre in every eleven-clock case. In twelve clocks [at least two](../erk12-late-surplus-one-adjoint-small-clock-two-clean-cubics/README.md) clean fibres vary in the cubic. [Precisely two cannot both be nonfixed](../erk12-late-surplus-one-adjoint-small-clock-two-nonfixed-cubics-exclusion/README.md). We exclude the only remaining counterexample: three changing clean fibres, all nonfixed. The local dimensions of the sixth-grade features sum to fifteen; equality forces those three fibres each to have dimension two and the nine remaining numerical fibres to have dimension one. A fourth changing fibre is impossible. The clock of stage two is purely dirty, with both normalized cubic and fifth-grade mark zero. Every fixed fibre is clean, one-dimensional and individually truthful, since its fixed weights have nonzero mass and annihilate all sixth-grade defects.

## A fifth-grade defect constant on every numerical fibre

Write \(s\) for the first nonzero clean abscissa, \(e=2s\) for the first cubic disagreement, \(z_i=c_i/s, Z=C/s, L=A/s\). Use the original normalized cubic \(v=A d/(fs^2)\) at dirty clock \(f=c_2\) and fifth-grade mark \(\chi=LZv+4v/3\). Since the initial cubic at \(s\) is nonzero, \(s\) is nonfixed, as is \(e\). In physical units the four nonfixed clean labels form the set \(N=G\cup\{K\}\), with \(G\) the three Gauss points on \([0,t]\) of the interior donor \(t\). Either \(e\in G, K=s=e/2\), or \(s\) is an outer Gauss point and \(K=e=2s\). The interior half-clock parameter does not enter the following computations.

The three varying labels are \(e,H,B_0\), with the naming of the last two to be specified below. At each its clean restrictions of \(1,v\) span all sixth-grade restrictions; in particular \(\chi\) is affine in \(v\). Interpolate the three affine **slopes** by a quadratic \(\beta\) at the normalized abscissae. The original fifth-grade defect
\[
                         \psi\coloneqq\chi-\beta(Z)v
\]
is therefore constant on every numerical fibre. It vanishes on fixed and dirty fibres. At the two observed early \(e\)-classes one has different \(v\) but the same \(\chi=1/3\), so \(\psi_e=1/3\).

The original fixed marker \(m=F(\mathbf c)-\mathbf e_{19}\), \(F(x)=x(132x^5-330x^4+300x^3-120x^2+20x-1)\), is a sixth-grade defect and the last abscissa is \(1\). Its clean representation is \(vQ_3(Z)+\chi D_1(Z)\) with degree bounds three and one. Absorb \(\beta D_1\) into the cubic. The marker is constant on each changing nonfixed label but \(v\) is not. Thus the modified cubic vanishes at those three labels and a single affine polynomial \(D\) obeys
\[
                   F(x)=D(x/s)\psi_x\qquad(x=e,H,B_0).
\]
All three left-hand sides are nonzero.

## The first two positive fixed labels

At an individually truthful fixed row the total dirty input coefficient is zero, and its clean incoming scalar quadrature integrates every polynomial of degree at most five exactly over the interval ending at its abscissa. It also annihilates every fifth-grade defect. Let the first positive fixed label be \(Y\). Its clean predecessors are drawn only from \(0,N\). The polynomial \(P(x)=x\prod_{a\in N}(x-a)\) must therefore have zero integral on \([0,Y]\). For the five actual interior donor choices and five scale choices, the checker finds the unique possible positive fixed \(Y\) is \(t\). (At \(t\) this vanishing just expresses the Gaussian rule.) Choose the *next distinct* positive fixed label, now denoted \(Y\ne t\). The eligible clean predecessors have at most the six numerical abscissae \(0,N,t\); missing, repeated, and unused stages are allowed. Pooled scalar weights are uniquely the integrals \(\rho_a\) on \([0,Y]\) of the Lagrange cardinal polynomials on these six nodes.

Write \(\omega=(5,8,5,0)\) on the three ordered Gaussian nodes and \(K\). Since \(\psi\) is constant by fibre and vanishes at fixed and dirty stages, the original donor and the truthful row at this second positive fixed label both give
\[
                   \sum_{a\in N}\omega_a\psi_a=0,
                   \qquad \sum_{a\in N}\rho_a\psi_a=0.
\]
The donor may have nonzero coefficients at individual non-Gaussian stages with zero pooled weight: constancy of \(\psi\) is precisely why those do not contribute.

## The first departure fixes the missing scalar

Put \(u=(Z-2I)v\), \(B(z)=z^2(z-2)^2/4\) and \(J(z)=5\int_0^z B(x)\,dx/4\). Before the first positive fixed stage there must be a clean mismatch \(u_i\ne B(z_i)\): otherwise the truthful fixed row at \(t\) would both annihilate \(u\) and integrate the nonnegative nonzero polynomial \(B\) on \([0,t/s]\). Here \(s>0\). The origin is truthful, and the factor \(Z-2I\) precludes a mismatch at \(e\). At the first mismatch only four distinct nonzero clean labels can yet be present, all in \(N\). The [cubic and quartic nodal identities](../erk12-late-surplus-one-adjoint-solitary-six-clean-closure/README.md#consequence-for-the-remaining-thirteen-clock-profiles) force alignment on first occurrence through the fourth such label whenever every earlier input is still aligned. Therefore this is a **repeat with a different cubic**: call its physical label \(H\). At both the earlier and the newly mismatching class, the predecessors had \(u=B\) on clean stages. The [actual normalized moment identity](../erk12-late-surplus-one-adjoint-thirteen-minimal-donor-exclusion/README.md#the-original-scalar-moments-relate-the-two-departures) gives
\[
                 \chi=J(h)-(h+7)(h-2)v/4,\qquad h=H/s.
\]
These are two different cubic values on the same rank-two fibre, hence \(\psi_H=J(h)\ne0\). In particular
\[
             D(2)=3F(e),\qquad D(h)=F(H)/J(h).
\]
Writing \(b=B_0/s\) for the third changing label, the marker requires \(D(b)\ne0\), \(\psi_{B_0}=F(B_0)/D(b)\). Let \(A_0\) be the unique ordinary label of \(N\). Eliminating its unknown constant from the two actual zero moments gives the necessary identity
\[
                 \sum_{a=e,H,B_0}(\rho_{A_0}\omega_a-\omega_{A_0}\rho_a)\psi_a=0.
\]

This identity fails for **all 750** choices: five donors, five scales per donor, five possible non-donor positive fixed successors, and six ordered assignments of the three remaining labels to \(H,B_0,A_0\). The replay evaluates only algebraic constants, not sampled continuous stage coefficients. At the common place above \(10{,}000{,}019\), all five interior fixed roots are simple, the Gaussian quadratic splits, all interpolation and marker denominators are units, and all 750 residuals have nonzero reduction. Every genuine characteristic-zero clock tuple maps to one of the enumerated choices, including interchange of the outer Gauss points. Zero in characteristic zero would reduce to zero. This rules out the three-nonfixed case and proves the theorem.
