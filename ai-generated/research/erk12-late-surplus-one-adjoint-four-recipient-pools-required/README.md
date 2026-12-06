# Every interior compensated donor needs at least four recipient abscissae

**Theorem.** Consider a putative real nineteen-stage order-twelve explicit Runge--Kutta tableau in the neutral aligned, full-spread late-surplus chart with one head-one adjoint escape and the original second adjoint supported at one numerical clock. For **each interior fixed donor abscissa**, the genuine extracted compensated row has nonzero pooled scalar weight at **at least four distinct recipient abscissae**. Pooling means summing that row's actual coefficients over all original stages with the specified numerical abscissa. This is a restriction on every donor in the stated chart, not an exclusion of the full chart or an improvement to the unrestricted real ERK12 interval of 19--20.

For an interior donor \(t>0\), the extracted row integrates ordinary polynomials through degree five on \([0,t]\), up to the fixed nonzero normalizing scale used throughout. Fewer than three recipient nodes are impossible: the square of the product of their distinct linear factors has degree at most four, vanishes on all of them, and has strictly positive integral. At exactly three nodes the scalar rule is the three-point Gauss rule: its monic nodal cubic is orthogonal on \([0,t]\) to all quadratics, and exactness on quadratic cardinal polynomials then fixes the weights, proportional to \(5,8,5\). We exclude this last possibility.

## A nontruthful positive fixed label must exist besides the donor

By the [full twelve-clock exclusion and earlier clock counts](../erk12-late-surplus-one-adjoint-twelve-minimal-donor-exclusion/README.md), exactly three recipient nodes force eleven numerical abscissae, with three nonfixed clean abscissae precisely the donor's Gaussian triple \(G\), a pure half clock for the dirty class, and the seven fixed Lobatto abscissae. The [positive fixed-partner exclusion](../erk12-late-surplus-one-adjoint-eleven-positive-fixed-second-exclusion/README.md) leaves only the pair \(e=t,\ s=t/2\); the alternative \(e=1,s=1/2\) needs two positive fixed cubic-varying labels. Besides \(t\), there cannot be a positive fixed label whose clean cubic varies.

Take the first *distinct* positive fixed label \(Y\ne t\) in actual stage order. It must occur: all seven fixed abscissae carry nonzero mass. Its prior clean abscissae belong to \(0,G,t\), even if the origin or \(t\) has had several profiles, or \(t\) has not occurred yet. If it were individually truthful, its total dirty coefficient would be zero, and its scalar quadrature would integrate every polynomial of degree at most five exactly. The nodal polynomial
\[
                    x(x-t)\prod_{g\in G}(x-g)
\]
vanishes at all its prior clean abscissae. But its integral to \(Y\) is nonzero for every positive fixed \(Y\ne t\). The checker verifies all 30 pairs of donors and positive endpoints, including the five Gaussian zeros at \(Y=t\). Thus this positive fixed \(Y\), denoted below by \(R\), has a nontruthful original row and its fibre cannot be of rank one. Its cubic is constant by the previous theorem, and zero by its fixed mass.

The rank count now has no slack. There are eleven labels and total local rank fifteen. The fixed resonance \(e=t\) has rank three; the just found \(R\ne t\) has rank at least two, and [a second clean cubic disagreement](../erk12-late-surplus-one-adjoint-small-clock-two-clean-cubics/README.md) is required. It is neither \(e\) nor \(R\), and cannot be positive fixed. Hence there is **exactly one** such partner, either the origin or one of the Gaussian nodes; its rank is two, as is \(R\)'s. Every other fibre has rank one, including the dirty fibre. At \(R\) the only possible variation is in \(\chi\), since \(d=v=0\) there.

## The partner cannot be the origin

On the rank-two fixed origin the cubic takes only zero and one nonzero value; every defect is proportional to it. Use normalized \(z=c/s,Z=C/s\), \(u=(Z-2I)v\), \(B=z^2(z-2)^2/4\), \(J=5I_B/4\) and \(k=\chi+(Z+7I)u/4\). Stop at the first of: a truthful positive fixed row; a resonance read with \(\chi\ne1/3\); or a read at \(R\) with \(\chi\) different from its first value there. A truthful positive fixed row exists because the remaining positive fixed fibres have rank one. Before stopping there are at most the five positive labels \(G,t,R\), each with one \((u,\chi)\)-profile: the many possible pre-stop resonance cubics all have \(u=0,\chi=1/3\). The dirty mark vanishes. The changed origin cannot occur before the fourth distinct positive label by the original three-node cubic and four-node quartic identities. The [five-profile rank identity](../erk12-late-surplus-one-adjoint-twelve-fixed-cubic-rank-alternative/README.md#the-common-first-departure-argument) therefore gives \(k=J\) throughout the prefix: after four aligned distinct positive classes, the only possible additional profiles are the fifth positive label and the changed origin, at different abscissae.

The corrected sixth-grade primitive \(T\) of \((J,k)\) now equals \(I_J(z)>0\) at any positive stopping row. It rules out a truthful stop, and its restriction \(T=\chi\) on the entire resonance gives \(\chi=I_J(2)=1/3\) there. If stopping at a changed \(R\)-profile, both its first and current values of \(T\) are the same nonzero \(I_J(R/s)\). On that fibre \(d=v=0\), so \(T\) is a fixed scalar multiple of \(\chi\); this scalar is nonzero and the two marks must agree. No stop is possible.

## The partner cannot be Gaussian either

Let \(P\in G\) be the second cubic-varying label, put \(h=P/s\), and take the genuine fifth-grade vector
\[
                       g=(Z-hI)(Z-2I)v .
\]
It kills the entire varying fibres of \(P\) and \(t\), all dirty stages, and every other fixed stage (its cubic is zero), including every profile of \(R\). It is therefore **constant on all numerical fibres** and supported on just the two ordinary Gaussian labels \(a,b\) of \(G\setminus\{P\}\). Both values are nonzero: \(g,Zg\) are independent, since they are independent polynomials of degrees two and three multiplying the cubic and the four original cubic marks are independent in the full-spread sixth-grade space. A vector supported on at most one numerical abscissa is proportional to its clock multiple (or zero). This also covers \(P=s\).

By the donor's true fifth-grade zero moment, \(\omega_a g_a+\omega_b g_b=0\). Now choose the first positive fixed label \(Y'\notin\{t,R\}\). It is individually truthful. Before this stage all scalar clean abscissae belong to the six distinct nodes \(0,G,t,R\), and the total dirty incoming coefficient is zero. Let \(\rho_j\) be the integral on \([0,Y']\) of the cardinal polynomial of \(j\) on these six nodes. These are the unique pooled scalar coefficients, counting missing or unused nodes by zero. Since \(g\) is constant on whole fibres, the same row gives \(\rho_a g_a+\rho_b g_b=0\), and consequently
\[
                            \rho_a\omega_b-\rho_b\omega_a=0 .
\]
For the five donors, five choices of positive fixed \(R\ne t\), four choices of positive fixed \(Y'\notin\{t,R\}\), and all three pairs of Gaussian nodes, **all 300 cross-products are nonzero** at the common split place above \(10{,}000{,}019\). All denominators are units. Thus none can vanish on the corresponding characteristic-zero abscissae. Contradiction.

Both possible last eleven-clock allocations have now been excluded. In conjunction with the earlier exclusions at the higher clock counts, this completes the three-recipient-pool case without imposing rationality, positivity of individual RK coefficients, or any free-amplitude approximation.
