# The entire first nine original rows and four successive interior scores at thirteen abscissae

**Theorem.** In the real neutral aligned full-spread late-surplus nineteen-stage order-twelve chart with one head-length-one adjoint escape, a single-clock second adjoint and thirteen distinct numerical abscissae, the first nine **physical** stage abscissae, in order, must be
\[
                        0,\ f,\ s,\ 2s,\ 2s,\ sx,\ sx,\ sy,\ sb .
\]
Here \(f=c_2\) is the pure dirty abscissa, \(s\ne0\) is the first nonzero clean abscissa, and \(1,2,x,y,b\) are the five pairwise distinct nonzero normalized clean nonfixed abscissae. At both repeated abscissae in this list the two physical cubic values differ. Stages **10,11,12,13 are four distinct interior Lobatto abscissae**, each individually truthful through grade six and carrying its fibre's entire nonzero compensated ordinary weight. Every fixed abscissa has just one nonzero compensated ordinary weight. All four adjoint pivot rows occur after stage 13. This proof assumes neither a minimal donor nor any sign of individual tableau coefficients. It does not exclude the stated candidate chart or improve the unrestricted 19–20 interval.

By the [early two-cubic theorem](../erk12-late-surplus-one-adjoint-thirteen-last-secondary-cubic-exclusion/README.md), all positive fixed abscissae have local rank one and are individually truthful. The nonfixed cubic disagreements are at \(2,x\), both before the fourth distinct nonzero clean abscissa. Normalize \(z=c/s,\ Z=C/s,\ L=A/s\). Use the actual input \(\mathbf S\) of that theorem, with scalar model \(B(X)=X^2(X-2)^2/4\), and \(\mathbf U=L\mathbf S\). The latter vector vanishes on each of the two cubic classes at \(x\): all preceding \(S\)-values are zero up to the first representative of the second cubic class, since only \(0,1,2,x\) occur cleanly and the first \(x\) is aligned. The two evaluated classes span that fibre, and both classes at 2 also have \(U=0\). Likewise \(U=0\) on origin, dirty and normalized 1. Write \(Y\ne0\) for the first positive fixed physical row in normalized coordinates.

We must prove that **two** more nonfixed clean labels appear before this row, not just one. Suppose at most one, called \(y\). With none, all prior \(U=0\), immediately impossible. With one, form the actual quartic input \(\mathbf Q\) by taking \(Q(z_i)\) on clean stages and zero on dirty stages, where
\[
                        Q(X)=X(X-1)(X-2)(X-x).
\]
This has scalar model \(Q\): subtract \(Q(f/s)\mathbf d/d_f\) from the polynomial evaluated on the actual abscissae. All earlier nonzero entries of \(\mathbf Q\) are therefore on the one rank-one label \(y\). The vector \(L\mathbf Q\) is zero at its first representative, hence throughout \(y\). It is likewise zero at both earlier representatives of \(2,x\), and on the initial origin, dirty and 1 profiles. There is no remaining predecessor on which \(L\mathbf Q\) can be nonzero. Thus \(L^2\mathbf Q\) vanishes at \(Y\).

Let \(I_T(Y)=\int_0^Y T(t)\,dt\). Truthfulness gives \(I_{I_Q}(Y)=0\); because \(\mathbf Q\) on predecessors is supported just at \(y\), it also gives \(I_{XQ}(Y)=yI_Q(Y)\). Integration by parts gives
\[
                  0=I_{I_Q}(Y)=YI_Q(Y)-I_{XQ}(Y)=(Y-y)I_Q(Y).
\]
Since \(Y\ne y\) and \(Q(y)\ne0\), the total coefficient from \(Y\) to all predecessors at \(y\) is zero. But \(\mathbf U\) is constant there by rank one and zero on every other predecessor. Hence \((L\mathbf U)_Y=0\), contradicting truthfulness:
\[
                I_{I_B}(Y)=Y^4((Y-3)^2+1)/120>0 .
\]
This uses actual values on physical rows, including possible cancelling signed taps, not termwise vanishing of the coefficients to \(y\).

Both \(y\) and \(b\) must now have appeared before the first positive fixed stage. The nine indicated dirty/clean profiles are distinct physical rows. In addition the six positive fixed labels each need a nonzero compensated score, none among those nine. There are four distinct zero-compensated pivot stages (the second adjoint and its three localized advances), which all precede the second distinct nonzero compensated clock in **reverse** order; the first two such scored clocks are distinct *interior* nodes by the [original adjoint support theorem](../erk12-nineteen-aligned-resonant-adjoint-support/README.md#the-exact-third-clock-primitive-at-q1). Since the five distinct interior labels occur with nonzero scores after the nine and all four pivots precede that second score in reverse, all four pivots are also after the nine in physical order. This gives \(9+6+4=19\), with no room for additional stages. In particular the nine profiles are exactly rows 1–9, in the order forced above, and no positive fixed label can have two compensated scoring stages. The fixed origin's compensated weight is on the literal first stage by the same adjoint support theorem. No nonfixed stage carries a compensated score.

Now each fixed label has just one scored stage. In forward order the second distinct reverse interior score is the fourth of the five interior scores. All four pivots physically follow it, and the endpoint 1 has its unique compensated score at stage 19. Thus stages 10–13 are precisely the first four distinct scored interior stages, with no intervening rows. The last six consist of the fifth interior score, four zero-score pivots and the endpoint. Pivot abscissae can repeat some earlier abscissae; no assertion that all numerical fixed fibres are literal singletons is made. This is a written original-tableau argument with an exact polynomial check, not a new Lean proof.
