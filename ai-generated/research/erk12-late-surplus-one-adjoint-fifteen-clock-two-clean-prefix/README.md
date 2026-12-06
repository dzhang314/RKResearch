# A positive quartic forces two clean predecessors at fifteen clocks

**Theorem.** In the neutral, aligned, full-spread late-surplus nineteen-stage real chart with the head-one single adjoint escape, single-clock second adjoint and fifteen distinct abscissae, the first **positive fixed** stage has at least two distinct **nonzero clean** predecessor abscissae. Here clean means its forward quadratic stage defect is zero. The signs of the nonfixed abscissae are unrestricted. Consequently there are exactly five or six dirty abscissae. If an interior compensated donor has just four recipient pools, there are **exactly five** dirty abscissae and three nonfixed clean ones.

Furthermore, if such a four-recipient rule uses two fixed and two nonfixed nodes, then at least one of the other clean abscissae must occur before the first positive fixed stage: its only nonzero clean predecessors cannot be a subset of those two particular nonfixed nodes. None of these prefix assertions presumes numerical positivity of tableau coefficients.

## An unconditional determinant with no real roots

At fifteen distinct abscissae all features through grade six are constant on each numerical fibre; fixed stages are individually truthful. The [original dirty support theorem](../erk12-late-surplus-one-adjoint-fifteen-clock-pole/README.md#the-forward-defect-on-a-maximal-clock-set) gives at least five dirty numerical labels, all nonfixed. Hence the three independent columns \(d,Cd,C^2d\) span the rank-three \(F_4\); the square \(d^{\odot2}\) belongs to it. On the dirty labels, therefore, \(d_i=P(c_i)\) for a single nonzero polynomial \(P\) of degree at most two. Here \(P\ne0\) since \(d_2=-c_2^2/2\ne0\).

Let \(I_j(z)=\int_0^z x^jP(x)\,dx\). The genuine defects
\[
                AC^j(P(\mathbf c)-d)-I_j(\mathbf c)\in F_{j+3}
                       \quad (1\le j\le3)
\]
are the [original clean-input moment equations](../erk12-late-surplus-one-adjoint-fifteen-clock-gauss-exclusion/README.md#a-reduced-set-of-actual-stage-equations), independent of the number of dirty labels. The left input vanishes at every dirty stage and at the origin. The grade-four residual vanishes on **every clean** target; all three residuals vanish on individually truthful fixed stages.

Write \(Y\) for the first positive fixed abscissa. If it has no nonzero clean numerical predecessor, \(I_1(Y)=I_2(Y)=I_3(Y)=0\), impossible since they would give \(\int_0^Y xP(x)^2\,dx=0\). If there is just one such abscissa \(a\), the grade-four identity at its first occurrence gives \(I_1(a)=0\). The three true equations at \(Y\) give \(I_2(Y)-aI_1(Y)=I_3(Y)-aI_2(Y)=0\), since all contributing clean input comes from that single label. They do not require its coefficient or \(P(a)\) to be nonzero.

Rescale \(Y\) to 1, set \(z=a/Y\ne0\) and use the nonzero quadratic-or-lower \(P(Yx)\). In its three coefficients the first row, divided by \(z^2\), has entries \(z^i/(i+2)\), \(i=0,1,2\). The other rows have entries \(1/(i+3)-z/(i+2)\) and \(1/(i+4)-z/(i+3)\). Their determinant, multiplied by 43,200, equals
\[
 150z^4-420z^3+435z^2-200z+36
 =150(z^2-7z/5+9/20)^2+6(z-11/12)^2+7/12 .
\]
This is positive for every real \(z\). Thus the first fixed stage needs at least two distinct nonzero clean abscissae. They are necessarily nonfixed. Of eight nonfixed labels, at most six can be dirty.

## If the two known nodes of a four-pool donor were the only clean predecessors

A four-recipient donor has one fixed and three nonfixed recipients, or two fixed and two nonfixed; all of its recipients are clean, by the [quartet theorem](../erk12-late-surplus-one-adjoint-fifteen-clock-four-pool-uniqueness/README.md). In the former case three nonfixed clean labels are already required. Consider the latter, with fixed recipient pair \(c,d\), and let \(a,b\) be the two nonfixed recipients in the order of their first appearances. They are exactly the roots of the specified monic quadratic \(Q\) from that theorem, for fixed pair \(c,d\) and donor \(t\). Suppose \(a,b\) are the only nonzero clean points before the first positive fixed row \(Y\).

On every clean label \(F_5\) is the span of the restriction of one genuine fifth-grade defect \(h\): its other four independent generators are \(d,Cd,C^2d,C^3d\). Since \(F_6=F_5+CF_5\), the fixed marker on a nonfixed clean \(w\) is \(F(w)=(\alpha+\beta w)h(w)\), with \(F(w)\ne0\); in particular \(h_a,h_b\ne0\). The extracted donor kills \(h\), the two fixed recipients have \(h=0\), and all features are fibrewise constant. Therefore its nonzero scalar recipient weights satisfy \(\omega_a h_a+\omega_b h_b=0\). Apply the clean-input moment equations above on the first \(a,b\) and on \(Y\). At \(a\) there are no prior nonzero clean inputs. At \(b\) only \(a\) can contribute. On clean targets the grade-five residual is \(\lambda h\) for one constant \(\lambda\), while on the fixed target all residuals are zero. Eliminating \(\lambda\) and the pooled incoming coefficients gives
\[
 \begin{split}
  I_1(a)&=0,\\
  \omega_b[I_2(b)-aI_1(b)]+\omega_a I_2(a)&=0,\\
  I_3(Y)-(a+b)I_2(Y)+abI_1(Y)&=0 .
 \end{split}
\]
These are three linear equations on the coefficients of \(P\). They must have zero determinant.

Here the weights are fixed by interpolation, not free parameters. For \(P_2=(x-c)(x-d)\) let \(\mu_j=\int_0^t x^jP_2(x)\,dx\). Up to a single common nonzero scalar, the two cardinal-polynomial integral weights are \((\mu_1-b\mu_0)P_2(b)\) and \(-(\mu_1-a\mu_0)P_2(a)\). The sign difference comes from the two opposite node differences. Using these unnormalized weights, construct the displayed determinant as a polynomial in \(a\), set \(b=-[x]Q-a\), and reduce modulo monic \(Q(a)\) at the common fixed-field place. All 630 cases (five interior donors, 21 fixed pairs, six positive fixed endpoints) have gcd one with \(Q\). This allows either chronological order of the two quadratic conjugates: even if the quadratic splits, **neither** residue root is a zero. The actual roots are integral at an extension of the place because the monic coefficients have unit denominators; no genericity of \(P\) is assumed.

If only two nonfixed clean points existed, both would be these recipients and the first part of the theorem would put both before \(Y\), precisely the discarded case. Thus any four-pool donor forces three nonfixed clean points and, by the lower bound of five dirty, exactly five dirty points. This is a written argument with a symbolic sum-of-squares identity and exact polynomial arithmetic, not an unrestricted stage-bound change.
