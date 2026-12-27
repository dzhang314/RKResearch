# Certified local error dominance for dissipative linear systems

## The result

For the DVERK 6(5) embedded pair, let \(\boldsymbol y_+\)
and \(\widehat{\boldsymbol y}_+\) denote the primary and companion
outputs respectively, computed in exact arithmetic for a step of
length \(h\) from \(\boldsymbol y\) on \(\boldsymbol y'=L\boldsymbol y\).
For every finite-dimensional matrix \(L\) with \(L+L^*\preceq0\)
and every \(h\ge0\),
\[
 \|\boldsymbol y_+-e^{hL}\boldsymbol y\|_2
 \le \|\boldsymbol y_+-\widehat{\boldsymbol y}_+\|_2.
\]
Normality and absolute stability of the particular step are not
required. This is a local exact-arithmetic certificate, not
a nonlinear, roundoff or adaptive efficiency guarantee.

In contrast, the other seven published embedded pairs in the
archived eight-pair comparison fail this guarantee already
for scalar or two-dimensional constant linear systems. Five
fail on the negative real axis, as certified in the preceding
coverage study. Fehlberg 5(4) and Verner 8(7) fail on strictly
dissipative real two-dimensional rotations **even when both
outputs are absolutely stable**, as shown below.

## A sufficient polynomial condition

The DVERK identity belongs to a general sufficient family.
Suppose the primary stability polynomial and the difference
between primary and companion stability polynomials are
\[
 \begin{aligned}
 R(z)&=\sum_{j=0}^{m}\frac{z^j}{j!}
                 +\frac{z^{m+1}}{a\,m!},\\
 D(z)&=\frac{z^m(z-\delta)}{a\,m!},
 \end{aligned}
 \qquad m\ge2,\quad 0<a\le2m-1,\quad\delta\ge0.
 \tag{1}
\]
Then the same Euclidean error dominance holds for every
dissipative matrix. This is a sufficient condition on the
polynomials; it does not assert that every such pair is
realizable with prescribed full RK order conditions.

**First, bound the scalar error quotient on the left half-plane.**
Define
\[
 \begin{aligned}
 g(t)&\coloneqq a(1-t)^m,\\
 F(z)&\coloneqq\int_0^1g(t)e^{tz}\,dt .
 \end{aligned}\tag{2}
\]
The integral Taylor remainder gives the analytic extension,
including at \(z=0\), of
\[
 H(z)\coloneqq\frac{R(z)-e^z}{D(z)}
    =\frac{z}{z-\delta}(1-F(z)).
 \tag{3}
\]
When \(\delta=0\), cancel the factor \(z\).
On the imaginary axis let
\[
 r(s)\coloneqq\int_0^{1-s}g(t+s)g(t)\,dt,\qquad
 f(s)\coloneqq g(s)-r(s) .
 \tag{4}
\]
By expanding the squared modulus and using symmetry of the
autocorrelation integral,
\[
 2\operatorname{Re}F(iy)-|F(iy)|^2
     =2\int_0^1 f(s)\cos(ys)\,ds.
 \tag{5}
\]
It suffices to prove that this cosine transform is nonnegative.
Since \(g(1)=g'(1)=0\), differentiating twice introduces no
boundary terms. For \(0\le t\le1-s\) and \(s<1\),
\[
 \frac{1-s-t}{1-s}\le 1-t,
 \qquad
 0\le r''(s)\le g''(s)\int_0^1 a(1-t)^{2m-2}\,dt
      =\frac{a}{2m-1}g''(s).
 \tag{6}
\]
Thus \(f''\ge0\), with \(f(1)=f'(1)=0\).
It follows that
\[
 \begin{aligned}
 \int_0^1f(s)\cos(ys)\,ds
 &= \int_0^1 f''(u)
      \left(\int_0^u(u-s)\cos(ys)\,ds\right)du\\
 &=\int_0^1 f''(u)\frac{1-\cos(yu)}{y^2}\,du\ge0,
 \end{aligned}\tag{7}
\]
where the quotient is \(u^2/2\) at \(y=0\).
Equations (5)–(7) imply \(|1-F(iy)|\le1\).
Integration by parts shows \(F(z)=O(1/|z|)\) uniformly in
the closed left half-plane. Apply the maximum modulus principle
to \(1-F\) on growing left half-disks to extend the bound
to every \(z\) with \(\operatorname{Re}z\le0\).
Finally, \(|z|\le|z-\delta|\) there, so \(|H(z)|\le1\).

**Second, transfer the scalar inequality to matrices without
assuming normality.** Set
\[
 Z\coloneqq hL,\qquad
 C\coloneqq(I+Z)(I-Z)^{-1}.
 \tag{8}
\]
Dissipativity ensures \(I-Z\) is invertible, and
\(\|(I-Z)\boldsymbol v\|_2^2-\|(I+Z)\boldsymbol v\|_2^2
=-4\operatorname{Re}(\boldsymbol v^*Z\boldsymbol v)\ge0\);
thus \(C\) is a contraction. Define on the unit disk
\[
 \mathcal H(w)\coloneqq H((w-1)/(w+1)).
 \tag{9}
\]
This is analytic with modulus at most one, extends continuously
to the closed disk, including \(w=-1\) by the limit \(H(z)\to1\)
at left-half-plane infinity, and is analytic near all other
boundary points. Its radial dilations have uniformly convergent
Taylor polynomial approximations on the closed disk. The usual
von Neumann inequality for contractions therefore gives
\(\|\mathcal H(C)\|_2\le1\), by taking the uniform limit.
Here \(-1\) is not an eigenvalue of \(C\), since
\(I+C=2(I-Z)^{-1}\), so the matrix functional calculus identifies
\(\mathcal H(C)=H(Z)\). The analytic identity
\(R(Z)-e^Z=H(Z)D(Z)\) holds even if \(D(Z)\) is singular.
Consequently
\[
 \|(R(Z)-e^Z)\boldsymbol y\|_2
 \le\|D(Z)\boldsymbol y\|_2,
\]
as required.

For DVERK, exact computation from the archived rational tableau
gives \(R=T_6+z^7/5400\) and
\(D=z^6(z-5/2)/5400\).
These satisfy (1) with \(m=6,\ a=15/2,\ \delta=5/2\).


## Exact reduction to the imaginary axis

The matrix argument is not specific to (1). For any real stability
polynomials \(R,\widehat R\), with \(D=R-\widehat R\not\equiv0\),
the scalar inequality
\[
       |R(z)-e^z|\le |D(z)|,\qquad \operatorname{Re} z\le0
\]
is necessary and sufficient for the error dominance inequality
on all finite-dimensional real dissipative linear systems.
Necessity follows from the two-dimensional rotation matrices
below, including the real axis. For sufficiency, scalar dominance
makes every zero of \(D\) in the closed half-plane a removable
singularity of the quotient, even on the boundary (a pole would
be unbounded when approached from the interior). It also forces
\(\deg R\le\deg D\), by letting \(z\) tend to negative infinity.
The quotient therefore tends to a finite constant uniformly at
left-half-plane infinity, since \(e^z\) is bounded there. The
Cayley-transform proof above applies unchanged.

In particular, if \(D\) has no zeros in the open left half-plane
and \(\deg R\le\deg D\), it suffices to check the scalar inequality
on the imaginary axis and the modulus of the limiting constant.
Boundary zeros are again removable if the imaginary-axis
inequality holds. Maximum modulus then proves the full
half-plane bound. For a positive definite Hermitian matrix
\(P\), the same theorem holds in the norm
\((\boldsymbol v^*P\boldsymbol v)^{1/2}\) whenever
\(L^*P+PL\preceq 0\), by applying the result to
\(P^{1/2}LP^{-1/2}\). This does not extend the guarantee to an
arbitrary fixed norm or nonlinear system.

### A wider sufficient range and a necessary obstruction

For the polynomial family (1), now allow any \(a>0\).
If \(\delta\ge0\), imaginary-axis dominance at \(z=iy\ne0\)
is exactly
\[
       -2\int_0^1 f''(u)(1-\cos(yu))\,du\le\delta^2 .
\]
This follows by (5) and the integration identity (7), without
assuming convexity of \(f\). Thus a sufficient condition is
\[
 \delta^2\ge4\int_0^1\max\{0,-f''(u)\}\,du.
\]
Here \(f''\) is an explicit polynomial in \(u\), so this
condition can also be certified using exact real algebraic
arithmetic. Inequality (6) gives the simpler sufficient
condition
\[
    \delta^2\ge 4am\max\left\{0,\frac{a}{2m-1}-1\right\}.
\]
Unlike (1), this permits \(a>2m-1\) if the companion difference
has a sufficiently large positive zero parameter \(\delta\).

There is a separate necessary condition. Integration by parts
(or the Riemann–Lebesgue lemma for the polynomial \(f''\))
shows that the left side of the imaginary-axis criterion tends
to \(-2\int_0^1 f''(u)\,du\) as \(|y|\to\infty\).
Since \(f'(1)=0\), and
\[
   f'(0)=-am+\frac{a^2}{2},
\]
this limit is \(a^2-2am\). The formula for \(f'(0)\) follows
from \(r'(0)=\int_0^1g'(t)g(t)\,dt=-a^2/2\).
Consequently no dominance on the entire half-plane is possible
if
\[
                 \delta^2<a^2-2am .
\]
For \(\delta=0\), the preceding estimates leave a gap between
\(2m-1\) and \(2m\). The final argument closes it for \(m\ge4\).

## Exact negative controls

Each complex point \(z=x+iy\) is realized as a real
dissipative matrix
\[
 L=\begin{pmatrix}x&-y\\y&x\end{pmatrix}
\]
with step size one and initial vector \((1,0)^T\). Evaluation
of the real matrix polynomials agrees with complex scalar
multiplication and the Euclidean norm with complex modulus.

| Pair | Point | Primary modulus | Companion modulus | Embedded difference | True primary error |
|---|---|---:|---:|---:|---:|
| Fehlberg 5(4) | \(-0.1+3i\) | < .763 | < .992 | < .479 | > .631 |
| Verner 8(7) | \(-1.5+2.6i\) | < .225 | < .225 | < .000651 | > .001411 |

All polynomial comparisons are exact rational squared-modulus
inequalities. To bound the true exponential error, use the
degree-30 Taylor polynomial with remainder at most
\(4^{31}/31!\), since \(|z|<4\) and the exponential along the
segment from 0 to \(z\) has modulus at most one.
Run \`python dissipative-coverage.py\` to reproduce the
polynomial identities and both witnesses.

This proves an entire-half-plane and matrix-level guarantee
for DVERK, rather than an inference from scalar negative-axis
sampling. The analytic proof above is not a Lean certificate.

## Sharp upper coefficient for every degree at least four

For \(m\ge4\), \(a>0\) and \(\delta\ge0\), dominance holds
**if and only if**
\[
                 a\le m+\sqrt{m^2+\delta^2}.
\]
In particular, for \(\delta=0\) the sharp upper coefficient is
\(2m\). We first prove sufficiency at \(a=2m\), then use a
short recurrence to obtain the entire sharp parameter range.

For \(0<a\le2m\) it suffices to treat \(a=2m\): at smaller \(a\), \(1-F\)
is a convex combination of its value at \(a=2m\) and 1.
Write \(g,f\) as in (2) and (4) with \(a=2m\).
To prove the cosine transform of \(f\) nonnegative, put
\[
   h(s)\coloneqq -f'(s)/s .
\]
At zero use the continuous extension, since \(f'(0)=0\).
We will show that \(h'''(s)\le0\) and
\(h(1)=h'(1)=h''(1)=0\). This implies
\[
 h(s)=\frac12\int_s^1(u-s)^2[-h'''(u)]\,du.
\]
Integration by parts and changing the order of integration give
\[
 \int_0^1 f(s)\cos(ys)\,ds
 =\frac1{2y}\int_0^1[-h'''(u)]
          \int_0^u s(u-s)^2\sin(ys)\,ds\,du .
\]
For \(y>0\), the inner integral equals
\(2[yu(2+\cos(yu))-3\sin(yu)]/y^4\).
The bracket is nonnegative: for \(x\ge3\),
\(x(2+\cos x)\ge3\ge3\sin x\); for \(0\le x\le3\),
the derivative of \(x(2+\cos x)-3\sin x\) is
\(2\sin(x/2)(2\sin(x/2)-x\cos(x/2))\ge0\),
by \(\tan(x/2)\ge x/2\).
The value at zero is zero. Evenness and continuity cover all
other \(y\). This proves the desired cosine inequality.

It remains to verify the derivative condition. Differentiating
the autocorrelation and substituting \(t=(1-s)(1-v)\) gives
\[
 -f'(s)=2m^2(1-s)^{m-1}
         \left[1-2m(1-s)\int_0^1 v^{m-1}
                (v+s(1-v))^m\,dv\right].
\]
The coefficient of \(s^j\) in the integral is
\[
  q_j=\frac{m!}{(m-j)!}\frac{(2m-1-j)!}{(2m)!},
       \qquad 0\le j\le m.
\]
This follows from the beta integral. Since \(2mq_0=1\)
and \(q_j/q_{j-1}=(m-j+1)/(2m-j)\)
(including \(q_{m+1}=0\)), subtraction gives
\[
 h(s)=K(1-s)^{m-1}
     \sum_{j=0}^{m}\binom{2m-2-j}{m-2}s^j,
 \qquad
 K=\frac{2m^2(m-1)}{(2m-1)\binom{2m-2}{m-2}}>0.
\]
For a nonnegative integer \(k\), define
\[
 H_{m,k}(s)\coloneqq (1-s)^{k+1}
          \sum_{j=0}^m\binom{m+k-j}{k}s^j.
\]
Thus \(h=K H_{m,m-2}\). Direct coefficient comparison gives
\(H'_{m,k}=-(m+k+1)H_{m,k-1}\) for \(k\ge1\);
also \(H_{m,0}=1-s^{m+1}\).
Consequently the first three derivatives alternate in sign
on \([0,1]\) when \(m\ge4\), including the boundary case
where the third derivative differentiates \(H_{m,0}\).
The factor \((1-s)^{m-1}\) gives the three stated endpoint
conditions. This completes the proof for \(a=2m\).
The high-frequency necessary inequality above gives sharpness
when \(\delta=0\).

For the remaining case \(a>2m\), let
\[
 G_j(z)\coloneqq\int_0^1(1-t)^j e^{tz}\,dt .
\]
Integration by parts gives \(zG_m(z)=mG_{m-1}(z)-1\).
The basic convexity bound (6), applied with degree \(m-1\)
and coefficient \(m\le2(m-1)-1\), therefore gives
\[
 y^2|G_m(iy)|^2=|1-mG_{m-1}(iy)|^2\le1 .
\]
The result at \(a=2m\) just proved gives, for all real \(y\),
\[
   2y^2\operatorname{Re}G_m(iy)
      \ge 2m y^2|G_m(iy)|^2.
\]
Since \(a-2m>0\), these two inequalities imply
\[
 \begin{aligned}
 y^2\bigl(|1-aG_m(iy)|^2-1\bigr)
 &\le a(a-2m)y^2|G_m(iy)|^2\\
 &\le a(a-2m).
 \end{aligned}
\]
Thus \(\delta^2\ge a(a-2m)\) suffices for imaginary-axis
dominance, and the scalar-to-matrix argument already proved
gives dominance on every dissipative matrix. Necessity is
the high-frequency bound, so the stated criterion is sharp.
At \(m=2,3\) the proof at \(a=2m\) is unavailable; the
general earlier sufficient and necessary estimates still apply.

The sharp criterion itself uses only the stability polynomials.
The next construction shows that the whole family is realizable
by full-order, though not stage-minimal, explicit RK tableaux.
No Lean certificate is claimed.

## Realization by actual embedded explicit RK tableaux

For every \(m\ge2\), \(a>0\), \(\delta\ge0\), the polynomials
in (1) are realizable by a common strictly lower-triangular
tableau with at most \((m+1)(m+2)/2\) stages and two output
vectors. The primary order is at least \(m\), the companion
order at least \(m-1\). This construction is not intended to be
stage-minimal or to optimize the other error measures.

Use independent blocks of \(n\) forward Euler substeps of
length \(h/n\), for \(n=1,\ldots,m+1\), each starting from
the original input. Their stability polynomials are
\(E_n(z)=(1+z/n)^n\). Taking a linear combination of block
outputs with weights summing to one is an RK output from
the common block-diagonal stage matrix.

For a rooted tree \(t\) of order \(k\), the elementary weight
of the \(n\)-substep block is \(n^{-k}\) times the number of
assignments of labels \(1,\ldots,n\) to its vertices, strictly
decreasing along each root-to-leaf edge. Grouping assignments
by the number \(j\) of distinct labels expresses the count as
\[
        \sum_{j=1}^{k} N_{t,j}\binom nj ,
\]
where \(N_{t,j}\) counts surjective assignments of \(j\)
ordered labels. In particular \(N_{t,k}=k!/t!\), by the
rooted-tree linear-extension count. The elementary weight
is therefore a polynomial in \(1/n\) of degree at most
\(k-1\), with constant term \(1/t!\). Hence the linear
weights \(w_n\) satisfying
\[
    \sum_n w_n=1,\qquad
    \sum_n w_n n^{-j}=0\quad(1\le j\le m-1)
\]
give full order at least \(m\), not merely linear order.

For the primary output fix
\[
           w_{m+1}=\frac{(m+1)^{m+1}}{a\,m!}.
\]
The \(m\) moment equations above uniquely determine the
remaining \(m\) weights by an invertible Vandermonde matrix.
Only \(E_{m+1}\) has a nonzero coefficient of \(z^{m+1}\),
so the primary polynomial is exactly \(R\) in (1).

For the companion output take weight zero on the last block
and fix the weight on block \(m\) to
\[
        \widehat w_m=\frac{m^m}{m!}\left(1+\frac{\delta}{a}\right).
\]
The first \(m-1\) weights are determined uniquely by imposing
the moment equations through \(j=m-2\). Full order at least
\(m-1\) and the highest coefficient then give
\[
 \widehat R(z)=\sum_{j=0}^{m-1}\frac{z^j}{j!}
       +\frac{1+\delta/a}{m!}z^m ,
\]
which has exactly the required difference \(D\).
If \(\delta>0\), the companion order is exactly \(m-1\);
if \(\delta=0\), its final moment also vanishes (the tall
tree of order \(m\) has a nonzero highest reciprocal-node
coefficient), so it has full order \(m\). The primary order
is exactly \(m\) unless \(a=m+1\); in that exceptional case
the same tall-tree argument gives full order \(m+1\).
Both outputs thus come from the same stages, with the claimed
order and polynomial guarantees.

## An intrinsic limitation of the extrapolation realization

The error dominance guarantee alone does not control
cancellation in the tableau. In fact the above Euler-block
construction necessarily has exponentially large output
coefficient norm as the order increases, regardless of how
its free primary parameter is selected.

For the ordinary order-\(m\) Euler extrapolation weights,
Lagrange interpolation at the reciprocal nodes gives
\[
 w_i^{(m)}=(-1)^{m-i}\frac{i^{m-1}}{(i-1)!(m-i)!},
 \qquad 1\le i\le m .
\]
Thus \(w_i^{(m+1)}/w_i^{(m)}=-i/(m+1-i)\) for \(i\le m\).
Every primary output in our construction is an affine
combination of the order-\(m\) and order-\((m+1)\) outputs,
with \(\theta=(m+1)/a\):
\[
 w_i=(1-\theta)w_i^{(m)}+\theta w_i^{(m+1)} .
\]
Here \(w_{m+1}^{(m)}=0\). The output entry on each of the \(i\)
stages in block \(i\) is \(w_i/i\), so
\(\|\boldsymbol b\|_1=\sum_i|w_i|\) on the disjoint blocks.

The exponential rate of the ordinary weights follows from
\[
 |w_i^{(m)}|=\frac{m^m}{m!}\binom mi(i/m)^m .
\]
For \(i/m\to x\in(0,1)\), Stirling's formula gives
\[
 \frac1m\log |w_i^{(m)}|\longrightarrow
       1-x\log x-(1-x)\log(1-x)+\log x .
\]
The unique maximum has derivative
\(\log((1-x)/x)+1/x=0\). Let \(u>0\) be the unique
solution of \(u e^u=e^{-1}\); the maximum is attained at
\(x=1/(1+u)\), with value \(1+u\).
Consequently the ordinary weights have exponential growth
rate \(e^{1+u}=1/u\approx3.59112\).

The affine freedom cannot remove this exponential growth.
Indeed, for \(1\le i\le m\), put
\(r_i=(m+1-i)/(m+1)\). Then
\[
     |w_i|=|w_i^{(m)}|\frac{|r_i-\theta|}{r_i}.
\]
Choose two adjacent indices whose ratios \(i/m\) converge
to the maximizing \(x\). Since their \(r_i\)'s differ by
\(1/(m+1)\), at least one has
\(|r_i-\theta|\ge1/(2(m+1))\), independently of \(\theta\).
It follows that for every sequence of admissible primary
parameters,
\[
    \liminf_{m\to\infty}\|\boldsymbol b\|_1^{1/m}
             \ge 1/u .
\]
The upper rate is the same if \(\theta\) grows at most
subexponentially, by the triangle inequality for the two
ordinary extrapolation vectors and Stirling's formula.
Identifying the duplicate initial-stage evaluations does
not remove this lower bound: the chosen blocks each retain
\(i-1\) other stages, changing their contribution by the
factor \(1-1/i\to1\).

This is a limitation of this particular existence
construction, not of every tableau realizing the sharp
polynomial family. It illustrates why a rigorous estimator
coverage guarantee and coefficient cancellation are
independent considerations.

## A boundary of the guarantee: smooth time-dependent damping

The constant-coefficient hypothesis in the matrix theorem is
essential, even in one dimension. On the unit time interval,
consider the scalar equation
\[
     y'=-[2+v(t-\tfrac12)]y,\qquad y(0)=1,
     \qquad -\tfrac94\le v\le-\tfrac{17}8.
\]
The damping is at least \(7/8\); its integral is exactly two.
Every member of this family therefore has the same exact output
\(e^{-2}\) as the constant-damping equation \(y'=-2y\).

For DVERK 6(5), both numerical outputs lie strictly between
\(0.06\) and \(0.08\) throughout the entire slope interval.
The primary-minus-companion difference is
\(39333239/7864320000>0\) at the left endpoint and
\(-132104110883/29353417113600<0\) at the right endpoint.
The intermediate value theorem gives an interior slope at which
the embedded difference is exactly zero, while the actual
primary error is greater than \(0.0553\). Both numerical
outputs and the exact flow are strictly contractive at that step.
The difference is a nonzero polynomial, so nearby slopes can
also produce arbitrarily large finite error-to-estimate ratios.

For the exact certificate substitute \(v=-9/4+x/8\), where
\(0\le x\le1\), into the ordinary Butcher stage recursion.
The two outputs are degree-at-most-eight polynomials in \(x\).
For either output with power coefficients \(a_i\), its Bernstein
coefficients are \(\sum_{i=0}^j a_i\binom ji/\binom8i\).
All eighteen coefficients lie in \((0.06,0.08)\), proving
the uniform bounds, since the Bernstein basis is nonnegative
and sums to one. Alternating Taylor truncations of \(e^{-2}\)
at degrees thirteen and twelve give
\(0.1353<e^{-2}<0.1354\). The existing Python replay now
verifies all of these rational inequalities and the two signs.
No root approximation is needed.

There is also a general impossibility statement for finite
embedded RK pairs with both formulas consistent. Let their
distinct stage abscissae be \(c_i\); put
\[
       q(t)\coloneqq\prod_i(t-c_i)^2 .
\]
For a fixed unit step, compare the strictly positive damping
\(\varepsilon(1+\theta q(t))\) with constant damping
\(\varepsilon>0\), for any fixed \(\theta>0\). All sampled
damping values agree, hence every stage and both outputs agree
between the two problems. Consistency gives each output as
\(1-\varepsilon+O(\varepsilon^2)\); their difference is
\(O(\varepsilon^2)\). The true output for the varying problem
is
\(\exp[-\varepsilon(1+\theta\int_0^1 q(t)\,dt)]\),
so its actual primary error equals
\(\varepsilon\theta\int_0^1 q(t)\,dt+O(\varepsilon^2)\)
in magnitude. The integral is positive. Thus no finite
multiplicative estimator coverage factor holds for all smooth
strictly positive time-dependent damping rates, even for scalar
commuting equations. The variation relative to the baseline
can be made arbitrarily small by fixing \(\theta\) small,
before sending \(\varepsilon\) to zero; any finite set of
absolute derivative bounds can also be met by that scaling.

The affine DVERK example is stronger in one respect: it needs
only a degree-one damping function, not a polynomial chosen to
vanish at the sample clocks. Neither result contradicts the
constant-coefficient theorem or asserts an empirical failure
frequency in adaptive integration.

## Finite precision can also invalidate the exact guarantee

The Euler-block realization allows a controlled test on the
constant scalar equation itself, without changing the exact
dissipative model. Select \(a=2m,\delta=1\), orders
\(m=4,8,12,16,20\), and \(z=-1/4,-1,-2,-4\).
The direct serial Butcher implementation stores every tableau
coefficient in a binary format with \(q\) significand bits,
and rounds every multiplication and addition to nearest,
ties to even. Exponents are unrestricted (no overflow or
subnormals). The same stored tableau is also evaluated
exactly over the rationals, separating its storage error
from the arithmetic error.

All 20 unrounded source pairs satisfy the exact dominance
inequality. With rounding, the following counts hold:

| Significand bits | Cases violating dominance (of 20) | Storage error exceeds exact truncation | Arithmetic error exceeds exact truncation |
|---:|---:|---:|---:|
| 11 | 6 | 17 | 18 |
| 24 | 6 | 13 | 14 |
| 53 | 3 | 8 | 8 |
| 113 | 0 | 1 | 1 |

For instance, at order 20, \(z=-1/4\), and 53 bits, the
source primary error is about \(2.06\times10^{-33}\);
the actual total error is \(7.74\times10^{-8}\) and the
computed estimate is \(4.52\times10^{-8}\).
The two types of rounding error have magnitudes
\(5.27\times10^{-8}\) (storage) and \(2.47\times10^{-8}\)
(arithmetic). At 113 bits the same test still has a total
error far above the ideal truncation error, even though
dominance is not violated.

The rational replay `extrapolation-rounding.py` implements every
rounding operation explicitly, including the storage of the
tableau. Its classification of dominance is certified by
degree-159/160 alternating Taylor bounds for \(e^z\);
numbers in the output JSON are decimal summaries.
No claim is made that these counts represent real application
frequencies. This is a deliberately ill-conditioned family
and one fixed implementation. It nevertheless makes a
clean distinction: the stability-polynomial guarantee in
exact arithmetic cannot by itself control the effects of
large cancelling tableau coefficients.
