# Real DIRK14: no raw12 formal repeat after the retained raw16 carrier

**Theorem.** Consider an original real ordinary lower triangular order-14 tableau with 19 stages, full \(E_{11}\), actual \(M_6(2,2)\), live numerical \(q,bw\) pools, twelve actual heads and escaping fourth; assume a unique proper formal headed mark \(a\), and a proper shared headed \(d,e\) carrier \(\theta\ne0,1,a\) with four distinct amplitudes. If its unique weighted retained inverse carrier is physical raw16, then raw12 cannot repeat the formal clock of any of raws \(17,15,14,13\). Both the fifth diagonal \(A_{13,13}\) and the fifth tap \(A_{15,13}\) are arbitrary. No claim about a pure carrier at raw12, another carrier position, or unrestricted width 19 is made.

The idea is to evaluate scalar primitives at the repeated clock. An actual two-row functional cancels the two different error amplitudes there. Two resulting identities determine the fifth clock when the repeated label is one of the first four; the fifth amplitude and diagonal can then be recovered from measured data, not assumed. If the repeated label *is* the fifth clock, neither its amplitude nor its diagonal is needed.

## 1. What two actual occurrences of the formal clock imply

Keep literal raw19, compensate only the original inverse pivot18, and normalize by \(1-c_{17}\). The [consecutive-fifth theorem](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth/README.md) gives actual distinct nonzero weighted labels \(1,x,y,u,v\) at raws \(17,16,15,14,13\). Only \(x\) is on the supported carrier. Suppose raw12 repeats the proper formal mark, and let \(a_*\in\{1,y,u,v\}\) denote its **normalized** clock. By the [actual retained-root traces](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-retained-root-tail/README.md) the two formal rows are off the carrier, have nonzero \(\beta\), and their \(R/\beta\) ratios differ. There is consequently a linear functional \(\Lambda\) supported on these two physical rows with \(\Lambda\beta=1,\ \Lambda R=0\). It returns \(p(a_*)\) on \(\beta p\), and zero on \(R p\) and on the supported carrier vector \(U\). Write \(B_s=\ell R_s/\beta_s\) for the nonzero amplitudes at the **first occurrences** of \(s=1,y,u,v\); no equality with the amplitude of the repeat is imposed.

For an anchored polynomial \(g\) of degree at most six, its actual scalar primitive error \(T(\beta g)-\beta Ig\) belongs to \(R\mathcal P_3+\mathbb R U\), where \(I\) integrates from zero. Also \(T(R\mathcal P_2+\mathbb R U)\subset R\mathcal P_3+\mathbb R U\). Both assertions are the [actual grade-seven budget](../dirk14-m6-two-two-live-bw-twelve-head-headed-five-exterior-reads/README.md#1-genuine-pure-grade-seven-budget-in-both-chronological-orientations). Thus, if \(\beta g\) agrees with a vector of \(R\mathcal P_2+\mathbb R U\) through raw12, applying \(\Lambda T\) gives \(Ig(a_*)=0\). Agreement on the prefix suffices by actual triangularity.

Define
\[
 h(X)\coloneqq X(X-1)(X-y)(X-u),\qquad
 H_j(X)\coloneqq I[X^j h](X)\quad(j=0,1,2).                    \tag{1}
\]
For \(g=(X-v)h\) and \(g=X(X-v)h\), the input vanishes on both repeated rows, every other exterior row of the prefix, and literal raw19. Its value at the only remaining row, the genuine carrier \(x\), can be matched by a multiple of \(U\) since \(U_x\ne0\). We obtain the two separate primitive identities
\[
 H_1(a_*)-vH_0(a_*)=0,\qquad H_2(a_*)-vH_1(a_*)=0.             \tag{2}
\]
Neither matching uses a degree-seven scalar primitive.

Next let \(r_0,r_1,r_2\) be the three labels in \(\{1,y,u,v\}\setminus\{a_*\}\).
For \(g=X(X-a_*)P(X)\), \(\deg P\le2\), the two formal rows and raw19 vanish. On the three remaining exterior rows it matches \(\ell R(X-a_*)q+\kappa U\), for affine \(q\), if and only if the values \(r_iP(r_i)/B_{r_i}\) interpolate affinely. The free scalar \(\kappa\) independently matches the actual carrier. In particular the functional \(I[X(X-a_*)P](a_*)\) vanishes on the kernel of the second divided difference of these three values. The latter is nonzero (its three cardinal coefficients are nonzero); the former takes value \(-a_*^3/6\ne0\) on \(P=1\). Thus the functionals are proportional by a **nonzero** scalar.

For scalars \(l,r\), define
\[
 M_a(l,r)\coloneqq \frac{a^2}{20}-\frac{(l+r)a}{12}+\frac{lr}{6}.       \tag{3}
\]
Indeed \(I[X(X-a)(X-l)(X-r)](a)=-a^3 M_a(l,r)\). Evaluating the two functionals on the three quadratic cardinal polynomials gives
\[
 \frac{B_{r_0}}{r_0}M_{a_*}(r_1,r_2)
 =\frac{B_{r_1}}{r_1}M_{a_*}(r_0,r_2)
 =\frac{B_{r_2}}{r_2}M_{a_*}(r_0,r_1)\ne0.                       \tag{4}
\]
This degree-four matching argument is the one in the [earlier, two-fifth-zero formal-repeat packet](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-raw12-formal-repeat-exclusion/README.md#2-one-true-sixth-primitive-and-a-second-degree-four-matching-functional); the prefix matching itself never used either zero hypothesis.

## 2. The first three placements: recover the actual fifth without assuming its diagonal

Suppose \(a_*\in\{1,y,u\}\) and write \(l,r\) for the other two labels in this three-element set. If \(H_0(a_*)=0\), (2) makes all of \(H_0,H_1,H_2\) vanish there. Linearity would then give
\[
 0=I[(X-l)(X-r)h](a_*)=
   \int_0^{a_*} X(X-a_*)(X-l)^2(X-r)^2\,dX .
\]
The integrand has one strict sign in the open interval except at finitely many points, whether \(a_*>0\) or \(a_*<0\). This is impossible over the reals. Thus (2) and (4) give
\[
 v=\frac{H_1(a_*)}{H_0(a_*)},\qquad
 B_v=\frac{v\,B_l M_{a_*}(r,v)}{l\,M_{a_*}(l,r)}.                \tag{5}
\]
The denominator in the second formula is nonzero by (4). The two equations still to enforce from (2),(4) are \(H_2-vH_1=0\) at \(a_*\) and \(B_l M_{a_*}(r,v)/l=B_r M_{a_*}(l,v)/r\).

The [actual fifth equations](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-consecutive-fifth-equations/README.md) give the original first-four parameterization and physical measurements \(B_1=-Ip_3(1), B_y=-Ip_3(y), B_u=N\), with \(y,u\) rational in \(x,\omega\). Here \(p_3=X(X-1)(X-x),\ p_4=(X-y)p_3,\ p_5=(X-u)p_4\). Let \(\chi_2\) be the quadratic interpolating \(-Ip_5(s)/B_s\) at \(s=1,y,u\). At the actual fifth, its true normalized diagonal \(\epsilon\) is given by
\[
 \epsilon=\frac{Ip_5(v)+B_v\chi_2(v)}{p_5(v)}.                  \tag{6}
\]
No earlier input for \(p_5\) is nonzero, and the fifth clock is distinct, so this does not divide by an unknown tap or by \(\chi_2(v)\).

Finally set \(S_3\coloneqq Ip_3(v)+B_v,\ S_4\coloneqq Ip_4(v)+(\phi(v)-y)B_v\), the measured advances from that same fifth theorem. Its third commutator gives one further necessary scalar equation
\[
       (v-y-\epsilon)S_3-(1+\omega)S_4+\omega\epsilon p_4(v)=0.    \tag{7}
\]
This holds for the actual fifth, including every choice of its diagonal and strict taps. After (5),(6), the two remaining equations from (2),(4) and (7) are three explicit polynomials in \(x,\omega\) after clearing denominators. The fourth commutator is **not** required.

## 3. The remaining placement and the exact real exclusion

If \(a_*=v\), (2) is evaluated at \(v\) itself and all three \(r_i\) in (4) belong to \(1,y,u\); hence \(B_v,\epsilon\) do not occur. Clear denominators in the two equations of (2) and the first-minus-second and first-minus-third equations of (4). Each of their six pairwise padded resultants in \(v\) must vanish. This uses only the first four measured data and the two-row primitive facts, without assuming that \(v\) satisfies any special fifth branch.

The executable [checks](checks.py) clear actual earlier denominators and strip polynomial factors only from known nonzero guards. The earlier guards are the first-four guards \(x,x\pm1,x-2,2x-1,\omega,1+\omega,x^2-4x+1,5x^2-14x+5,N\), the distinct known clocks and the nonzero slope in the fourth-clock formula. In the first three placements the extra guards are \(H_0(a_*), M_{a_*}(l,r), B_v\), and the clock gaps in (5),(6), with their already guarded denominators. In the final placement only earlier guards and distinct clock gaps are used; **no fifth-amplitude or fifth-diagonal guard** enters. No leading coefficient of a projected polynomial is assumed nonzero after specialization.

The following are the complete degrees of the padded \(\omega\)-resultants. In the first three rows the common pivot is the residual from (4); in the last row it is the lowest-\(\omega\)-degree of the six \(v\)-resultants (retaining their stated pair order to break ties). Each surviving real candidate after removing the original nonzero \(x\)-guards has been checked in its **original** coefficient field.

| Repeated label | Degrees of \(\omega\)-resultants in \(x\) | Remaining real factor candidates |
|---|---|---|
| \(1\) | 88, 397 | None |
| \(y\) | 68, 334 | \(11x^2-20x+5,\ 7x^2-22x+7,\ x^2-3x+1\) |
| \(u\) | 120, 542 | \(5x^4-15x^3+10x^2-5x+1,\ 7x^2-22x+7\) |
| \(v\) | 164, 146, 176, 226, 330 | \(7x^2-22x+7\) |

For clarity, the extra quartic in the first row is positive:
\[
 11x^4-13x^3+8x^2-3x+1=x^2(11x^2-13x+4)+(4x^2-3x+1)>0 .
\]
The extra octic in the last row has ascending coefficients
\((175,-1195,3842,-9034,17794,-18683,9934,-2584,263)\).
Its rational Sturm sequence has four sign changes at each infinity, so it has no real root. The other nonreal factor is \(x^2-x+1>0\).

In the \(y\) row the first two displayed fields have common \(\omega\)-polynomials of degrees two and four, respectively, supported entirely on roots of forbidden guard factors. In the third field a required guard is identically zero. In the \(u\) row both degrees are two, again supported only on the forbidden guards. In the \(v\) row the sole degree is two and again every root is forbidden. These joint gcds are computed over \(\mathbb Q[x]/(f)\) before stripping any of the actual guards in \(\omega\); no putative real coefficient is tested via a single floating approximation or a modular substitution. This exhausts all four literal placements and proves the stated theorem.

## Replay

Both modes pin and hash all entries of six input packets. Fast constructs anchored primitives by convolution, uses cardinal interpolation and computes sparse integer resultants. Direct independently constructs the two moments from elementary symmetric functions, reconstructs (3) by integrating the actual matched polynomial, interpolates the fifth multiplier in Newton form and expands (7) through the two original strict fifth taps. For the final placement it computes every \(v\)-resultant by the Sylvester determinant; it verifies each projected \(\omega\)-resultant at more distinct integer \(x\) than the full polynomial degree bound. The field gcds and Sturm signs are exact. This is a written real proof with exact arithmetic certificates, not a Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
