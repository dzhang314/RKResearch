# Finitely many entire clock strings from stages 3–17

**Theorem.** On the real nineteen-stage ERK12 late-surplus full-spread one-adjoint-escape chart with head lengths \((2,3)\), only finitely many physical clock strings \((c_3,\ldots,c_{17})\) can occur. More precisely, fix an admissible inlet \((t,z,r,x)=(c_3,c_6/t,c_8/t,c_{10}/t)\) and set \(K=\mathbb Q(t,z,r,x)\). For each admissible string, **one** extension of \(K\) of degree at most eight contains the entire string. There are at most 12 strings for a fixed coprime inlet and at most 42 for a fixed shared inlet. These are upper bounds on candidate clocks, not counts of methods, not an exclusion of the chart, and not a finiteness assertion about all tableau entries, \(c_2\), or \(c_{18}\).

The [finite-inlet theorem](../erk12-late-surplus-two-three-finite-inlet/README.md) proves there are finitely many possible starting quadruples, each algebraic. The task here is stronger than bounding algebraic degree: we must find a **finite set of choices** even in cases where the first twelve rows have an undetermined head value. The obstacle lies in a rank-two moment matrix; one more identity from the four actual measured scores turns its apparent free parameter into a quadratic.

## What the four measured clock moments already determine

Write \(Y=1-X\), \(d=1-u\), where \(c_{17}=u,\ c_{15}=c_{16}=2u-1\); the reflected values \(d,2d,\alpha=1-c_{13},\beta=1-c_{14}\) are distinct and nonzero. Let \(P\) be the actual primary polynomial and \(m_j(P)=\int_0^1(1-X)^jP(X)\,dX\). The [primary-clock theorem](../erk12-late-surplus-two-three-primary-clock-recovery/README.md) yields \(m_2(P)\ne0\), recovers \(d=m_3/(3m_2)\), and gives \(\alpha+\beta,\alpha\beta\) as rational functions of \(P\)'s moments and \(P(1)\) over its coefficient field. Thus, once \(P\) is known, the two remaining measured clocks require at most **one** quadratic extension; their two possible orders in positions 13 and 14 suffice.

From the [fixed-inlet cubic](../erk12-late-surplus-two-three-fixed-inlet-reverse-cubic/README.md), write \(P_0\) for the degree-at-most-four interpolant of the five actual first-ten clean readings and \(B=X(X-2t)(X-zt)(X-rt)(X-xt)\). Every primary is in the real extension of the \(K\)-space
\[
  \mathcal V\coloneqq\operatorname{span}_K\{P_0,B,XB\},\qquad
  \mathcal M(P)\coloneqq(m_2(P),m_3(P),m_4(P),m_5(P)).
                                                                    \tag{1}
\]
The actual vector \(\mathcal M(P)/m_2(P)=(1,3d,8d^2,20d^3)\) lies in the moment image. If that image has rank \(k\le3\), \(d\) belongs to a fixed finite list given by a nonzero polynomial over \(K\) of degree at most \(k\). In particular \([K(d):K]\le k\).

## 1. Seven distinct early cleans: coprime or inactive shared marker

The [finite-eleventh theorem](../erk12-late-surplus-two-three-finite-eleventh/README.md) gives at most three possibilities for \(c_{11}\), each of degree at most two over \(K\). In these cases the first six clean labels (through 11) are distinct. Their actual head readings are known in \(K(c_{11})\): use the rational marker quotient off its root, and the independently proved **zero actual reading** at an [inactive shared root](../erk12-late-surplus-two-three-shared-clean-pools/README.md), if it occurs. The marker root \(\xi\) itself is in \(K\) by its known nonconstant affine calibration.

If \(c_{12}\ne\xi\), the [six-known-readings Hermite argument](../erk12-late-surplus-two-three-prefix-hermite-law/README.md#4-at-most-two-choices-for-the-seventh-clean-clock) gives at most two possibilities for \(c_{12}\), each of degree at most two over \(K(c_{11})\). At \(c_{12}=\xi\) the clock is already known and in the inactive case so is its zero reading. In the coprime case no clean stage can be at \(\xi\). Consequently the field of both extra early clocks has degree at most four over \(K\). Seven-node interpolation gives \(P\) in that same field. The other pair of measured clocks requires degree at most two more, giving at most eight **jointly**. There are at most \(3\cdot2\cdot2=12\) ordered strings in the coprime case and \(3\cdot(2+1)\cdot2=18\) in the inactive case.

## 2. Active unmarked shared root: six distinct early labels

The [physical census](../erk12-late-surplus-two-three-rigid-final-seven/README.md) gives one repeated clean label \(\xi\) with differing measurements and just one new distinct label \(k\) beyond the initial five. In this case the actual primary is the monic hull \(P=B(X)(X-k)\); it does **not** interpolate a single reading at the duplicated root. Define \(s_j=m_j(B)\) and
\[
 U=(s_2,s_3,s_4,s_5),\qquad V=(s_3,s_4,s_5,s_6).
\]
Then \(\mathcal M(P)=(1-k)U-V\). The two vectors are independent for any actual method in this case. If \(U=0\) then \(m_2(P)=0\), impossible. If \(V=\lambda U\) with \(U\ne0\), the successive entries are geometric with \(s_2\ne0\); \(\mathcal M(P)\) is a nonzero multiple of \(U\). Comparing its normalized second and third entries gives \(\lambda=3d,\ \lambda^2=8d^2\), impossible since \(d\ne0\).

The two-column version of the fixed-inlet argument gives at most two possible \(d\)'s, of degree at most two over \(K\). Express \((1,3d,8d^2,20d^3)\) in the basis \(U,V\). Its unique coefficients are \((1-k)/m_2(P)\) and \(-1/m_2(P)\), hence \(k\in K(d)\). The two early rows 11 and 12 occur as \((k,\xi)\) or \((\xi,k)\), including \(k=\xi\) when both are that same new clock. The measured pair \(\{\alpha,\beta\}\) costs at most a quadratic over \(K(d)\). This gives degree at most four jointly, and at most \(2\cdot2\cdot2=8\) ordered strings.

## 3. Active shared root at one of the two new measured scores

The [complete half/double exclusion](../erk12-late-surplus-two-three-shared-half-double-complete/README.md) leaves just this measured case: one of \(\alpha,\beta\) equals the known \(\rho=1-\xi\). There are seven distinct early cleans; the unique early clean at \(\xi\) differs from the continuation \(F'(\xi)\), for \(F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)\). We do not presume that this actual early reading is known if it occurs at stage 11 or 12.

**First, the moment image has rank two or three.** In the six-dimensional space of anchored polynomials \(P(0)=0,\ \deg P\le6\), the common kernel of \(m_2,\ldots,m_5\) has dimension two, and that of \(m_1,\ldots,m_5\) has dimension one. For independence of either list, if \(\sum a_jm_j\) annihilates every anchored polynomial, test it on \(X\sum a_j(1-X)^{j-j_0}\), with \(j_0=2\) or 1. The resulting integral of a square with positive weight \(X(1-X)^{j_0}\) forces every \(a_j=0\). The polynomial \(F\) belongs to the smaller kernel by fixed quadrature, or direct integration, so it spans that kernel.

But \(F\notin\mathcal V\): if \(F=\lambda P_0+B(\mu+\nu X)\), evaluate at the two distinct old clean clocks \(2t,zt\). At both the true head is nonzero, and \(F(s)=(s-\xi)P_0(s)\), so \(\lambda=2t-\xi=zt-\xi\), impossible. Moreover \(\dim\mathcal V=3\), since \(P_0(2t)\ne0\) and \(B,XB\) are independent. Therefore \(\ker(\mathcal M|_{\mathcal V})\) has dimension at most one: otherwise it would be the entire two-dimensional anchored high-moment kernel and would contain \(F\). Any nonzero member \(H\) of this restricted kernel has \(m_1(H)\ne0\), by the description of the smaller kernel.

**At rank three**, the known vector \((1,3d,8d^2,20d^3)\) has a unique preimage in \(\mathcal V\) over \(K(d)\). It is the normalized primary \(P/m_2(P)\). Restore its scale using the known nonzero actual reading \(P(2t)=P_0(2t)\). Thus there are at most three possible primaries and each is defined over a field of degree at most three.

**At rank two**, fix one of the at most two quadratic choices of \(d\). Linear elimination gives one solution \(P_{\rm ref}\) to \(\mathcal M(P_{\rm ref})=(1,3d,8d^2,20d^3)\) over \(K(d)\), and a generator \(H\in\mathcal V(K)\) of the kernel. The unknown normalized primary has the form \(Q=P_{\rm ref}+sH\). We show \(s\) satisfies a genuine quadratic over \(K(d)\), not an identically zero condition. Remove the known terminal contribution by setting
\[
 \mathcal L_Q(f)\coloneqq\int_0^1 f(1-X)Q(X)\,dX-Q(1)f(0)/42,
 \quad
 G(Y)\coloneqq(Y-\rho)(Y-d)(Y-2d),\quad
 n_j(Q)\coloneqq\mathcal L_Q(Y^jG),\quad j=0,1,2 .              \tag{2}
\]
These polynomials have degree at most five. The [literal four-score identities](../erk12-late-surplus-two-three-primary-clock-recovery/README.md#identify-the-discrete-measure-and-prove-its-second-moment-is-nonzero) say that only the other new reflected clock \(\sigma\) survives in (2): \(n_j=w_\sigma \sigma^jG(\sigma)\), with its appropriately normalized output and \(w_\sigma G(\sigma)\ne0\). Hence \(n_0n_2-n_1^2=0\), and \(\sigma=n_1/n_0\). Along this pencil \(n_2(H)=0\) and \(n_1(H)=G(0)m_1(H)\) since all higher specified moments of \(H\) vanish. The coefficient of \(s^2\) in \(n_0n_2-n_1^2\) is therefore
\[
                -G(0)^2m_1(H)^2\ne0.                            \tag{3}
\]
Indeed \(\rho,d,2d\) are nonzero. This leaves at most two \(s\)'s per \(d\), and the field of the normalized primary has degree at most \(2\cdot2=4\) over \(K\). Restore the scale exactly as at rank three. Formula (2) for \(\sigma\), also valid at rank three, shows that both late new measured clocks already lie in this primary field.

**Finally retrieve the two early new abscissae.** The polynomial
\[
          R(X)\coloneqq\frac{(X-\xi)P(X)-F(X)}{B(X)}             \tag{4}
\]
has degree at most two and polynomial quotient, by evaluation at the five distinct old cleans. It is nonzero because the true primary at the shared clean differs from the continued value. Both new distinct clean abscissae \(c_{11},c_{12}\) are its roots: at any nonshared clean use the actual quotient identity; at a new shared clean both numerator terms vanish without division by its clock minus \(\xi\). The two roots together therefore require at most one quadratic extension. Combining with the rank-three or rank-two primary fields gives at most \(3\cdot2\) or \(4\cdot2\) jointly. There are at most \(\max(3,2\cdot2)\cdot2\cdot2=16\) ordered strings, allowing both orders of the early and measured pairs.

These cases exhaust the physical census. The shared alternatives need not be distinguished by the inlet, so add their bounds: \(18+8+16=42\). In each case all choices came from a finite list of roots or orderings; we did not deduce finiteness merely from bounded field degree. Stages 3–10 are already fixed by the inlet, stages 11–14 are the two recovered pairs, and stages 15–17 are the prescribed double, double, half. No unrestricted stage bound or native Lean theorem is claimed.
