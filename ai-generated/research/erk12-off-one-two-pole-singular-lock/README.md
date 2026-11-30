# Closing the singular off-one two-pole receivers

This completes the moment case split of the adjacent **off-one two-pole regular lock**, with exactly the same literal spectral guards and actual first-eleven V6 rank. In particular this is a scoped real width-twenty obstruction, not a global stage lower bound. The remaining singular moment determinant does not give an order-twelve tableau: the only large algebraic family already fails the next strict chronological receiver.

## Zero barycentric constant at any scale

Keep the notation \(R=X(X-e)\), \(h=RJ\), \(x=e/2\). If the barycentric constant \(\theta=0\), the previous argument gives \(J(1)=0\) and forces the signed \(y,z\) quadratic to use the moments of \(R(X-d)J'(X)(X-x)\). A reference clock \(d=a_i\) is already excluded by its derivative support. Since \(J(1)=0\), \((X-e)J/(X-1)\) is the unique monic fifth polynomial \(\Pi_5\) orthogonal to degrees zero through four for \(X(1-X)\). The exact \(\Pi_5\) is \((X-1/2)J_4\) of the adjacent packet. Thus \(e=1/2\) or \(J_4(e)=0\); no scale choices are omitted.

For \(J_4(e)=0\), the ordinary \(X\)-moments \(M_i\) of that signed density still obey \(M_2=eM_1\), \(M_3=eM_2\). Exact polynomial reduction in the quartic quotient shows \(M_1\) is a live scalar times \(d-e\), and \(M_1-eM_0=d e^2/11088\). Therefore the moment determinant \(M_1^2-M_0M_2\) is nonzero at \(d\ne0,e\). The half-scale determinant was already checked. At every scale in this branch the unique monic orthogonal quadratic is \(R\), forcing \(y,z=0,e\), a collision.

## True singular moments when \(\theta\ne0\)

Use the regular packet's \(t=(X-x)/x,\ D=(d-x)/x,\ m_j=\int_0^1 RP\,t^j\). Suppose \(\Delta=m_2^2-m_1m_3=0\). The two necessary \(T_3\) moments say \(m_3=s m_2-v m_1,\ m_4=s m_3-v m_2\) for the actual monic \(y,z\) quadratic \(t^2-s t+v\). If \(m_1=0\), the determinant and these equations give \(m_2=m_3=m_4=0\). If also \(m_0=0\), exact ordinary quadrature through degree eleven and a five-node Vandermonde show \(P(a_i)=0\) for every \(a_i\): \(m_0,\ldots,m_4\) are the moments of the five nonzero reference weights times \(R(a_i)P(a_i)\). This contradicts \(\theta\ne0\). If \(m_0\ne0\), the first two differential moment recurrences give \(\kappa=-1,D=0\), the collision \(d=x\).

Otherwise let \(q=m_2/m_1\). Then \(m_j=q^{j-1}m_1\) for \(j=1,2,3,4\) and \(q\) is one of the \(y,z\) roots in normalized coordinates. In particular \(q\notin\{0,1,-1\}\). If \(\kappa=-1\), the first recurrence forces \(D=q\), a collision. If \(3q^2=1\), the third recurrence forces \(\kappa=-1\). In the remaining cases solve the first and third recurrences for \(m_0/m_1\) and \(D\), and substitute in the second. The exact remaining numerator is proportional to
\((q^2-1)^2[(2q^2-1)\kappa+5q^2-2]\), with the two displayed factors already separated. This excludes \(q^2=1/2\) and gives
\[
 \kappa=\frac{2-5q^2}{2q^2-1},\qquad
 D=\frac{q(3q^2-1)}{2(2q^2-1)},\qquad
 \frac{m_0}{m_1}=\frac{q(q^2+1)}{3q^2-1}.
\]
The genuine earlier alias reduces to \(((y-x)/x)^2=q^2\). With distinct noncomplementary stages the only branch is \((y-x)/x=q\); \(z\) is not determined by this singular linear moment solve. That unspent clock is treated as free below.

The monic \(J\) is uniquely determined over the rational function field by \(\int_0^1 RJX^i=0\) for \(0\le i\le4\). Its 5-by-5 moment denominator is live for any of the guarded true reference configurations: the Gram matrix is the five-node Vandermonde sandwich of nonzero weights \(q_iR(a_i)\). The explicit denominator in the replay gives exactly that same unique solution. Also \(\theta\ne0\) implies \(J(1)\ne0\).

## Exact elimination and all small exceptions

In the nonresonant case \(\kappa\notin\{0,\ldots,5\}\), scale \(P\) so \((X-d)P'-\kappa P=J\). This is possible since the diagonal operator on powers of \(X-d\) is invertible and \(P\ne0\). Its literal formula is
\[
 P(X)=\sum_{i=0}^5\frac{J^{(i)}(d)}{i!(i-\kappa)}(X-d)^i .
\]
The two necessary equations are \(P(1)=0\) and \(m_2-qm_1=0\). Their primitive cleared polynomials in \(e,q\) have bidegrees \((10,15),(13,16)\). The replay computes their exact resultant in \(e\) and checks its entire factor pattern. Apart from the degree-75 factor, roots are only \(q=\pm1\), the integer resonances, and roots of \(3q^2-2,\ 9q^2-5,\ 7q^2-4\). For the last three, the exact \(e\)-gcds including both real conditions \(m_3=q^2m_1,m_4=q^3m_1\) are \(e,1,1\), respectively. The scale \(e=0\) is inadmissible. The degree-75 factor is proved irreducible independently by Frobenius at prime 373 (the tests at exponents 15, 25 and 75).

For an integer resonance \(j=\kappa\in\{0,\ldots,5\}\), \(q^2=(j+2)/(2j+5)\). If the scalar right side of the differential equation is nonzero, its \(j\)-th Taylor coefficient at \(d\) must vanish. The other five Taylor coefficients are fixed and \(P(1)=0\) determines the free one. Here \(d=1\) is impossible because it would give \(J(1)=0\). If the scalar right side is zero, then \(P\) is proportional to \((X-d)^j\); either \(j=0\) contradicts \(P(1)=0\), or \(d=1\). The replay checks both branches against \(m_i=q^{i-1}m_1\) for \(i=2,3,4\) in each exact quadratic field (both rational signs at \(j=2\)). All \(e\)-gcds are 1. These checks do not discard the two cases where a negative \(\kappa\) vanishes in one of the recurrence denominators.

## The degree-75 family fails at the next literal stage

Let \(r=c_{13}\) be the clock of the second new physical row, distinct from \(d=c_{12}\). Inputs \(g=Z(X-d)f/F\), \(\deg f\le2\), vanish through stage 12, so their strict incoming read must vanish at \(r\) even though they need not vanish there as inputs. Apply the same five reference adjoints and cardinal calculation as for \(d\), now to this subspace. At the reference atoms, the already paid first-clock relation gives \((q_i U_i J'(a_i))^{-1}=P(a_i)/\theta\), so the free old clock \(z\) has canceled from the necessary next-clock test. Up to a common live scalar define \(P_r(1)=0\) and
\[
 P_r'=-\left[P(X)\frac{J(r)-J(X)}{r-X}\ \bmod J\right].
\]
The divided difference here is a polynomial, also at coincident evaluation arguments. Since the annihilator of polynomials of degree at most two on the five atoms has an affine barycentric numerator, necessity is
\[
 [(X-d)P_r/P\bmod J]\ \in P_{\le1}.
\]
The coefficients of \(X^2,X^3,X^4\) are polynomials in \(r\) of degree at most four. They all vanish at \(r=d\) by the first-clock differential equation and \(P(1)=0\). Remove that factor; the second physical stage cannot use \(r=d\). This leaves three degree-at-most-three conditions.

The checked finite place is \(131,\ q=25,\ e=1\), with physical \(d=107\) (not the shifted \(D\)) and \(\kappa=92\) modulo 131. The degree-75 \(q\) factor has a simple root there. Both \(e\) equations retain degrees ten and thirteen, and their reduction has gcd \(e-1\). Hensel in \(\mathbb Z_{131}\) embeds the irreducible \(q\)-field at this root. Over that field the \(e\)-gcd has degree at least one by the exact resultant, and at most one by the specialized Sylvester rank with unchanged degrees. Its unique root \(e\) is integral at this place because the leading coefficient of the first equation is a unit, and consequently reduces to 1. No root enumeration or real rounding is needed for this algebraic lifting. The literal \(P,J\) denominators are units there and \(\gcd(P,J)=1\), so modular inverses and polynomial reduction are sound.

At this place the first two deflated cubics have ascending coefficient lists \((97,1,29,30)\), \((77,55,0,51)\); they both retain degree three and have gcd 1. Their characteristic-zero resultant therefore has nonzero reduction, and is nonzero in the algebraic fibre field. It remains nonzero at every real embedding. There is no eligible \(r\), independently of how the live free \(z\) or any later receiver is chosen. Together with the previous packet, this excludes every moment-determinant stratum of the stated fixed spectral architecture, not any changed old bank, low defect spectrum, repeated effective clocks or terminal zero p weight.

## Replay

~~~sh
python3 -B cases.py
python3 -B singular_second.py
python3 -B singular_exception.py
python3 -B singular_resonance.py
sha256sum -c MANIFEST.sha256
~~~

Use Python 3, SymPy, and python-flint. The original rooted rank and literal low-mode hypothesis are checked and precisely scoped in the adjacent regular packet. No numerical candidates are used in this computation.
