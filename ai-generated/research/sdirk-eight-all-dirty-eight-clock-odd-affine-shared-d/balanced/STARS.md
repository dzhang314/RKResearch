# Shared doubled endpoints, one or both balanced end phases stars

Use the [shared D setup](../README.md) and the [mixed chart notation](../mixed/README.md). Each actual end sees only its own shared D at zero and two singleton clocks. The other D is \(d\ne0\), \(m=1\), and \(F\ne0\). The following excludes star/star and arithmetic/star over every characteristic-zero field, for either permitted degree of \(M\). The genuinely reflected star/arithmetic case is included. No assumption on the chronology of the remaining D copies or on weight signs is needed.

## Both true stars

Let \(U=u(2-u)\), \(V=v(2-v)\) be products of their actual singleton offsets in the respective normalized orientations. The front S roots are those of \(t^2-2t+U\) and the rear S roots those of \(t^2+2t+V\) in original coordinates. Both are split at the actual physical sites; the proof does not require any new polynomial to split. Both roots of each pair are different, nonzero, and have the same normalized defect, \((1+U)/2\) or \((1+V)/2\). Thus \(U,V\ne0\), and \(1+U,1+V\ne0\).

Put \(\chi_W=1+W\), \(\ell(W)=W^2-22W/7+3/35\), and \(k(W)=44/7-4W\). The two remainders of the even \(L_4\) at these star polynomials are \(\ell(U)+k(U)t\), \(\ell(V)-k(V)t\). Let \(\bar A=\lambda A_2\), \(J=B\lambda=-12/35\). The common D supplies \(\bar a_0=-J(1+\lambda)/2\). The two star slopes of the exact quadratic U fits give
\[
 \bar a_2=\tfrac12\left(\lambda k(U)/\chi_U+k(V)/\chi_V\right).
\]
At the front star pair the intercept is \(\bar a_0-U\bar a_2=2\lambda\ell(U)/\chi_U-J\chi_U/2\). At the rear it is \(\bar a_0-V\bar a_2=2\ell(V)/\chi_V-J\lambda\chi_V/2\). Substitute the slope expression and divide by the respective nonzero star products. With \(\Lambda=\lambda\chi_V/\chi_U\), these two exact equations give
\[
 29\Lambda=29-16V,\quad \Lambda(29-16U)=29,
 \qquad V=-\Lambda U,\quad \Lambda-1=(16/29)\Lambda U.
\]
At each star pair divide \(N=-\sigma(t+d)(t^2-R)\) by its associated quadratic. Its affine remainder gives the genuine graph coefficients after dividing by the corresponding nonzero defect. Equality with the mirror scaling gives
\[
 \Lambda(4-U+2d-R)=4-V-2d-R,
 \qquad
 \Lambda[(2+d)U+dR]=(d-2)V+dR.
\]
Now \(d\Lambda U\ne0\); the second row gives \(R=-29/8\), and the first gives \(8(2-d)U+29d=0\). As \(R=(3d^2/5-3/7)/(d^2-3/5)\), the exact \(d\) field has polynomial \(1183d^2-729\). In it \(U=29d/[8(d-2)]\), \(V=29U/(16U-29)\), and \(\lambda=\Lambda\chi_U/\chi_V\). The scaled trace from the mixed packet, using the rear graph and the fitted \(\bar A\), has nonzero reduced numerator \(5633812608/199927\). `check_both_stars.py` also verifies that every denominator used in this exact evaluation is nonzero in the coefficient field. This is an exact contradiction in every extension; no root order or positivity argument occurs.

## True arithmetic front, true star rear

Use \(x=u,y=2u\), \(g=\kappa(u)/2\), \(g'=-\kappa(u)C(u)/(2D_0(u))\) at the two actual front S. In the rear retain only the product \(V\) in its actual quadratic \(t^2+2t+V\). Put \(W=1+V\). The rear graph determines \(W\bar M\) as twice the remainder of \(N\) at that quadratic. Writing \(a=d^2-3/5,b=3d^2/5-3/7\), the two coefficients are
\[
 M_{c,0}=2[(d-2)aV+db]/L_4(d),\qquad
 M_{c,1}=-2[(4-V-2d)a-b]/L_4(d).
\]
The actual first front singleton fixes the weighted scale \(Z=W\lambda=g(M_{c,0}+xM_{c,1})/N(x)\). Do **not** divide by either affine coefficient of this relation: only genuine \(N(x)\ne0\) is needed. Interpolate \(A_c=W\bar A\) at \(0,x,y\) with its initial value \(-J(W+Z)/2\), and front singleton values \(ZL_4(t)/g_t-WJg_t\). The four necessary rows are the next front graph reading, the true rear slope and intercept of \(A_c\) reduced at the star quadratic, and the scaled coefficient trace. Explicitly the rear slope test is \(a_{c,1}-2a_{c,2}+2k(V)=0\), and the rear intercept test is \(a_{c,0}-Va_{c,2}-2\ell(V)+JZ(1+V)/2=0\).

All divisions are protected by genuine phase, endpoint, graph and clock guards. For example neither \(d\) nor \(-d\) can be a rear S: the latter zeros \(N\). The rear star quadratic also has resultant \((R+V)^2-4R\ne0\) with \(t^2-R\). Cross-end differences are retained by evaluating the rear star quadratic at the front S. After stripping only such guards the four rows have degrees in \((d,u,V)\) equal to \((6,5,1),(3,9,1),(3,9,1),(7,9,1)\). Use full nominal resultants, not a division by affine rank: necessary \((d,u)\) pair projections have degrees \((6,8),(6,8),(10,8),(3,9),(7,9),(7,9)\). Three exact next projections have \(d\) degrees 83,118,73. Their gcd is solely the irreducible quartic
\[
                    35d^4-140d^3+98d^2+84d-69.
\]
In its exact coefficient field the common \(u\) gcd of **all** pair projections is a line, and that line forces \(N(x)=0\) at the true first front singleton. This is forbidden. This computation retains genuine affine degree losses in \(V\) and does not make any arithmetic (u=v) assumption.

Run **`python check_both_stars.py`** and **`python check_arithmetic_star.py`** with SymPy 1.14 and Python-FLINT 0.8. These are source/explicit exact proofs relying on the shared scalar companion in the mixed packet, not an unrestricted SDIRK8 stage bound. Both-true-arithmetic is not used or asserted here.
