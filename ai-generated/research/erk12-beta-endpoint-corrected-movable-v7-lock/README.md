# A signed five-reference collision at the third V7 receiver

In the endpoint-corrected 20-stage chart, assume the actual six old axes are present in V7, true first-twelve V6 rank is 12, the effective scalar V7 numerator space is all degrees through eight, and the full V11 and first-19 rank forcing from the preceding exact V7 gate applies. These are ensured in that chart by the fixed old B6 bank, a live grade-five leakage, a genuinely nonzero corrected grade-six coefficient, an independent old \(E_1/\eta\) pair, zero ordinary old-axis weights, and 14 distinct effective clocks. The relations at the first three subsequent rows force a repeated scalar clock, even for arbitrary signed reference weights (and hence for movable early clocks satisfying the stated hypotheses). This is not a 20-stage real ERK12 lower bound outside this chart. Actual lower V7 rank and repeated-clock charts are separate.

## Original reduction and exact finite-moment lemma

Write \(Z_6\) for the product of the first six effective scalar clocks. The genuine first-twelve-zero V7 inputs project isomorphically onto \(Z_6 q/F\) for all \(q\in P_{\le2}\). The prefix V10 null forced by the ordinary chronology gives every actual size-seven response numerator of degree at most nine. Dividing by \(Z_6\) identifies the linear response map \(T:P_{\le2}\to P_{\le3}\) on these inputs. On the five interior reference sites put the signed functional \(\Omega\) with masses \(q_a(1-a)Z_6(a)/F(a)\). The original ordinary order-twelve conditions imply
\[
 \Omega(X^j T(q))=\Omega(T_j(X)q),\qquad
 T_j(X)=\frac{(1-X)\sum_{i=0}^j(i+1)X^i}{(j+1)(j+2)},\quad j=0,\ldots,3.
\]
Here the terminal has p-weight zero, and all numerator degrees are at most thirteen, so this relation is independent of the other later mesh points. If r,s,t are the three subsequent effective clocks, strict chronology requires \(T(q)(r)=0\) for all q, \(T(q)(s)=0\) whenever \(q(r)=0\), and \(T(q)(t)=0\) whenever \(q(r)=q(s)=0\). This uses the true input values at r and s; their respective Z6 factors are nonzero by distinctness.

The following algebra applies to any real linear functional on at most five distinct reference sites, all different from the terminal 1, with \(\Xi=(X-r)\Omega\ne0\). The construction's first three early nonzero clocks have \(H\ne0\), so at most two of the five reference sites were made inactive; in particular \(\Xi\ne0\). The four moment equations are invariant under affine change of the clock fixing the terminal normalization, with a common factor on the response from the integral in \(T_j\). Thus normalize the second later clock s to zero, since it is distinct from the terminal 1. This zero is not the original physical origin. Keep writing r for the transformed first later clock. The first two chronological zeros then give
\[
 T(X-r)=X(X-r)(a+bX),\qquad T(X(X-r))=X(X-r)(c+dX).
\]
Set \(z_i=\Xi(X^i)\). For \(j=0,\ldots,3\) the four raw moment equations on each of the two columns are
\[
 a z_{j+1}+b z_{j+2}=\frac{\sum_{i=0}^j z_i-(j+1)z_{j+1}}{(j+1)(j+2)},\qquad
 c z_{j+1}+d z_{j+2}=\frac{\sum_{i=1}^{j+1} z_i-(j+1)z_{j+2}}{(j+1)(j+2)}.
\]
No further genericity of the moment map is assumed.

### Nonzero slope b

The first equations propagate z2 through z5 from z0,z1. If \(D=z_1z_3-z_2^2=0\) and \(z_1=0\), then \(z_2=0\), the first equation gives \(z_0=0\), and propagation contradicts \(\Xi\ne0\) by Vandermonde. If \(D=0,z_1\ne0\), put \(q=z_2/z_1\). The first two second-column equations force \((1-q)^2=0\). Therefore z1=z2=z3; the first-column equations then give z0=z1, \(a+b=0\), and z4=z5=z1 as b is live. This is the endpoint evaluation through degree five, impossible because \(\Xi\) is supported on at most five distinct sites avoiding the endpoint. Apply the monic nodal polynomial of those sites.

For live D and z0, normalize \(z_0=1\). Solve the first two second-column equations for c,d. The exact resultant in \(z_1\) of the other two numerators is a nonzero rational times \(b^{10}(a+1)^2(a+b)^{10}\). The subresultants on \(a=-1\) and \(a+b=0\) check all their exceptional intersections, after dividing only explicitly vanishing factors. The only case with live D is \(a=1/2,b=-1/2\); it gives \(c=1/2,d=-1/2\). For \(z_0=0\), normalize \(z_1=1\) (both cannot vanish by propagation); the exact resultants likewise give just that case. Thus the only additional root of the last displayed response is the terminal 1.

### Zero slope b and the singular moment branches

If \(a\ne0,z_0\ne0\), normalize z0=1. The four first-column equations become
\[
 z_{j+1}=\frac{\sum_{i=0}^j z_i}{(j+1)(1+(j+2)a)}.
\]
The four resonant values a=-1/2,-1/3,-1/4,-1/5 contradict the relevant preceding sum (respectively 1,4,9,16). At a=-1 the forced moments are \((1,-1,0,0,0)\) and the j=1 second-column equation is contradictory. Otherwise the first two second-column equations have live determinant and give \(c=0,d=a/(1+a)\ne0\). This repeats the normalized second clock zero.

For \(b=0,a\ne0,z_0=0\), let m be the first live moment. It is at most four, since the support has at most five sites. The first-column equations force \(a=-1/(m+1)\); for m=1,2,3 the adjacent second-column equations yield \(c=0,d=-1/m\). For m=4, \(\Xi(P_{\le3})=0\), so \(\Omega(f)=\Omega(1) f(r)\) on degrees at most four by polynomial division at r. Here \(\Omega(1)\ne0\) by nonzero finite support. The order-four moment equation on \(T(1)\) tested against \(X-r\) now has zero left side, but its right side is \(\Omega(1)(1-r)^2/6\ne0\). This excludes the late resonance using the first gate, not an extrapolated third-root calculation.

If a=b=0, the first column gives z0 through z4 all equal and nonzero. Their next moment z5 cannot equal them by the same endpoint nodal test. The second column gives \(c+d=0\) and then \(c=1/5,d=-1/5\), again leaving only the terminal as further root.

Thus in every case the third physical clock repeats the second one or the terminal (or an impossible branch occurs). Distinctness as well as the stated V7 span is essential; this does not exclude a genuinely lower rank V7 or a physical repeated-clock repair.

~~~sh
SYMPY_GROUND_TYPES=flint python3 -B check.py
sha256sum -c MANIFEST.sha256
~~~
