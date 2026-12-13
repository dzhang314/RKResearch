# Clock-one residual: exact scalar pair and physical split support

**Scope.** Keep the original real 20→13 forward block and weighted forward contacts, truthful suffix profiles through size five, original physical suffix order, the original clocks of raws 10–14 and both raws 16/17, and free weights and taps. Consider the remaining branch with raw19 at clock one (coinciding with fixed raw13) and raw15/raw18 clocks \(u,v\) still free. The observed late-rank determinant reduces an order-twelve tableau here to live weights at both raws 18/19 and \(w_{19}B_{19,18}=w_{18}(1-v)\). The following first identifies the one exact unordered pair of scalar clocks, regardless of that tap, then supplies an original-adjoint constraint. It does not exclude the two physical assignments.

## A unique, real degree-eleven scalar quadrature pair

Let \(P\) be the monic product on the eight fixed scalar sites \(0,a=1/4,c_{10},c_{11},c_{12},c_{13}=1,c_{14},\gamma=c_{16}=c_{17}\). In the old eleven-site rule write \(d=c_{15}^{\rm old}<f=c_{19}^{\rm old}<e=c_{18}^{\rm old}\), \(S=(X-d)(X-f)(X-e)\), and \(\alpha_z=\mu^{\rm old}_z P(z)\) for \(z=d,f,e\). All old sites are exact and distinct. Set \(m_k=\int_0^1 X^kP(X)\,dX\) for \(0\le k\le3\). The old quadrature is exact here (degrees eight through eleven), and all eight fixed factors vanish, so \(m_k=\sum_z\alpha_z z^k\) with only the three old mover evaluations.

For any current \(u,v\), the degree-ten polynomial \(P Q\), \(Q=(X-u)(X-v)\), vanishes at every actual output site, regardless of coincidences or zero masses. Thus exact quadrature through eleven gives
\[
\int P Q=\int X P Q=0 .
\]
The two equations say \((\alpha_z Q(z))_z=\lambda(1/S'(z))_z\), since the moment rows \((1)_z,(z)_z\) have this one-dimensional kernel by elementary three-node interpolation. In particular \(\lambda\ne0\): a monic quadratic cannot vanish at all three old distinct nodes. Monicity then says \(\lambda D=1\), where
\[
D=\sum_{z=d,f,e}\frac{1}{\alpha_z S'(z)^2},\qquad
Q(X)=\frac{1}{D}\sum_{z=d,f,e}
       \frac{\prod_{y\ne z}(X-y)}{\alpha_z S'(z)^2}.
\]
The formula is exact over the old real coefficient field and determines the unordered pair once \(D\ne0\), not by root fitting.

**Strict signs directly from archived byte bands.** At scale \(2^{-768}\) the archived endpoints have the following leading-byte bands in units \(1/256\); \(a\) and raw13 are literal. This table imports only coarse bands, not evaluated products.
\[
\begin{array}{c|rrrrrrrrr}
z&d&c_{11}&a&f&c_{10}&c_{14}&\gamma&c_{12}&e\\ \hline
256z\ \text{between}&18,19&20,21&64&71,72&106,107&147,148&200,201&222,223&229,230 .
\end{array}
\]
For \(d,f,e\) there are respectively seven, five and one fixed roots of \(P\) above the point, so \(P\) is negative at all three. The old raw15 and raw19 masses are negative, old raw18 positive, with \(|\mu_d|<1/256\) (at most 190 magnitude hex digits) and \(\mu_e>1/4\) (leading byte 59 hex of 192 magnitude digits). Therefore \(\alpha_d,\alpha_f>0>\alpha_e\). For the eight fixed roots \(0,c_{11},a,c_{10},c_{14},\gamma,c_{12},1\) in that order, the ratios \(|d-z|/|e-z|\) are strictly bounded by
\[
1/8,\ 1/64,\ 1,\ 1,\ 2,\ 8,\ 64,\ 16.
\]
For example the second is at most \(3/208<1/64\), the seventh at most \(205/6<64\); the others compare respectively \(19/229,\ 46/165,\ 89/122,\ 130/81,\ 183/28,\ 238/26\) to their indicated bounds. Thus \(|P(d)/P(e)|<32\), and \(\alpha_d/|\alpha_e|<1/2\). As \(e-f>f-d\), \(|S'(d)|/|S'(e)|=(f-d)/(e-f)<1\). The positive \(d\) term of \(D\) alone strictly outweighs the \(e\) term, and the \(f\) term is positive. In particular \(D>0\) without a candidate calculation.

With \(\lambda=1/D>0\), \(Q(d)>0,\ Q(f)<0,\ Q(e)<0\). In the displayed interpolation formula for \(Q(1)\), the ratio of the positive \(d\) term to the magnitude of the negative \(e\) term is
\[
\frac{|\alpha_e|}{\alpha_d}
 \left(\frac{e-f}{f-d}\right)^2 \frac{1-e}{1-d}
 >2(5/2)^2(1/10)=5/4 .
\]
Here \(e-f\ge157/256,\ f-d\le54/256,\ (1-e)/(1-d)\ge26/238\) follow from the same byte bands. The \(f\) term is also positive. Hence \(Q(1)>0\) and the two distinct simple real roots are respectively in \((d,f)\) and \((e,1)\). Neither can be at the unweighted third contact \(\rho=1/2\), which is strictly between \(f\) and \(e\).

The exact identity
\[
m_0m_2-m_1^2
 =(\alpha_d\alpha_f\alpha_e)\!
   \prod_{z<y}(z-y)^2\, D<0
\]
follows by expanding the left side as \(\sum_{z<y}\alpha_z\alpha_y(z-y)^2\) and comparing the three terms on the right. For \(Q=(X-u)(X-v)\) the mover cardinal numerators are \(g_u=m_1-vm_0,\ g_v=m_1-u m_0\), with product \(m_1^2-m_0m_2>0\) by \(\int P Q=0\). If either mover collided with a fixed site, \(P Q/(X-\text{mover})\) would still vanish at all actual sites while integrating to its nonzero \(g\), contrary to degree-nine quadrature. In particular no mover hits \(0,a,\gamma\) or the already repeated site one. All ten scalar labels are distinct, and both mover weights are necessarily live by their cardinal formulas. Conversely those ten site cardinal weights give an exact degree-eleven **scalar** rule: divide any polynomial of degree at most eleven by \(P Q\), use cardinal interpolation on the degree-at-most-nine remainder, and use the two exact integrals on the quotient of degree at most one. This earns scalar existence and uniqueness up to the two physical assignments \(u,v\), not a tableau. No fixed mass or either individual repeated-row weight has to be live.

## One genuine first/second-host reduction on physical rows

Keep \(K=X(X-a)(X-\rho)\), \(q_0=wB\), and \(\sigma=q_0-w(I-C)\). Use the original host-only erasure, not preservation of other conditions. True first hosts of unmarked sources through size eleven give \(q_0 h(c)=\int Jh=\int (1-X)h\) on \(K\mathbb P_7\): the two original normalized size-six/seven unmarked contrasts start \(K\mathbb P_1\) and the genuine bushes of sizes 6–11 add the consecutive leading cofactor degrees 2–7. Exact scalar quadrature gives the same read for \(w(I-C)\), since the forward weighted reads vanish and \((1-X)h\) has degree at most eleven. There are now **eight** distinct suffix label sites, all off \(K\), so degree-seven interpolation forces the sum of the physical \(\sigma\) entries at each site to be zero. Strictness gives \(\sigma_{19}=0\) at clock one and therefore \(\sigma_{13}=0\) too. Every singleton entry is zero. Only the physical raw16/17 contrast can remain, with \(\sigma_{16}=-\sigma_{17}\).

For the next read, do not extrapolate the previous size-nine mask bank. The genuine size-ten normalized bush adds cofactor degree six to the original unmarked \(K\mathbb P_5\). Thus the exact second-host proof, at exponent zero, earns \(\sigma B h(c)=0\) on all of \(K\mathbb P_6\): the largest actual source size is ten and its double host has order twelve. Its forward counterterm is in \(K\mathbb P_2\), already paid, and the ordinary and extra-leaf first hosts used to subtract \(w(I-C)B\) have order at most twelve. Since the only potentially contributing recipients in \(\sigma\) are the actual raws16 and17, **strictness places every column of \(\sigma B\) in raws10–16**. The seven clocks there are distinct and off \(K\): these are the five early fixed donors, the new \(u\), and the first physical \(\gamma\), before its equal-clock mate. The other duplicate at raw19 is later and never enters. Degree-six interpolation in the genuine read therefore gives \(\sigma B=0\) on physical columns, not just on groups. In particular if \(\sigma_{17}\ne0\) the two actual B rows 16 and17 coincide, including zero internal tap \(B_{17,16}\). If the contrast vanishes, this argument gives no twin or forced-zero internal tap.

Thus all of the remaining order-twelve chart is confined to two exact scalar assignments, the already required live clock-one tap, and this physical support constraint. These conclusions add no new numerical replay and make no claim of compatible physical stages or of a new unrestricted ERK12 bound.
