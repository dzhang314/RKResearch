# A real twenty-stage DIRK method of exact order thirteen

**Result.** The seven-site [fourteen-stage inlet](../dirk14-degree-nine-five-proper-full-original-profile-inlet/README.md) can be completed by six actual lower-triangular rows and output weights to a **twenty-stage real DIRK method of order thirteen**. The new fifteenth stage has zero output weight and a nonzero diagonal. Four new interior stages and the final endpoint have nonzero weights. There is no order-fourteen claim: the original condition
\[
 \mathbf b^\top C^3 A\mathbf c^{\odot9}-1/140
              \in(-9.81,-9.77)\,10^{-10}
\]
already fails. This improves the achieved order of this specific twenty-stage constructive lane from twelve to thirteen; it does not improve the unrestricted order-fourteen stage bounds.

The exact real numbers are specified by the pinned inlet's polynomial roots and outward isolations, the quadratic and finite nonsingular linear systems below. The full physical \(20\times20\) matrix, \(20\) output weights, and \(20\) abscissae appear as outward decimal enclosures in **tableau.json**. These rounded numbers are for inspection and reuse at finite precision, not the exact certificate by themselves.

## 1. The scalar rule and the remaining polynomial integration

Use physical \(x=c\) throughout; \(Y=1-x\). Write \(z_0,\ldots,z_5\) for the six nonzero measured old sites and \(B(x)=x\prod_{i=0}^5(x-z_i)\). Let \(\omega=a+bY\) for the two pinned geometry parameters \(a\approx-.143181,\ b\approx.399272\); this scalar \(b\) is not an output weight. Put \(I p(x)=\int_0^x p(t)\,dt\). The moment equations of the inlet give
\[
 I(B\omega^m)-B\omega^{m+1}/(1-(m+1)b)
 \quad\perp\quad Y,\ldots,Y^{5-m},\qquad 0\le m\le4.             \tag{1}
\]
Indeed \(B=-P\omega/b\) with \(P=x\prod_{i=0}^4(x-z_i)\); substitute \(Q=Y^k\omega^{m+1}/(1-(m+1)b)\) into \(\int P(\omega Q'-Q)=0\), valid for monomials \(Y^2,\ldots,Y^7\), and use Fubini. For \(m=5\) no moment is needed. Thus on the powers \(\omega^m\) define
\[
            L(\omega^m)=\omega^{m+1}/(1-(m+1)b).
\]
All divisors used are nonzero.

In physical order take the six new sites
\[
 d=.39,\quad v=.56,\quad w=.67,\quad u_-,\quad u_+,\quad 1 .
\]
The abscissa \(d\) has no output mass. Set \(Q=B(x)(x-1)(x-v)(x-w)\) and choose \(x^2-\sigma x+\pi\) so \(\int Q(x)(x^2-\sigma x+\pi)\{1,x\}\,dx=0\). The \(2\times2\) system is nonsingular; the quadratic's two distinct real roots are \(u_-\approx.527988,\ u_+\approx.780789\). These four new interior sites and the endpoint join the seven old measured sites. On these twelve sites the unique interpolatory quadrature is exact through degree thirteen by polynomial division by its degree-twelve hull and the two identities just imposed. The separation exceeds .02 and every one of these twelve masses has magnitude \(>.018\). Set all other output weights, including the helper's, to zero.

## 2. Construct the six physical rows

Write \(w_i\) for the six new output weights, \(x_i\) for their sites, \(\lambda_i=w_i B(x_i)\), and \(\Omega_i=\omega(x_i)\). All six \(B(x_i)\) are nonzero. The following calculation uses a normalized lower triangular \(6\times6\) matrix \(T\): the physical new-to-new entries are \(N_{ij}=B(x_i)T_{ij}/B(x_j)\). For \(0\le m\le5\) define
\[
 \begin{split}
 s_m&=\frac{\int_0^1 [I(B\omega^m)-B L(\omega^m)]}{\lambda_6},\\
 \mathbf r_m&=T\boldsymbol\Omega^{\odot m}
       -L(\omega^m)(\mathbf x)-s_m\mathbf e_6,\\
 \mathbf d_j^\top&=(\boldsymbol\lambda\odot\mathbf Y^{\odot j})^\top T
             -(\boldsymbol\lambda\odot\mathbf Y^{\odot(j+1)})^\top/(j+1).
 \end{split}                                                       \tag{2}
\]
Here index 1 is the helper, index 6 the endpoint, and \(Y_i=1-x_i\). Require
\[
 \mathbf r_0=0,\quad (\mathbf r_1)_i=0\ (i=2,\ldots,6),
 \quad \mathbf d_0=\mathbf d_1=0,\quad
 (\mathbf d_2)_1=0,\quad \mathbf d_2^\top\boldsymbol\Omega^{\odot2}=0.       \tag{3}
\]
These are linear, not nonlinear fitting constraints. The free gauge is \(T_{5,2}=0\). The replay solves a nonsingular \(21\times21\) system: impose all eleven forward equations in (3), entries 1,2,5,6 of \(\mathbf d_0\), entries 1,2,3 of \(\mathbf d_1\), both second-adjoint equations, and the gauge. Why are the omitted entries automatic? For \(m=0,1\), scalar quadrature, (1), and (2) give \(\mathbf d_0^\top\Omega^m=\lambda^\top\mathbf r_m=0\) and \(\mathbf d_1^\top\Omega^m=(\lambda\odot Y)^\top\mathbf r_m=0\); any possible error is on the zero-weight helper. Hence the two omitted \(\mathbf d_0\) coordinates vanish by the two-point Vandermonde system. The last \(\mathbf d_1\) coordinate is zero on account of \(Y_6=0\); the other two omitted entries also vanish by Vandermonde. In particular \(T_{66}=0\).

To complete the actual rows on the old coordinates, use the seven scalar columns \(1,x,\ldots,x^6\) together with the seven physical clock-padded old defects from the [rough-coordinate minor](../dirk14-five-proper-inlet-thirteen-distinct-output-obstruction/README.md). These fourteen columns are independent: the seven measured sites separate the scalars, and the seven old rough entries separate the last columns. To each scalar input \(x^i\) attach \(p=x^i\); to each rough column attach \(p=0\). For each of these fourteen inputs \(v\) let \(q=Ip+e\), where \(e\) is the unique degree-at-most-nine polynomial vanishing at 0, orthogonal to \(Y,\ldots,Y^4\), such that \(q(x_j)=(A_{\rm old}v)_j\) on the seven measured old rows. Existence is the original through-tenth profile statement (these rough columns have grade at most nine); the pinned original minor gives uniqueness. The actual new row on the old columns is uniquely determined by applying it to these fourteen basis inputs. Its desired value at \(x_i\) is \(q(x_i)-\sum_{j\le i}N_{ij}p(x_j)\); at the endpoint additionally subtract \(\int(q-Ip)/w_6\). This constructs all 120 possible entries of the six-by-twenty block, including its required zeros. It gives the stated row sums.

## 3. Why the reduced equations prove all the original order conditions

Associate a reference polynomial \(p_t\) to each genuine tree. On the old measured rows it agrees with the actual stage profile. At low grades these are exactly the pinned seventh through tenth polynomials. For arbitrary actual old input \(v\) with a polynomial \(p\) agreeing on the seven measured sites, decompose \(v\) in the fourteen old basis columns. Combine their attached polynomials to give \(p_0,q_0\). Then \(p-p_0=B l\). The model unary output is \(q=q_0+B L(l)\); define the model at a branching root by the product of the child unary outputs. The base is the constant one. Through size ten this agrees with the pinned model: the two unary candidates have the same true old values and their difference is in the size-ten Jacobi space with injective old evaluation, by (1). This also avoids attributing a special profile to a merely formal vector. Thereafter induction gives \(\deg p_t\le n-1\), with \(n=|t|\), and with exact scalar stage profile \(h_t(x)=n x^{n-1}/t!\),
\[
       \int_0^1 Y^j(p_t-h_t)=0,\qquad 1\le j\le14-n,\quad n\le13.       \tag{4}
\]
For a unary extension the fourteen basis defects are already orthogonal through \(Y^4\), sufficient from this grade onward. For the rest \(\deg l\le n-8\) on an input of size \(n\); (1) supplies exactly the required moments of \(I(Bl)-B L(l)\). Integration raises the grade by one by Fubini. At a branching root no two nonzero model stage discrepancies can multiply before size fifteen: the first nonzero unary-produced discrepancy has size eight. The other factors are scalar powers, and multiplication by \(x^k=(1-Y)^k\) preserves the correspondingly shorter list of moments. These observations prove (4).

At the endpoint take the reference value \(p_t(1)-\int(p_t-h_t)/w_6\); use the unaltered \(p_t\) at the other sites. The resulting reference output is exactly \(1/t!\) by twelve-site scalar quadrature. This endpoint choice respects branching up through the grades considered: for a single nonzero discrepancy \(e\) multiplied by a scalar \(x^k\), (4) gives \(\int x^k e=\int e\), and at the endpoint \(x=1\). For a unary extension, \(\int I(p_t-h_t)=\int Y(p_t-h_t)=0\), so its endpoint correction is exactly \(-\int(q-Ip_t)/w_6\), as used in the actual row restoration. The vanishing endpoint self prevents an extra input correction in \(N\).

It remains to control the actual errors. Divide the six actual-minus-reference stage deviations by \(B(x_i)\), coordinatewise. If \(l=\sum l_m\omega^m\) in the preceding decomposition, then *on a unary extension* the normalized error is exactly \(T\) times the child's normalized error plus \(\sum l_m\mathbf r_m\), by the constructed physical rows. The input degree shows that a term involving \(\mathbf r_m\) first enters at size \(9+m\). At a branching root, a normalized error is multiplied only by scalar powers through size thirteen: two such errors, or an actual error times a nonzero reference discrepancy, are well beyond this grade. Consequently each possible output error through order thirteen is a linear combination of
\[
 \boldsymbol\lambda^\top W\,\mathbf r_m,\qquad
 0\le m\le4,\quad \operatorname{length}(W)\le4-m,                         \tag{5}
\]
where \(W\) is a word in \(T\) and multiplication by \(Y\) (multiplication by \(x\) is \(1-Y\)). This is a sufficient spanning list, not a claim of independent defects.

All pairings (5) vanish. First \(\mathbf r_0=0\), and \(\mathbf r_1\) is supported on the helper with zero weight. For an initial \(T\) or \(YT\) in a word, use \(\lambda^\top T=\lambda^\top Y\) and \(\lambda^\top YT=\lambda^\top Y^2/2\), with \(Y\) now the diagonal matrix of the \(Y_i\). For \(\mathbf r_1\) the only new length-three case is \(\lambda^\top Y^2T\mathbf r_1\); it vanishes because \((\mathbf d_2)_1=0\). For \(\mathbf r_2\), words have length at most two. The last direct pairing \(\lambda^\top Y^2\mathbf r_2\) equals \(\mathbf d_2^\top\Omega^2=0\) by (1) and exact scalar quadrature. The shorter direct pairings reduce in the same way to \(\mathbf d_0^\top\Omega^m=0\) or \(\mathbf d_1^\top\Omega^m=0\), using the endpoint correction only when no \(Y\) factor is present. This also handles the remaining \(m=3,4\). Thus every true elementary weight through order thirteen is exact.

## Verification and export

Run python replay.py with python-flint and SymPy and compare stdout to expected.txt. It verifies the pinned upstream manifest, the guarded scalar and linear solves, literal row sums and adjoints, all **20,299** original trees through order thirteen, and the separated order-fourteen failure. The last test is an actual size-fourteen tree with three leaf children and one nine-leaf corolla child. The exact identities follow from (1)–(5), not merely from intervals containing zero. Run python export_tableau.py to regenerate tableau.json. The entries are physical coefficients, not the normalized \(T\) or the old inlet's unscaled coordinates. No Lean certification is claimed.
