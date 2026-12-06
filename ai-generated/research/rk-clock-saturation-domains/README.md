# Clock-saturated RK tableaux: exact coefficient-domain criterion and robustness

Status: general mathematical proof, independently audited §§1–5 and exact standalone replay passed. No Lean compilation. The ordinary quadrature node polynomials and their roots are classical. The point here is their exact coefficient-domain obstruction for all three tableau classes with a fixed minimal clock count, their constructive sufficiency under the structural restrictions, and robustness of the clock data even with unbounded internal coefficients. No new unrestricted ordinary stage minimum is claimed.

Let \(m\ge1\) be the number of distinct entries of \(\mathbf c=A\mathbf1\); let \(\epsilon=1\) if zero occurs and \(0\) otherwise. The [clock-defect quotient theorem](../rk-clock-defect-quotient) proved \(p\le D=2m-\epsilon\) over every nonzero commutative ring. Call the clock count saturated when \(p=D\), where order means the usual denominator-cleared tree equations. This includes the scalar quadrature conditions through degree \(D-1\), denoted here by
\[
 \mu_j\coloneqq\mathbf b^T\mathbf c^{\odot j}=(j+1)^{-1},\qquad 0\le j<D.
 \tag{1}
\]
All integers through \(D\) are units under these equations.

## 1. The exact node polynomial is forced, without a field or order structure

Write \(n=m-\epsilon\), the number of nonzero clocks, and let \(\xi_1,\ldots,\xi_n\) be those clocks. Their monic node polynomial is
\[
 P(X)\coloneqq X^\epsilon S(X),\qquad S(X)\coloneqq\prod_{i=1}^n(X-\xi_i).
 \tag{2}
\]
The pointwise identity \(P(\mathbf c)=0\) implies, by (1),
\[
 \int_0^1 x^\epsilon S(x)x^k\,dx=0,\qquad 0\le k<n.
 \tag{3}
\]
The integral denotes the formal polynomial antiderivative evaluated at the endpoints, involving only the paid unit denominators. Indeed \(\deg(x^kP)\le m+n-1=D-1\).

The \(n\) unknown lower coefficients of the monic degree-\(n\) polynomial \(S\) have an invertible linear system in (3). Its matrix is the Hilbert submatrix \(((i+j+\epsilon+1)^{-1})_{0\le i,j<n}\); by the Cauchy formula its determinant is a unit, since all numerator differences and denominator integers are at most \(D\). (The \(n=0\) polynomial is one.) The unique solution is the monic normalization of the integer polynomial
\[
 J_{n,\epsilon}(X)\coloneqq
 \sum_{k=0}^{n}(-1)^{n-k}\binom nk\binom{n+k+\epsilon}{n}X^k.
 \tag{4}
\]
In fact
\[
 X^\epsilon J_{n,\epsilon}(X)
 =\frac1{n!}\frac{d^n}{dX^n}\bigl[X^{n+\epsilon}(X-1)^n\bigr],
\]
as seen by termwise differentiation. Integrating by parts \(n\) times proves (3) (each boundary term vanishes by the respective zero multiplicities). This is an integral coefficient identity with only the already paid denominators. The leading coefficient \(\binom{2n+\epsilon}{n}\) is a unit, since its product with \(n!(n+\epsilon)!\) is \(D!\). Thus
\[
 S(X)=\binom{2n+\epsilon}{n}^{-1}J_{n,\epsilon}(X).
 \tag{5}
\]
These are the shifted Legendre polynomial (when \(\epsilon=0\)), or the shifted Jacobi polynomial for weight \(x\) (when \(\epsilon=1\)).

Moreover, at saturation all clock differences are units, all aggregate output weights over clock classes are units, and all nonzero clocks are units. This follows from the unshifted size-\(m\) moment Hankel matrix \(H=V^T\operatorname{diag}(\beta_i)V\), where \(V_{ij}=\xi_i^j\) now includes the zero node if present and \(\beta_i\) sums the stage weights over that node. Its Cauchy determinant is a unit. Hence each factor of \((\det V)^2\prod\beta_i\) is a unit, including all differences of the nodes. When \(\epsilon=1\), comparison with zero makes the nonzero nodes units. Otherwise the shifted moment matrix with weights \(\beta_i\xi_i\) is also paid because \(p=2m\), and forces each \(\xi_i\) a unit. This step does not assume that distinct ring elements have unit differences.

The aggregate \(\beta_i\) are uniquely fixed by the first \(m\) moments, since the Vandermonde determinant is a unit. Thus the necessary clock data over any such ring is precisely a factorization of (5) into \(n\) monic linear factors with unit nonzero roots and all pairwise differences units, together with the distinguished zero clock if required. The polynomial is fixed; a ring can have different factorizations across its components, so no claim of a unique ordering or of a unique set of roots of a polynomial over a ring is needed.

## 2. Splitting is sufficient for ERK, DIRK and strict SDIRK with enough stages

Conversely, suppose \(D!\) is a unit in a nonzero commutative ring and (5) admits the just-described factorization. Put the \(m\) nodes in a fixed order, including zero if appropriate, and let \(\ell_j\) be their Lagrange polynomials. All inverses used to form these polynomials exist. The collocation tableau
\[
 A^*_{ij}\coloneqq\int_0^{c_i}\ell_j(x)\,dx,\qquad
 b^*_j\coloneqq\int_0^1\ell_j(x)\,dx
 \tag{6}
\]
has the given clocks. Polynomial division by \(P\) and (3) give exact quadrature through degree \(D-1\). Interpolation gives \(dA^*\mathbf c^{\odot(d-1)}=\mathbf c^{\odot d}\) for all \(d\le m\). Swapping the order of two polynomial integrals and quadrature give
\[
 (\mathbf b^*)^T C^j A^*
       =(\mathbf b^*)^T(I-C^{j+1})/(j+1),\qquad
       0\le j\le m-\epsilon-1.
 \tag{7}
\]
Both integrands have degree at most \(D-1\). These elementary integral identities hold algebraically over the paid ring.

For completeness the primitive defect criterion proves full order \(D\), not just quadrature: the first possible primitive seed \(dA^*\mathbf c^{\odot(d-1)}-\mathbf c^{\odot d}\) has degree \(d\ge m+1\), so products of two defects cannot contribute through degree \(D-1\). Every defect through that degree is a linear combination of words in \(A^*,C\) on such seeds, with total length plus seed degree at most \(D-1\). Equation (7) reduces any paid word read by \((\mathbf b^*)^T\) to clock probes (each operation increases probe degree by at most one). On these seeds every such probe is zero by (1),(7), since
\[
 \frac d{j+1}\left(\frac1d-\frac1{d+j+1}\right)-\frac1{d+j+1}=0 .
\]
The empty ranges for small \(m\) pose no difficulty. Thus the collocation tableau has order at least \(D\) over the ring, and the clock ceiling makes that its exact order.

We can keep **exactly the same distinct clocks** under triangular restrictions, by unfolding the stage fixed-point equation for a finite number of degrees. In this paragraph \(\gamma\) is any chosen unit nonzero clock when a common nonzero diagonal is desired. Alternatively take \(\gamma=0\) if zero is one of the required clocks and an explicit tableau is desired.

Start with a single seed stage of diagonal \(\gamma\), clock \(\gamma\). For each of the levels \(k=1,\ldots,D-1\), introduce one stage for every required clock \(c_i\); within that level the only entries of \(A\) are its diagonal \(\gamma\). The entries from level \(k-1\) into level \(k\) are the matrix \(A^*-\gamma I\). At the first level collapse all these incoming entries in each row onto the single seed stage, giving coefficient \(c_i-\gamma\). No other entries are used. Thus every new row sums to \(c_i\); the tableau is lower triangular, with common diagonal \(\gamma\), and its clock set is the prescribed one. Put the output weights \(\mathbf b^*\) on the final level and zero on all earlier ones. The special case \(D=1\) with only zero clock is just the origin stage of weight one.

To prove this construction, let \(w_t^{(k)}\) be the vector of stage weights of rooted tree \(t\) on level \(k\), where \(w_t^{(0)}\) is the single seed weight repeated \(m\) times. By induction on \(k\) and then on tree grade, \(w_t^{(k)}=\boldsymbol\Phi_t(A^*)\) whenever \(|t|-1\le k\). Both sides have the constant leaf weights. For each child tree \(u\) at a root of grade at most \(k\), its grade is less than \(k\) and less than the parent grade. Thus both the previous-level weight and the same-level diagonal weight for this child are already equal to the collocation weight. Its extended child column on level \(k\) is therefore
\[
 (A^*-\gamma I) w_u^{(k-1)}+\gamma w_u^{(k)}
                       =A^*\boldsymbol\Phi_u(A^*).
\]
Multiplying over all children proves the induction. At level \(D-1\), every order condition through \(D\) is inherited exactly from (6). No convergence or analytic ODE assumptions are needed.

For \(\gamma\ne0\) this is a strict SDIRK tableau with \(1+m(D-1)\) stages, also a DIRK tableau. Use any unit nonzero clock as \(\gamma\). If only the zero clock occurs, strict SDIRK is impossible (its first clock equals its nonzero diagonal), but ordinary DIRK permits the explicit origin. For \(\gamma=0\) with zero among the clocks, the construction is an ERK. The zero-clock collocation row is zero and can be identified with the existing origin at every level, yielding \(1+(m-1)(D-1)\) stages; place its output weight at the origin. The same induction applies. If the required node set has no zero, ERK is impossible because its first clock is zero.

Consequently the factorization of the monic polynomial (5) with the stated unit properties is a necessary and sufficient coefficient-domain criterion for existence of clock-saturated RK methods with **no restriction on the number of stages**, for DIRK in both cases, for strict SDIRK whenever a nonzero node exists, and for ERK when zero is prescribed. The displayed stage counts are constructive upper bounds with that clock count, not minimum-stage claims. Over a characteristic-zero field, the factors of these rational polynomials are already simple, so the criterion is exactly containment of a splitting field. All real closed fields meet the splitting requirement (the real simple roots are interior; the statement is algebraic over \(\mathbb Q\)).

## 3. Over the rationals, only the elementary cases saturate

We give a proof for all \(m\), without a finite-order factorization table or a prime-distribution assertion. Over \(\mathbb R\), the monic orthogonal polynomial for positive weight \(1\) or \(x\) on \((0,1)\) has all roots distinct in \((0,1)\): otherwise multiply it by the product of its sign-changing interior factors (of strictly smaller degree), obtaining a nonzero integral of fixed sign, contrary to orthogonality.

### 3.1. Gauss clocks (no zero)

The polynomial \(J_{m,0}\) in (4) has constant term \((-1)^m\). Every rational real root in \((0,1)\), by the rational root theorem, is of the form \(1/v\) for an integer \(v\ge2\), hence at most \(1/2\). But the monic orthogonal polynomial is invariant under reflection up to its parity: \(S(1-X)=(-1)^m S(X)\), by uniqueness and reflection of the integral. For \(m\ge2\) its distinct roots include one strictly greater than \(1/2\). It cannot split over \(\mathbb Q\). (Indeed its only possible rational root is \(1/2\), occurring at odd \(m\).) At \(m=1\) the root is \(1/2\), the implicit midpoint case.

### 3.2. Left Radau clocks (including zero)

Now \(n=m-1\), and \(J_{n,1}\) has integer constant term \((-1)^n m\). Suppose its \(n\) interior distinct roots were all rational \(u_i/v_i\) in lowest positive terms. Each \(v_i X-u_i\) is primitive, so their product is primitive by Gauss's lemma. The integer polynomial \(J_{n,1}\), being a rational multiple of that product, is an **integer** multiple. Comparison of constant terms shows \(\prod_i u_i\) divides \(m\).

The key location claim is that at least \(\lfloor m/2\rfloor\) of these roots are strictly above \(1/2\). Here is a short proof supplying the relevant interlacing:

Let \(G_j\) be the monic uniform-weight orthogonal polynomials. They have reflection parity as before. Orthogonality and the leading terms give
\(XG_j=G_{j+1}+\alpha_jG_j+\beta_jG_{j-1}\), where
\(\beta_j=\int G_j^2/\int G_{j-1}^2>0\).
Inductively the signs of \(G_{j+1}\) at consecutive roots of \(G_j\) alternate, and the monic signs at the outside ensure the extra two roots, giving strict interlacing. This starts with the constant and degree-one polynomials. The node polynomial \(XS(X)\) is monic of degree \(m\), orthogonal to all degrees at most \(m-2\), and zero at \(0\), hence
\[
 XS(X)=G_m(X)+aG_{m-1}(X),\qquad
 a=-G_m(0)/G_{m-1}(0)>0 .
 \tag{8}
\]
Its signs at consecutive roots of \(G_m\) alternate by interlacing, so it has one nonzero root in each of their \(m-1\) open gaps. For odd \(m=2r+1\), the middle root of \(G_m\) is \(1/2\), giving \(r\) gaps entirely to its right. For even \(m=2r\), \(r-1\) gaps are wholly on the right. At \(1/2\), \(G_{m-1}=0\), and \(G_m\) has sign \((-1)^r\). This is also the sign of \(aG_{m-1}\) at the left central root of \(G_m\), while its sign at the right central root is opposite. Thus the nonzero root in the central gap lies strictly in the right half. This proves the location claim for both parities.

Each reduced fraction \(u_i/v_i>1/2\) in \((0,1)\) has \(u_i\ge2\). Thus \(\prod_i u_i\ge2^{\lfloor m/2\rfloor}>m\) for \(m\ge6\) (check \(m=6,7\), then increase by two). This contradicts divisibility. For \(m=5\), two numerators larger than one cannot both be factors of the prime \(5\) with product dividing \(5\). For \(m=4\), two such numerators would both have to be \(2\), and a reduced \(2/v\) strictly between \(1/2\) and \(1\) requires \(v=3\); the roots would coincide. For \(m=3\) the polynomial is \(10X^2-12X+3\), of nonsquare discriminant \(24\). Thus no left Radau polynomial with \(m\ge3\) splits over \(\mathbb Q\). The small cases \(m=1,2\) have respectively only the zero clock, or \(S(X)=X-2/3\); both are rational and realized by §2.

**Consequences for clock counts.** A rational ordinary RK method of any class and even order \(p\ge4\) needs at least \(p/2+1\) distinct clocks, rather than the general ceiling's \(p/2\): the latter would require the Gauss case. A rational ERK of odd order \(p\ge5\) needs at least \((p+3)/2\) distinct clocks, not just \((p+1)/2\), because zero is necessarily present and the latter would require left Radau saturation. The odd-order statement holds for any RK method with a zero clock. These are restrictions on the abscissae, not improvements claimed for the unrestricted stage-count table. There is no assertion that the next feasible clock count is always attainable over \(\mathbb Q\) at those orders.

## 4. Robustness of the saturated clock data

Now work over the reals, without assuming exact order. Keep the number of distinct clocks \(m\) and zero flag \(\epsilon\) fixed, and \(D=2m-\epsilon\). Define the bush residual
\[
 \delta\coloneqq\max_{0\le j<D}|(j+1)\mathbf b^T\mathbf c^{\odot j}-1|.
 \tag{9}
\]
When \(\delta\to0\), the clock polynomial, its individual distinct roots, and the aggregate weight of each clock class converge to the exact Gauss/Radau ones, at rate \(O_m(\delta)\) after ordering the roots. This is uniform over the internal coefficients and the individual signed weights: neither an upper bound on the entries of \(A,\mathbf b\) nor on the original clock magnitudes is assumed.

Indeed the actual moments \(\mu_j\) in (1) differ from their targets by at most \(\delta/(j+1)\). The identity \(P(\mathbf c)=0\) still holds exactly. The same orthogonality linear system as in (3) now has matrix \((\mu_{\epsilon+i+j})_{0\le i,j<n}\) and leading-column right side \(-(\mu_{\epsilon+n+i})_{0\le i<n}\). Since it differs by \(O_m(\delta)\) from a fixed invertible Hilbert matrix and its corresponding right side, its inverse is uniformly bounded for sufficiently small \(\delta\) and the solution (the lower coefficients of the **actual** monic polynomial) differs by \(O_m(\delta)\) from (5). This argument does not use any bound on the original clock magnitudes or signed weights. The case \(n=0\) is trivial.

The exact target roots are simple and interior. Choose disjoint fixed small intervals about them, all away from zero, with opposite endpoint signs. The coefficient bound preserves these signs for small \(\delta\). Each interval therefore contains an actual root and the degree is \(n\), so all roots are accounted for. On its interval the other linear factors of the fixed target polynomial are bounded away from zero; evaluating the coefficient error at the actual root gives the sharper distance \(O_m(\delta)\) to the target root. Thus all clocks are uniformly bounded and separated.

Next solve the first \(m\) actual moment equations for the aggregate weights using the Vandermonde matrix at these nodes. Its inverse stays bounded and varies by \(O_m(\delta)\), so the aggregate weights are likewise within \(O_m(\delta)\) of the exact ones. The latter are all positive: exact quadrature of the nonzero polynomial \(\ell_i^2\) of degree \(2m-2\le D-1\) gives its positive integral, equal to the \(i\)-th aggregate weight. Hence every aggregate remains bounded above and bounded strictly away from zero when \(\delta\) is sufficiently small. This does not force individual weights in a repeated clock class to be positive or bounded.

There is also a uniform positive bush-residual gap for any fixed requested order strictly above \(2m-\epsilon\). If no zero clock is specified, use an \((m+1)\)-by-\((m+1)\) moment Hankel matrix in degrees \(i+j\); if zero is specified, use an \(m\)-by-\(m\) shifted matrix in degrees \(i+j+1\). All entries lie in the requested budget. The actual matrix factors through at most \(m\), respectively \(m-1\), effective nodes and is singular. The target Hilbert matrix \(H_0\) is invertible, and if the requested relative bush error is \(\delta\), the induced maximum-row-sum norm of the perturbation is at most \(d\delta\) for matrix size \(d\). Thus \(\delta\ge1/(d\|H_0^{-1}\|_\infty)>0\), since a matrix within smaller inverse-normalized distance is nonsingular. This applies regardless of unbounded tableau coefficients.

Unlike the last statement, the rational splitting obstruction in §3 is purely exact: rational approximations to the distinct real Gauss/Radau roots with interpolatory weights yield arbitrarily small bush residual at fixed \(m\). Hence exact field restrictions should not be confused with a numerical residual gap.

## 5. What this says about individual stage defects

In a saturated tableau, for every raw defect \(\mathbf v\in F_a\) with \(a\le m-\epsilon\), all \(m\) clock probes \(\mathbf b^T C^j\mathbf v\), \(0\le j<m\), are paid and vanish. Since the clock differences are units, the Vandermonde equations give separately on each clock class
\[
 \sum_{i:c_i=x} b_i v_i=0 .
 \tag{10}
\]
In particular if that clock occurs at just one stage, its output weight is its unit aggregate, so every such defect is zero at that physical stage. At those singleton stages the normalized weight vectors of all trees through grade \(m-\epsilon\) match the exact monomial profile, including the primitive stage conditions through that degree. Over an ordered field, if every individual \(b_i\ge0\), then any defect of grade \(a\le m-1\) also has \(\mathbf b^T(\mathbf v\odot\mathbf v)=0\) by the paid product grade. It follows directly that every defect of that grade vanishes on every stage with \(b_i>0\). These are useful localized necessary conditions, not by themselves a complete stage-count obstruction: extra repeated or zero-weight stages may compensate for them.

Equations (10) and the exact clock quotient identify the remaining challenge as chronology and cancellation within clock classes. The present construction deliberately uses many such stages; it is a coefficient-domain result, not an optimal stage design.
