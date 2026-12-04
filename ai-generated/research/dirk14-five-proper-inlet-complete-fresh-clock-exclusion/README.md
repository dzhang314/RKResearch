# A fixed fourteen-row inlet cannot be completed at six fresh, distinct abscissae

**Theorem.** Fix the fourteen real DIRK rows of the [through-tenth inlet](../dirk14-degree-nine-five-proper-full-original-profile-inlet/README.md). Append six lower-triangular stages with pairwise distinct real abscissae, none equal to an old abscissa. No choice of their coefficients or of the twenty signed output weights has order fourteen.

This includes arbitrary zero weights, in particular the zero-weight-helper geometry that gives an [actual order-thirteen tableau](../dirk14-twenty-slot-zero-weight-helper-original-order-thirteen/README.md). It does not exclude a shared abscissa or a change to the fourteen rows. It does not improve the DIRK14 stage interval.

## At least five of the six new stages would have nonzero weights

The [old-weight theorem](../dirk14-five-proper-inlet-all-old-rough-weights-forced-off/README.md) forces the seven old rough weights to vanish. Only the seven old measured sites, whose monic node polynomial is \(B\), and the new sites can contribute. Let \(Z\) be the set of new sites with nonzero weight and \(k=|Z|\). The case \(k=6\) is already [excluded](../dirk14-five-proper-inlet-thirteen-distinct-output-obstruction/README.md). Suppose \(k\le5\).

Take one of the inlet's original order-eight stage discrepancies whose values on the seven old measured sites are a nonzero multiple of \(j=x(1-27x+225x^2-825x^3+1485x^4-1287x^5+429x^6)\). Multiplying by \(Q=\prod_{z\in Z}(x-z)\) eliminates every unknown new contribution. Order fourteen and exact scalar quadrature give \(\int_0^1 Qj=0\), since \(\deg Q\le5\). But \(\int j=1/56\) and \(\int(1-x)^i j=0\) for \(1\le i\le6\). Hence \(Q(1)=0\): **one new live site is the endpoint \(1\)**.

If \(k\le4\), pad the other new live nodes to three real numbers, with associated monic cubic \(R\). Every quadrature node of nonzero weight is a root of \(B(x)(x-1)R(x)\). The thirteen-degree scalar rule therefore requires
\[
       \int_0^1 B(x)(x-1)R(x)x^i\,dx=0,\qquad i=0,1,2.
\]
These three equations determine a unique monic cubic (the replay separates the matrix determinant from zero). Its discriminant is in \((-1.2571,-1.2570)10^{-5}\), so it cannot have three real roots, even counting multiplicity. Thus the only remaining possibility is \(k=5\): four proper live sites, the live endpoint \(1\), and one dead stage \(D\) at abscissa \(d\).

## The values on the five live stages are already determined

Write \(c_o\) for the original fourteen abscissae and \(w\ne0\) for the new endpoint weight. For a genuine rooted tree \(t\) of size \(n\le10\), let \(S_t(x)=nx^{n-1}/t!\) be its scalar stage profile. The pinned inlet supplies a polynomial \(p_t\) of degree at most \(n-1\) that gives the actual old measured stage values. For \(n\le7\), \(p_t=S_t\); for \(8\le n\le10\), \(p_t-S_t\) vanishes at the origin and is orthogonal to \((1-x)^i\), \(1\le i\le14-n\). Put \(m_t=\int_0^1(p_t-S_t)\).

On the four proper live new sites the actual stage values **must equal** \(p_t(c)\); on the endpoint they must equal \(p_t(1)-m_t/w\). Indeed, these prescribed values together with the old measured values give exactly the required padded tree moments through degree \(14-n\): the endpoint correction fixes the constant moment, and the positive powers of \(1-x\) kill that correction. Polynomial quadrature is exact. The actual values have the same moments, and five independent moments separate five distinct live abscissae since \(14-n\ge4\).

Use linear extension to mixed combinations of trees through size nine. For such a combination \(v\) write \(p_v,m_v\) for the corresponding combinations. For its unary extension write \(q_v=p_{[v]}\). The difference \(q_v-Ip_v\), with \(Ip(x)=\int_0^x p\), belongs to
\[
 V_{10}=\{r:\deg r\le9,\quad r(0)=0,\quad\int_0^1(1-x)^i r(x)\,dx=0\ (1\le i\le4)\}.
\]
This follows from \(I S_t=S_{[t]}\) and integration by parts on each of the preceding moment conditions. Values on the old measured sites determine a member of \(V_{10}\) uniquely by the certified inlet minor. Consequently \(q_v\) depends only on the fourteen old components \(v_o\) and \(p_v\): the old unary values are the actual old tableau applied to \(v_o\). In particular if \(v_o=0,p_v=0\), then \(q_v=0\).

## The first proper live stage cannot have the necessary predecessor

Let \(P\) be the earliest of the four proper live new stages. Only the dead stage \(D\) and the live endpoint \(E\) can occur between the old rows and \(P\). A term from a later stage means zero below.

The eight linear coordinates on all original inputs through size eight,
\[
             \big((v_i-p_v(c_i))_{i\text{ old rough}},\,m_v\big),
\]
span \(\mathbb R^8\). Indeed the replay exhibits eight original tree discrepancies giving an invertible minor. The last coordinate in that minor is the physical eighth discrepancy at the scale anchor; its conversion to \(m_v\) is multiplication by the same nonzero factor \((56j(s))^{-1}\). In particular, a combination with vanishing first seven coordinates and nonzero mass exists. Subtracting its scalar polynomial \(p_v\) via scalar corollas makes \(v_o=0,p_v=0\), without changing the mass.

**If \(D\) is not tapped by \(P\)**, apply the previous combination at \(P\) to its unary extension. The old data, the current input, and the proper unary output all vanish. The endpoint input is \(-m_v/w\ne0\); if it is present its coefficient must therefore vanish. Thus \(P\) can only see the old rows and its own diagonal. The [two original grade-nine inputs](../dirk14-five-proper-inlet-thirteen-distinct-output-obstruction/README.md#step-2-two-input-vectors-require-incompatible-diagonals-at-the-first-new-stage) with zero old data and models \(B,B\omega\) have proper unary outputs \(B\omega/(1-b),B\omega^2/(1-2b)\), respectively. This uniqueness uses just the old evaluation on \(V_{10}\), obtained above, not six live new stages. Since \(B(c_P)\ne0\), the two requirements on the same diagonal force \(\omega(c_P)=0\), an old abscissa. This contradicts freshness.

**If \(D\) is tapped**, it precedes \(P\). Solve the actual unary equation at \(P\) for the value of \(v\) at \(D\). For all inputs through size nine this value factors linearly through \(v_o,p_v,m_v\): the proper output is \(q_v(c_P)\), the proper input is \(p_v(c_P)\), and if present the endpoint is \(p_v(1)-m_v/w\). Subtract the scalar corolla combination representing \(p_v\); its actual value at \(D\) is \(p_v(d)\). The remaining old measured coordinates and model are zero. Thus there exist fixed coefficients \(\eta_i,\delta\) with
\[
     v_D=p_v(d)+\sum_{i\text{ old rough}}\eta_i(v_i-p_v(c_i))+\delta m_v .
\]
This representation only uses linearity on a subspace of a finite-dimensional real space.

Now multiply an input through size eight by its abscissa (add a leaf to the root). The new model is \(xp_v\), by the inlet's uniqueness and the grade-eight shape, and \(m_{Cv}=m_v\) since \(\int(1-x)(p_v-S_v)=0\). Comparing the displayed identity for \(Cv\) with \(d\) times the identity for \(v\) gives
\[
       \sum_i\eta_i(c_i-d)(v_i-p_v(c_i))+\delta(1-d)m_v=0 .
\]
The full eight-dimensional span and the distinctness of \(d\) from all these abscissae give \(\eta_i=\delta=0\). The dead stage, too, equals \(p_v(d)\) through size nine. In particular **all six new stages have exact scalar profiles through size seven**.

At this point the [thirteen-distinct-coordinate argument](../dirk14-five-proper-inlet-thirteen-distinct-output-obstruction/README.md#step-1-reduce-the-native-adjoint-identities-to-thirteen-distinct-abscissae) applies even with this dead stage. For clarity, its use of nonzero weights is precise: six live weights were initially used only to earn purity through size seven, now proved independently. The seven padded low discrepancies are therefore still supported on the seven old rough coordinates and span them. The covectors \(b^\top(I-C)^i A-b^\top(I-C)^{i+1}/(i+1)\), \(i=0,1,2\), vanish on this subspace. On the remaining thirteen distinct coordinates, polynomial moments force the first two covectors to vanish (the second uses a nonzero old eighth discrepancy). The final two physical weights are nonzero because the sole dead stage precedes the first of four proper live stages. Those two weights force the final abscissa to be \(1\) and the third covector to be a nonzero multiple of the barycentric covector off the final endpoint. Neither assertion needs every earlier weight to be nonzero. This determines the same polynomial models through size eleven on all twelve nonterminal sites, including the dead stage, with the same \(V_{10}\) unary uniqueness. Applying the two inputs \(B,B\omega\) now at the **first new physical stage** gives the same incompatible diagonals. This exhausts all chronologies.

The replay uses python-flint and SymPy, pins the three proof packets it relies on, and checks the new minor and cubic bounds using outward balls. This is an exact real fixed-inlet obstruction, not a Lean theorem or an unrestricted bound.
