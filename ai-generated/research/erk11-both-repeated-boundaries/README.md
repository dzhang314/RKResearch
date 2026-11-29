# The three-carrier both-repeated boundary chart is impossible

**Real result.** In the all-live, maximal half-clock sole-late-carrier ERK11 chart with seventeen stages and three quadratic carriers at physical \(2,9,16\), both seventh boundaries cannot be repeated. The proof below is valid already over characteristic-zero fields with the stated inherited two-front flags. Combined with the ordered-field exactly-one-repeat and both-new exclusions, this removes the **entire three-carrier configuration over the reals and ordered fields** in that maximal chart. It does not exclude the two-carrier, nonhalf, weight-zero, or nonmaximal-rank branches and does not change the unrestricted 17–18 bound.

## 1. Actual marked chronology and zero first pool

Use the [two-front reduction](../ERK11-SOLE-LATE-CARRIER-TWO-FRONT.md), with original physical \(c_6=c_7=z\), \(c_{11}=c_{12}=w\). The plateau widths are \(a,b\ne0\), the physical right plateau \(d=1-b\), and the half-clocks \(h=a/2\), \(e=1-b/2\). The two fixed triples of active flank labels are
\[
                L=\{h,a,z\},\qquad R=\{e,d,w\}.
\]
Each triple has three distinct clock values by the two-front calibration. Its three guaranteed active physical rows are left \(3,4,6\) and right \(15,14,12\). Optional additional active rows \(5,7,13,11\) repeat respectively \(a,z,d,w\), and their responses differ from the guaranteed own read. Only physical 8 or 10 can supply an additional active clock. The two endpoint responses and the three carrier responses are zero.

The actual common grade-three response \(F\) has its first weighted pool \(\nu_t=\sum_{c_i=t} b_iF_i\) zero at every active label: there are at most eight labels and the eight paid powers through \(C^7 F\) give a full Vandermonde. Thus each active clock requires at least two active physical rows (every ordinary weight is live). The three carriers have one common clock \(\theta\) and their weights sum to zero by the grade-two carrier marker. They contribute no ordinary scalar mass, regardless of aliases. Similarly, all response-zero optional rows among \(5,7,13,11\) are already at one of the fixed flank clocks; they can add mass there but cannot add distinct scalar support. Only dormant rows 8 and 10 can add a genuinely new nonendpoint scalar site.

Let \(W=X^2(X-a)^2\), \(V=(1-X)^2(X-d)^2\), \(P=JW\), \(Q=\bar JV\). Use the **actual** repeated-boundary quartics \(m_L,m_R\) and their primitives, with models
\[
 M=(X-z)W',\quad N=(X-w)V',\quad
 P_M=(X-z)W-P,\quad Q_N=-(X-w)V-Q .
\]
The right expression is the reflected physical model: taking the own variable \(1-X\) gives the two cancelling signs in the marked quartic, and integration from \(X\) to 1 gives the displayed right primitive. Both marked quartics are literal scalar model evaluations at every noncarrier and zero at every carrier; they vanish through their own seventh boundary. Put \(p_M=A m_L\), \(r_N=A^\star m_R\). Their mixed paid product is supported only at row 9. Both reads there are live because that actual middle anchored row is a nonzero multiple of the respective plateau evaluation and
\(P_M(a)=-a^5/30\), \(Q_N(d)=-b^5/30\).
Thus \(J=\int P_MQ_N=b_9(p_M)_9(r_N)_9\ne0\). Strictness also makes the two adjacent quartic reads \(m_L(8),m_R(10)\) live.

Write \(x=c_8,y=c_{10}\), \(H=\int M Q_N=\int P_M N\), \(C_1=\int X M Q_N\), \(B_1=\int X P_M N\). The products \(m_L r_N\) and \(p_M m_R\) are supported only at physical 8 and 10 respectively, so their paid grade-ten shifts give \(Hx=C_1,Hy=B_1\). Integrating the derivative of \(X P_M Q_N\) gives \(B_1-C_1=J\); both boundary values vanish. In particular
\[
                              H(y-x)=J\ne0.
\]
There is no assumption of a sign for the mixed mass. The middles have **distinct** clocks, and no active middle can add a genuinely new label: a new nonzero response could not have a second hit at its clock.

All these are original ordinary/mixed payments through total grade ten. No reverse ordinary order eleven is used: the actual reverse pure space through grade four is already common, and the degree-five mixed pairing uses the earned adjoint annihilator.

## 2. Disjoint fixed triples: the forced half-cross has no width

If \(L\cap R=\varnothing\), both half-labels need a partner since each appears only once on its own flank. The two middles must supply them. The live \(m_L(8)\) forbids \(x=h\), and live \(m_R(10)\) forbids \(y=e\), because each is a literal scalar model read at a noncarrier and its own derivative model vanishes at its half-clock. Therefore **\(x=e,y=h\)**.

The actual quartic product \(m_Lm_R\) is then identically zero, not just a weighted zero. Its only possible overlap is physical 8, 9, 10; the right marked vector is zero at 8 by its own half-clock, both vanish at the carrier 9, and the left marked vector is zero at 10 by its own half-clock. It follows that
\[
          \int X^jMN=0\quad(j=0,1,2).
\]
Let \(g_j=\int X^j W'V'\). The three equations are \(g_{j+2}-(z+w)g_{j+1}+zw g_j=0\); hence the \(3\times3\) associated Hankel determinant \(D_*(a,b)\) vanishes (up to the harmless column order and signs used in the replay). This is a polynomial of bidegree \((6,6)\).

The two **actual** shifted primitive products additionally give
\[
   \int (X-e) M Q_N=0,\qquad \int (X-h)P_MN=0.
\]
For the last row, let \(\mathcal K(a,d)\) be the normalized inverse mixed Gram so that \([\ell_a,r_d^{\rm ev}]=ab\mathcal K(a,d)\). The actual carrier 9 mixed diagonal and \(J=b_9(p_M)_9(r_N)_9\) give
\[
                       \mathcal K(a,d) J=a^4b^4/900 .
\]
Both plateau primitive signs are negative, so the right side has **positive** sign in this model. This uses the true middle Gram with bases \(X^{i+1},(1-X)X^j\), not a cubic response pool. No division by the signed \(H\) or a derivative pivot is made.

These six rows are homogeneous linear equations on \((1,z,w,zw)\), when viewed as coefficient rows in the order \(1,z,w,zw\). Let \(B_{0134},B_{0135},B_{0234}\) be the indicated zero-indexed \(4\times4\) minors (rows 0–2 are the three quartic-product moments, rows 3–4 are the two shifts, row 5 is the carrier diagonal). All vanish and their bidegrees are \((9,9),(12,13),(9,9)\). None needs a width deflation. The three exact primitive-input integer \(b\)-resultants against \(D_*\) have degrees **108,150,108**, equal to their Sylvester bounds. They use 8, 11 and 8 CRT primes with a coefficient-height bound and independent modular multivariate image for each. Their first two gcd has degree 24 (irreducible degrees 4 and 20); **the common gcd of all three has degree zero**. This excludes every affine width pair, including any special leading degree loss. The proof uses no numerical real root search or positivity of the signed quartic integrals.

## 3. One or two matched fixed labels: active and scalar support conflict

Let \(k=|L\cap R|\) and suppose \(k\ge1\). Since no new active middle label is possible, the number of active labels is \(6-k\le5\). The five paid second-pool moments now force each \(\mu_t=\sum_{c_i=t} b_iF_i^2\) to vanish as well. In particular an active two-row group has equal responses: the two zero pooled equations imply \(b_i F_i(F_i-F_j)=0\).

There are \(6-2k\) unmatched fixed flank labels. Every one needs an **active middle** partner. Without a middle hit at an unmatched half it would be a singleton; at an unmatched repeated label it would be either a singleton (the optional response is dormant) or two unequal active responses. Each alternative contradicts the first or second pooled zero. Let \(m\le2\) be the number of active middle rows; thus \(6-2k\le m\).

The scalar ordinary support is contained in the fixed flank labels, the endpoints and at most \(2-m\) new sites of dormant mids. This counts each dormant physical row: the four optional flank copies \(5,7,13,11\) share existing labels regardless of response, both physical endpoints are included, and the three common-clock carrier weights cancel together. Every active middle lies at an existing flank clock. Aliases and zero pooled ordinary weights can only *shrink* the support.

An ordinary degree-ten quadrature whose potential support includes 0 and 1 needs **at least seven** distinct potential sites. Otherwise choose a nonzero degree-four polynomial \(T\) vanishing at every nonendpoint potential site, padding as needed. Each polynomial moment
\(\int X(1-X)T(X)U(X)=0\), \(\deg U\le4\),
is paid; the rational shifted Gram on the weight \(X(1-X)\) is nonsingular, contradiction. This proof works even if the actual endpoint mass were zero or an active label were at an endpoint. Thus the support bound and unmatched count require
\[
             7\le(6-k)+2+(2-m),\qquad 6-2k\le m\le2 .
\]
For \(k=1\) four active middle partners are impossible; for \(k=2\) both middles must be active and only six scalar sites remain. More concisely the two inequalities with \(1\le k\le3\) force **\(k=3,m=0\)**.

## 4. Perfect matching: reuse of the exact endpoint doubling certificate

If \(k=3\), the two fixed triples coincide as sets and form exactly three active labels, and both middles are dormant by §3. The support bound can reach seven only when the three fixed labels, the two literal dormant middle clocks, and the two endpoints are all distinct. Each interior mass is nonzero, because omitting an interior site would leave at most six potential sites including the two endpoints. Each endpoint mass is the weight of its live physical endpoint row, with at most the cancelling carrier contribution. In particular there is no scalar endpoint sharing among the seven sites, no hidden carrier site, and no missing calibrated label. The known individual physical 1 and 17 clocks are 0 and 1; the carrier sum cancels at \(\theta\) whether or not it equals some other clock.

For the monic hull \(H_5\) of the five **nonendpoint** scalar labels (they need not lie in the unit interval), ordinary degree ten gives
\[
             \int X(1-X)H_5(X)U(X)\,dX=0
                            \quad(\deg U\le3).
\]
Hence up to scale \(H_5=R_5+\lambda R_4\), with the explicitly verified Jacobi polynomials of [ERK11-TWO-CARRIER-JACOBI-POOL-EXIT, sections 2–3](../ERK11-TWO-CARRIER-JACOBI-POOL-EXIT.md). The left pair \(a,a/2\) consists of two distinct support nodes since \(a\ne0\), and the right pair \(d,e\) consists of two distinct support nodes since \(b\ne0\). The pairs may overlap each other; the doubling certificate only requires that **both** contain two support nodes. In the right variable \(Y=1-X\) the latter pair is \(b,b/2\), and (R_4(1-X)=R_4(X), R_5(1-X)=-R_5(X)), so their polynomial is \(R_5-\lambda R_4\) up to scale. This is a reflection of a scalar identity, not an assumption of reverse ordinary order eleven.

The existing doubling certificate eliminates a nonzero root and its half from \(R_5+\lambda R_4\) by a degree-eight resultant \(V(\lambda)\). Thus the two pairs require \(V(\lambda)=V(-\lambda)=0\). Their full degree-eight reductions modulo 13 have explicit Bézout coefficient vectors given in the cited certificate and independently replayed here. They are coprime over characteristic zero by degree preservation, contradicting any candidate. All overlap counts are exhausted.

## Dependency ledger for the three-carrier closure

| Seventh-front boundaries | Exclusion | Scope |
|---|---|---|
| Both genuinely new | [central mixed and Bernstein exclusion](../ERK11-SOLE-LATE-CARRIER-CENTER-EXCLUSION.md) | ordered fields |
| Exactly one repeated | [one-repeat actual selector exclusion](../erk11-repeated-boundary-carrier/README.md) | ordered fields |
| Both repeated, disjoint fixed triples | §2, forced half-cross + three exact width norms | characteristic zero under two-front hypotheses |
| Both repeated, one or two overlaps | §3, active-pool and scalar support counts | characteristic zero under two-front hypotheses |
| Both repeated, perfect overlap | §4, exact endpoint Jacobi doubling Bézout | characteristic zero under two-front hypotheses |

All use the actual [sole-late-carrier two-front flag](../ERK11-SOLE-LATE-CARRIER-TWO-FRONT.md), not generic tableaux or reverse order eleven. This makes the full three-carrier chart empty on the reals and ordered fields, leaving the two-carrier and nonhalf patterns as separate problems.

**Replay.** `python3 -B replay.py` with python-flint 0.9.0 rebuilds all three exact disjoint norms and independently regenerates the older degree-eight doubling norm and mod-13 Bézout. The local Lean core checks the causal shift gap, two-state zero law, signed quadratic Hankel kernel, and overlap support arithmetic. The generated native file independently checks the actual degree-preserving mod-17 width Bézout and mod-13 doubling Bézout in a carry-free coefficient encoding. The actual tableau-to-support arguments remain mathematical.
