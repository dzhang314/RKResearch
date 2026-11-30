# Real DIRK14 disjoint local short fourth: an exclusion by the fourth reverse clean row

**Scope.** Work in the precise real width-19, order-14, \(C(2)\),
literal-terminal-one full-\(E_{11}\) \(M_5\) chart with
\((k,z_{\rm core})=(2,1)\), nonzero numerical \(q\)-pools, actual local
cubic \(h=\mu H\), physical disjointness \(Hw=0\), and \(f_5=3\).
The [forward refund](../dirk14-m5-disjoint-local-short-fourth/README.md)
and its [literal escape addendum](../dirk14-m5-disjoint-quartic-escape-budget/README.md)
supply the input geometry. Here we **finish the unmatched constant
quartic** \(L=1,\ \deg P=4,\ M_4\ne U_r\); together with the earlier
matched and degree-at-most-three exits, this excludes the entire
constant fourth factor with \(\deg P\le4\) in this chart. We also give
separate affine divisibility corollaries in §5. No quintic constant
factor, simple active affine pole, or general width 19 claim is made.

## 1. A causal signed quotient, not a projected tableau theorem

For the constant quartic, the preceding packets give eight actual clean
classes with strictly positive ordinary **class sums** \(\beta_r\), eight
head classes and one mask class with zero ordinary class sums, and
\(B_\infty=\operatorname{Ann}U_r\) exactly their class space. There are two
excess physical copies. The clean class at 1 is the literal terminal.
The head value is \(w=P(c)\ne0\) on every head class and
\(\Theta=P(c)-w-P(\tau)H\) is a true grade-four clean contrast.
The remainder \(G+SP=T K\), \(G=xD,\ D=L_7'/56\), has \(T\ne0\) constant
and \(K\) the monic eight-head hull. In particular \(P,G\) are coprime.
The exact residues are
\[
  W_{\rm clean}(r)=-\eta T/[P(r)G'(r)]\ne0\quad(G(r)=0),
  \qquad W_{\rm head}(\xi)=\eta/[P(\xi)K'(\xi)]\ne0,\quad \eta\ne0 .
\]
The terminal and mask are \(W\)-silent. These are **actual individual
class sums** of \(q\), not sums across a clean and a head at the same
numerical clock.

Use literal reversed physical order, \(y=1-c,\ Y=\operatorname{diag}y\),
\(N\) the actual reversed transpose and \(b\) in that order. Let \(\pi\)
take class sums and \(E\) insert at the **last** physical reverse
representative, which is the earliest actual forward representative
of the class. Write \(N'=\pi N E,\ \beta=\pi b,\ W=\pi q\).
The last-representative selection makes \(N'\) lower triangular:
if the chosen source is after the last member of a receiver's class,
its transfer to each member is zero. Let \(Q_0=I-E\pi\); it has image
\(U_r\) and commutes with \(Y\), as do the corresponding projections
and insertions. No invariance of \(U_r\) under \(N\), or order
claim for a folded tableau, is used.

Let \(y_1,\ldots,y_6\) be the six proper clean clocks in this retained
reverse order. They are the fixed six \(D\)-roots in some order.
The original literal origin class is retained at the very last
reverse row, so its reflected clock 1 does not enter any of these
six proper prefixes; the literal terminal at \(y=0\) is the first
reverse row. The ordinary classes are exactly the \(\beta\)-live
classes. The actual second invariant axis \(e\) has the escape clock
\(\sigma\in\{0,\text{first three forward proper cleans}\}\). Put
\(u=1-\sigma\), so
\[
                         u\in\{1,y_4,y_5,y_6\}.
\]
The escape addendum gives \(b-E\beta=\nu d+e\), with both signed
axes clock-local (in particular \(e\) may be chosen as the literal
clean-copy remainder). We only use that it has this two-clock
decomposition; any normalizing scalar on \(e\) can be absorbed.
The actual \(d\) is supported at one reflected clock \(s\), and
\(N d\in M_4\subset U_r+\mathbb Rq\). Consequently for any scalar \(p\)
with \(p(u)=0\), the actual insertion correction
\[
                        \pi N Q_0(b p(Y))
\]
is in \(\mathbb R W\): before advance it is just \(\nu p(s)d\).
If the two invariant axes share a numerical clock, both corrections
are killed at once. This computation has no requirement that their
physical copies belong to different classes.

## 2. Two true nodal advances exclude every early head

Let \(J\) integrate from zero in the reflected clock. For \(j=3,4\)
use the actual scalar input polynomial
\[
                p_j(y)=y(y-u)\prod_{i=1}^j (y-y_i).
\]
Its degrees are five and six respectively; \(p_j(u)=0\) even if the
factor there repeats. The true reflected primitive discrepancies
\(N(b p_j)-b Jp_j\) are in \(M_6\) and \(M_7^0\), respectively.
The superscript zero in the second statement is paid at the literal
first reverse row \(y=0\), whose diagonal is zero. The actual
projection bands are \(\pi M_6=W\mathcal P_2\) and
\(\pi M_7^0=W\mathcal P_3\). The insertion correction of §1 is only
constant in this same \(W\) basis. Thus for each \(j\) there is one
polynomial \(T_j\) of degree at most \(j-1\) with the **actual**
projected equation
\[
                     N'(\beta p_j)-\beta Jp_j=-W T_j(y).             \tag{1}
\]
Here \(W\) multiplies coordinatewise in the list of physical classes.

For \(1\le i\le j\), the scalar input \(\beta p_j\) is zero
through the actual projected clean row \(y_i\): earlier nonzero
ordinary entries can only be the terminal or the clean nodes
already included in the hull. Hence (1) uniquely fixes \(T_j\)
by interpolation at the first \(j\) proper clean nodes:
\[
             T_j(y_i)=V_i Jp_j(y_i),\qquad V_i=\beta_i/W_i .
                                                                    \tag{2}
\]
If a head is retained **strictly before the fourth proper clean
row**, then both scalar inputs \(\beta p_3,\beta p_4\) are zero
through that head, its \(\beta\) is zero and its \(W\) is nonzero.
Its numerical \(y\) is therefore a simultaneous root of \(T_3,T_4\).
This remains true if its numerical clock is one of the clean clocks.
It is the ordering of the separate retained *classes* that is used.

At every fixed order and \(u\) allowed in §1, the exact certificate
in §6 shows the following \(5\times5\) polynomial coefficient map is
invertible:
\[
       \mathcal P_2\oplus\mathcal P_1\longrightarrow\mathcal P_4,
                         \qquad (a,b)\longmapsto aT_3+bT_4 .
\]
If the two polynomials had a common root, evaluation there would
kill the image but not the constant 1, which is impossible.
Thus no head precedes the fourth clean row in reverse-last order.

## 3. A different mixed read excludes that head-free prefix

Interpolate the anchored polynomial \(p\) of degree at most four
with \(p(0)=0\) and \(p(y_i)=1/V_i\) for \(i=1,2,3,4\).
These four values are guarded by the seven clean residues above.
Then \(\beta p=W\) on the entire physical quotient prefix through
the fourth proper clean: these are the only proper weighted
clean rows there, no head precedes it, and the terminal and mask
are \(W\)-silent and see zero \(\beta p\). By causality,
\(N'(\beta p)=N'(W)\) at those four clean rows.

The two actual caps are
\[
     N'(W)\in W\mathcal P_2,\qquad
                  N'(\beta p)-\beta Jp\in W\mathcal P_2 .
\]
For the first, \(q\in M_5\) and the discarded insertion \(Q_0 q\in U_r
\subset M_5\), so both advance to \(M_6\). For the second, the true
scalar degree-four primitive error is in \(M_5\) and \(Q_0(bp)\) is
in \(U_r\subset M_5\), so its correction again advances to \(M_6\).
No degree-eight reflected refund, and no quadratic approximation
of an unpaid higher row, occurs here. Subtraction shows the four
values \(V_i Jp(y_i)\) fit a **single quadratic**.
Writing \(F_4(y)=\prod_{i=1}^4(y-y_i)\), their third divided
difference must be zero:
\[
                         \sum_{i=1}^4\frac{V_i Jp(y_i)}{F_4'(y_i)}=0.
                                                                    \tag{3}
\]
All 720 fixed orders instead give a nonzero exact result (see §6).
This completes the constant quartic exclusion. The argument has
covered both a physical triple and two physical pairs, with or
without a shared numerical clock between literal classes.

## 4. A separate short tail restriction

This step is not needed by the two advances above. The earlier
literal escape addendum gives \(j_d=17\) or 18 in one-based
forward physical indexing. If \(j_d=17\), all sixteen
nonterminal classes have first appeared by row 16: the fifteen
\(q\)-live classes and the early mask. Rows 17 and 18 are then
the two excess physical copies. Since \(j_d\) is the first raw
reverse weighted nonzero-clock pivot, row 18 has
\(b_{18}(1-c_{18})=0\). The actual clean-copy remainder \(e\)
is supported at \(\sigma\ne1\), so its row 18 coordinate is
zero (if row 18 belongs to its class, it is a copy and the
coordinate equals \(b_{18}\)). Both \(d,e\) would therefore
vanish on the second excess copy. Their common class-sum-zero
space on rows through 17 has dimension one, contradicting
independence. Thus the only possible \(j_d\) prior to the final
contradiction is row 18. This reasoning does not merge two
different physical classes at the same clock.

## 5. Separate affine divisibility corollaries

Let \(L=x-\theta,\ P=L\,Q\) with an actual polynomial \(Q\).
Apply the preceding argument if the pole \(\theta\) is inactive,
or if it is active and \(Q(\theta)=0\). Under either hypothesis
\(\Theta_Q=Q(c)-v-Q(\tau)H\) is a true grade-four clean-only
contrast. In the terminal identity case \(\Delta\equiv0\),
these specific multiplicities are already excluded by the
[identity packet](../dirk14-m5-disjoint-identity-quintic/README.md):
an inactive pole with \(\operatorname{ord}_\theta P\ge1\), or any
pole with \(\operatorname{ord}_\theta P\ge2\), gives its cheap
grade-four divisor exit.

For a nonzero \(\Delta=T K\) of the true eight-head chart,
\(L\mid\Delta\) is already paid by divisibility of \(P\).
If \(\theta\) is inactive, \(K(\theta)\ne0\) forces
\(T=tL\), \(t\ne0\). At an active pole with \(Q(\theta)=0\),
\(L^2\mid\Delta\) and \(K\) is simple there, again giving
\(T=tL\). If additionally \(G(\theta)=0\), the true terminal
on that active head forces \(S(\theta)=0\), so \(\Delta\)
has at least a third zero there, impossible from \(tLK\).
Thus \(G(\theta)\ne0\) and \(S(\theta)\ne0\), and the literal
terminal fixes **one nonzero head amplitude** \(-G(\theta)/S(\theta)\)
on that pole. All nonpole heads also have one nonzero amplitude.
The scalar identity is now
\[
                      L G+S Q=tK .
\]
It shows \(Q,G\) are coprime: a common root must be a head root,
cannot be the active pole (where \(G\ne0\)), and at any other
active head \(v=Q\ne0\). The exact transformation becomes
\[
 {\cal C}_q=\eta L/(QK)-\eta t/(QG).
\]
At each clean \(G\)-root the residue of the first term is precisely
the actual head class residue if such a head shares its clock; it
is zero otherwise. In particular
\(W_{\rm clean}(r)=-\eta t/[Q(r)G'(r)]\) at all seven fixed
\(G\)-roots. Every actual head class is \(W\)-live, by the \(qw\)
barycentric pools, even at an active pole where the individual
head residue need not be given by the first partial fraction
alone. As each head has a single nonzero amplitude, all eight fixed
clocks have a literal clean class with positive ordinary pooled
mass, and the same signed class quotient is valid.

The [forward refund](../dirk14-m5-disjoint-local-short-fourth/README.md),
§5, excludes the matched flag and supplies the only unmatched
escape clocks: \(\sigma\) is one of the first three forward proper
cleans or the origin, or the active **off-grid** pole. The first
two forward contacts are genuine for the globally clean
\(\Theta_Q\); the exact rank check fixes \(Q\) to the same quartic
cofactor as before (degree-at-most-three is impossible).
Since the escape axis is local and \(b-E\beta\in U_r\), the same
two-clock decomposition in §1 holds. With a fixed \(\sigma\),
§§2–3 apply unchanged. If \(\sigma=\theta\) off grid, then
\(u=1-\theta\) satisfies the exact equation \(Q(1-u)=0\).
This time the coefficient-map determinant in §2 is a polynomial
in \(u\) of degree at most five: each column is affine in \(u\).
The extra certificate (§6) proves that this polynomial has
no common root with the fixed quartic \(Q(1-u)\) for every
proper clean order, hence still excludes every head before
the fourth. The mixed contact (3) is independent of \(u\).
This excludes these affine subcharts, without assuming that
the moving real clock reduces modulo any prime. A simple
active pole, or an inactive pole with \(P(\theta)\ne0\),
is outside the assertion.

## 6. Exact fixed replay and arithmetic scope

~~~sh
python3 -B replay.py
lean -j1 ReverseFourth.lean
sha256sum -c SHA256SUMS
~~~

From the previous true five forward contacts, at each of the
30 ordered first forward proper pairs the model \(P\) (or \(Q\))
is proportional to the polynomial from the five-row cofactor.
The replay checks the degree-three minor nonzero and uses the
first five coordinates of the signed maximal-minor vector.
There are exactly \(6!=720\) proper orders, hence 2880 fixed
choices of \(u\); none depends on an unverified time ordering of
the algebraic numbers. Normalize the six signed ratios by
\[
         V_i=\widehat P(1-y_i)G'(1-y_i)\beta_{1-y_i}
\]
(or \(\widehat Q\)). This only changes a common nonzero scale in
(2); the mixed test (3) is unchanged. The replay guards all distinct
knot differences, integration denominators, all six \(V_i\),
and the quartic leading coefficient. Every \(5\times5\) evaluation
uses field elimination and independent denominator-free integer
Bareiss, also checked by FLINT when installed. For the affine
exception, the degree-at-most-five determinant polynomial is
interpolated from six distinct integer values of \(u\); the
determinant of multiplication by it in the degree-four quotient
by \(\widehat Q(1-u)\) is nonzero by the same exact tests and a
separate Euclidean check. A common root would annihilate the image
of that multiplication map by evaluation. There is no division
by any moving stage coefficient.

For split primes 1361, 202751 and 202987 the products (fixed nodal,
mixed, moving-pole norm) are respectively \( (759,85,937) \),
\( (111016,54511,159009) \), \( (63915,154115,198221) \).
For each split prime, all products range over all the labelled
fixed assignments; they are symmetric in the fixed six real
knot roots. The leading coefficient 429 and every denominator
used for algebraic specialization are units at the tested place.
A real zero in any assignment would force its exact whole product
to vanish, contrary to its nonzero specialization.
The module-style Lean file checks the scalar cleared third
divided difference for a quadratic and the elementary
common-root obstruction; the class chronology and true grade
arguments above are mathematical, not a whole-tableau native theorem.
