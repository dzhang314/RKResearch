# The three-bad retained interior contact cannot reach order twelve

Consider the 11+8 dense-six attachment of
[the physical Gaussian inlet](../erk12-f11-three-bad-retained-gaussian-inlet).
There are five evaluated old sites (0, the truthful y, and three bad
sites a,b,z with pairwise independent two-component primitive
discrepancies), safe rank two in grade seven, and full old rank eleven
through grade six. The eight raw clocks are distinct, with individually
nonzero raw weights and exactly one retained old clock z. Assume the last
two physical raw stages are both off-site. **No real tableau in this
chart has order twelve.** The old inlet, raw clocks, correction columns,
earlier position of z, physical split of its scalar mass, and strict raw
matrix may all vary. In particular, this closes the resonant inlet even
though its actual cost-two equations have a regular physical solution.
No new minimum stage count follows.

## 1. What ordinary order would force

Use notation K, K2, S, N, N6, D, f, P0, and I from the preceding packet.
The five old sites have polynomial K; N is the polynomial of all seven
off-site raw nodes (including the terminal). For a rooted tree t, let
\(\mathbf Z_t=\boldsymbol\Phi_{t,\mathrm{raw}}-E D_{11}
\boldsymbol\Phi_{t,\mathrm{old}}\) be its raw vector minus the evaluation
of its old decoded polynomial on the eight actual raw clocks. Lower
order and the old rank and safe source assumptions give the full
twelve-node scalar cardinal rule and the two pure moment columns
through degree five, by the original argument of the
[five-evaluation attachment](../erk12-f11-five-eval-distinct-live-order12-veto).
For the three bad sites the right side of each pure moment sums their
actual two-component discrepancies; these are not three separate
independent modes.

Writing \(T=1-X\), let \(d_j=\lambda T^j B-\lambda T^{j+1}/(j+1)\).
Ordinary order implies \(d_j\mathbf Z_t=0\) for \(|t|\le11-j\).
Indeed the difference between the actual output rows
\(\mathbf b^\top T^j A\) and \(\mathbf b^\top T^{j+1}/(j+1)\)
on the input tree is zero by the tree orders and the elementary
integration identity. Expand \(T^j\) by adding root leaves.
The old evaluations and the pure moments cancel the primitive
discrepancies. The remaining decoded polynomial terms cancel by
scalar quadrature and integration in the opposite order. This requires
no initial canonical raw row.

More generally, if a covector v kills all \(\mathbf Z_t\) through size
\(12-k\) for \(1\le k\le4\), then
\[
 v E(K P_{6-k})=0,\qquad
 v\Big(C^m U_\alpha+
           \sum_s\mu_s^\alpha s^m E\ell_s\Big)=0
                       \quad(0\le m\le5-k,\ \alpha=1,2).       \tag{1}
\]
Here \(P_j\) denotes all polynomials of degree at most j, C is the raw
primal clock, and \(\ell_s=K/[(X-s)K'(s)]\). Safe seventh-size
discrepancies span \(K P_1\); higher genuine bushes supply each
successive monic degree. A size-six child with m root leaves supplies
the second test: after subtracting the bad-site cardinal lift its old
polynomial discrepancy is in \(K P_{6-k}\), and the two contrast
reads on genuine size-six inputs have rank two.

First take \(v=d_0,k=1\). Off-site, v has a constant numerator p
over \(K N'\). If \(p\ne0\), construct the marked polynomial Q in
each mode exactly as in the preceding packet. The tests with L and XL
give \(\deg Q\le4\); the top three coefficients of its integrated
Bezout identity give \(Q\perp K P_2\); and the two separate cardinals
at a,b give \(Q\perp K/(X-a), K/(X-b)\). Hence
\((X-y)(X-z)Q\) belongs to the span of the monic orthogonal
polynomials of degrees five and six for the **positive weight X**.
Two independent such Q are impossible: that span has dimension two
and the two consecutive orthogonal polynomials do not both vanish at
y. But the values \(Q(s)=-\mu_s p/K_2(s)\) at a,b require two
independent modes. Thus \(d_0\) is supported at z; in particular
the distinct off-site terminal has clock 1 by strictness and its live
weight.

Now \(d_1\) has off-site numerator \(\kappa(X-1)\), with
\(\kappa\ne0\) by the off-site penultimate column. The cost-two
derivation in the preceding packet uses neither the entry of \(d_0\)
at z nor a canonical first row; it uses only the terminal 1, the
original tests (1), the pure columns and the physical scalar rule.
It consequently forces distinct roots y,z of \(J_5\) for weight
\(X(1-X)\), the two affine modes f spanning \(P_1\), the common
quadratic \(P_0\), and \(\boldsymbol\mu_z=d\,\mathbf f(z)\).
All identities below use the normalization \(\kappa=1\) unless
displayed otherwise. The retained residue is
\[
 [z-1-\omega I]\,[P_0(z)+d I/K_2(z)]
  =N(z)S(z)\int_0^1X(1-X)J_5(X)/(X-z)\,dX\ne0 .             \tag{2}
\]
In particular the physical retained value of the actuator is a
multiple of \(\mathbf f(z)\), say \(u_z\mathbf f(z)\), with
\[
 d+u_z=[P_0(z)+d I/K_2(z)]/[S(z)N(z)\lambda_z]\ne0 .
\]
The k=1 zero-mark test now forces the remaining \(d_{0,z}=0\) as well.

## 2. The two modes become one nonterminal marked direction

This is the effect that disappears if the last raw donor or the
original z-split is discarded prematurely. Write
\(D=J_5/[(X-y)(X-z)]\) (degree three).
For every **nonterminal off-site** clock t, the interpolation
\(Q(t)=p(t)P(t)/G(t)\), together with the common factor
\(P=fP_0\) and \(Q=(X-1)Df\), gives \(P_0(t)=G(t)D(t)\).
Neither an entry of D nor an entry of \(P_0\) has been cancelled:
the affine modes have no common zero. Consequently the *physical*
actuator at t is exactly \(K_2(t)D(t)\mathbf f(t)\), even at an
off-site Gaussian node where D vanishes. Set
\(\eta=d+K_2(z)D(z)\); it may be zero.

Fix \(k=2,3,4\) and put \(q=6-k\). All the marked polynomial inputs
generated by (1) are scalar \(F(X)=X^m f_\alpha(X)\), spanning
\(P_q\). Their old cardinal lift has value \(-K_2D F\) at a,b, value
\(d F(z)\) at z, and vanishes at 0,y. Replace it by
\[
                         -K_2D F+\eta F(z)\ell_z .             \tag{3}
\]
The difference is in \(K P_q\) by its five zeros and its degree
at most \(5+q\), so (1) pays this replacement. The matching raw
actuator adds \(K_2D F\) at each nonterminal off-site donor, and
\(u_z F(z)\) at z. On **all seven nonterminal raw stages**, the
whole marked input is therefore \(F(z)\) times just one column
J: its off-site entries are \(\eta\ell_z(t)\) and its retained
entry is \(d+u_z\ne0\). At the terminal this reduction is not
claimed; the covectors to which it is applied have zero terminal
entry.

If \(\eta\ne0\), let \(h_i=(K/(X-z))(c_i)\) off-site and
\(h_z=K'(z)(d+u_z)/\eta\). Every \(h_i\ne0\). There
\(K(c_i)=(c_i-z)h_i\) even at z. Thus the safe and marked
tests reduce exactly to annihilating \(\operatorname{diag}(h)
E P_{q+1}\) on the seven nonterminal donors. Vandermonde gives all
these covectors as
\[
 v_i=\frac{g(c_i)}{h_i R'(c_i)},\qquad \deg g\le k-2,
 \qquad R=(X-z)N_6 .                                          \tag{4}
\]
If \(\eta=0\) there is no division by it. The marker instead forces
\(v_z=0\); on the six remaining nonterminal stages the safe tests
give \(v_i=g(c_i)/(K(c_i)N'_6(c_i))\), with the same bound
\(\deg g\le k-2\). In either case \(d_1\) spans the k=2 space,
and the k=3,4 spaces are \(d_1\) times polynomials of degrees one
and two, respectively.

## 3. Why this binds actual strict chronology

The third and fourth grade bounds apply directly to \(d_2,d_3\).
They also apply to \(d_1B,d_1TB\), respectively. To see the latter
claims on actual, not formal, columns, unarily extend an input t:
\[
 \mathbf Z_{[t]}=B\mathbf Z_t+E h+U m,\qquad
 h=J(D_{11}\boldsymbol\Phi_{t,\mathrm{old}})
                  -D_{11}\boldsymbol\Phi_{[t],\mathrm{old}} .
\]
The vector m contains the two actual old contrast reads; h has degree
at most six, matches \(\mu_s m\) at a,b,z and vanishes at 0,y. Hence
the k=2 tests pay \(E h+U m\); they also pay its product by T
since \((X-s)\ell_s\) is a multiple of K. Moreover \(d_1T\)
annihilates \(\mathbf Z_t\) through size nine: multiplication by X
adds an actual root leaf, and the difference between the two old
decodings is a polynomial of degree at most six, zero on all five
evaluated sites. These statements and \(d_1\mathbf Z_t=0\)
through size ten show that \(d_1B\) kills the profiles through nine
and \(d_1TB\) through eight. Each of these four rows vanishes in
the last physical column. This verifies all grade hypotheses for
(4) and its zero-eta alternative.

Drop the terminal, which contributes nothing to these rows. Write
\(t_i=(1-c_i)/(1-c_{\rm penult})\) and \(e_i=d_{1,i}/
[\lambda_i(1-c_{\rm penult})^2]\), and conjugate B by the true
diagonal raw weights, dividing it by \(1-c_{\rm penult}\).
The strict matrix M now satisfies precisely
\[
 tM=t^2/2+e,\quad t^2M=t^3/3+e A(t),\quad eM=e B_1(t),
 \quad t^3M=t^4/4+e C_2(t),\quad (et)M=e D_2(t),
\]
where A and \(B_1\) are affine, \(C_2,D_2\) at most quadratic, all
seven t's are distinct and nonzero, and the last is 1.
The [four-slot rigidity theorem](../erk12-f12-live-four-slot-reverse-rigidity)
applies even if the retained e is zero: the last e equals \(-1/2\);
if the second-last e were zero, its column in \(eM=0\) at that
site would force the sole downstream tap to vanish, contradicting
\(tM=t^2/2\) there. If the third-last e were zero, the two vanishing
entries of \(eM,(et)M\) force both downstream taps to vanish by the
distinct last two t's and their already nonzero e's, with the same
contradiction. The cited four-point proof requires division by e
only at those last three sites, never at the fourth or earlier ones.
Its final triangular cancellation uses only \(t_i\ne0\). This proves
either \(e=-t/2\) at all seven or \(e=-t^2/2\) at all seven.

On the six nonterminal off-site clocks, the actual first correction is
proportional to \((X-1)/G(X)\). In the first case G is a nonzero
constant there and hence \(P_0=\mathrm{const}\cdot D\) at six
distinct sites, impossible for the quadratic and monic cubic.
In the second case \((1-X)G\) is a nonzero constant there:
\((1-X)P_0=\mathrm{const}\cdot D\) at the same six sites. Both sides
have degree at most three, so evaluation of this identity at 1
contradicts \(D(1)\ne0\). Thus the regular resonant and the possible
zero-\(\eta\) cases are both excluded.

The proof does not cover a retained terminal or penultimate where
the initial off-site numerator is not forced nonzero, a dead physical
raw weight, repeated raw clocks, multiple simultaneous old contacts,
a different dense inlet or a different attachment. It does not say
that nineteen-stage ERK order twelve is impossible in general.

## Exact replay

Use Python 3, SymPy and python-flint. The prerequisite explicit inlet
and four-site identity are pinned. The replay checks the orthogonal
polynomials, zero-stage regularization, annihilator dimensions in both
cases, the two off-site contradictions, and on the actual real inlet
exhibits a failing higher chronological band. This is an algebraic
proof and replay, not a Lean theorem.

    sha256sum -c MANIFEST.sha256
    RK_RESEARCH_DIR=/path/to/ai-generated/research python3 -B verify.py | cmp - verify.log
