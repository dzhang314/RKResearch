# No literal protected neutral complementary four/four tableau at width nineteen

**Theorem.** A real strictly explicit nineteen-stage order-twelve tableau in the [protected neutral complementary four/four chart](../erk12-nineteen-protected-four-four-neutral-complementary-invariant-fork/README.md) cannot have a literal invariant contrast. This is a result about the original tableau. It does not exclude a genuinely nonliteral tableau in this chart or width nineteen in general.

The [origin primitive](../erk12-nineteen-protected-four-four-neutral-complementary-origin-primitive/README.md) gives exactly two positive roots of the complementary cubic \(Q\); the later positive \(Q\)-failure requires an accessory. The [literal case with exactly one such accessory](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-literal-complete/README.md) has already been excluded. In the two-accessory alternative denote the physical 4/5 clock by \(p\), the other positive \(Q\)-root by \(q\). The [secondary-raw reduction](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-literal-fresh-secondary-raw/README.md), including the previously excluded paired and silent cases, leaves eight retained physical sites 10–17: five positive honest scores, the second raw at \(q\), and two raws at distinct exterior reflections \(z,v\). Neither exterior reflection equals any of the five positive reflected clocks. Every one of these eight sites has nonzero signed weight. The first positive score can be only 11, 12 or 13. Our aim is to exclude these three positions; we do not assume either exterior is different from the origin or terminal clock.

Write \(x_i\) for the five positive honest clocks in physical order and \(s_i=1-x_i\). Below \(s_q=1-q\), and a subscript \(q\) on a vector or cardinal means the unique honest index at clock \(q\). Write \(S\) for the folded signed row, with \(S_i\) its honest entries, and \(\beta_i\) for the fixed positive ordinary weights. We use the strict feature comparison omitting physical 18 only on the original grades it preserves. Its signed annihilators at grades six and seven are \(S\mathcal P_3(s)\) and \(S\mathcal P_2(s)\), respectively; \(S\mathcal P_4(s)\) kills grade five since multiplication by \(s\) raises grade by at most one. The terminal has zero signed weight. The [original ranks and graded product](../erk12-nineteen-protected-four-four-neutral-complementary-literal/README.md) give the grade-eight relay \(\Omega=SL(s)\), with \(L\) affine. The [honest interpolation argument](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-literal-five-score-pencils/README.md#the-selectors-and-their-honest-advances) applies: the grade-seven and grade-eight pure honest corrections are \(G\mathcal P_0,G\mathcal P_1\). For the latter, the local product at the later positive \(Q\)-failure has nonzero signed pool. The two possible pools do not simultaneously vanish in their zeroth and first moments, which already annihilate \(U+w\mathcal P_5\); the literal rank count gives the assertion. No paired early chronology or special value of either pool is used here.

## Eliminate both exterior clocks using one actual vector

Let \(J\) be integration from zero, \(F\) the monic polynomial vanishing at zero and the five positive nodes, and \(G=JF\). For this proof put
\[
 D(X)\coloneqq X^2(X-p)^2,\qquad \psi_k\coloneqq J^kD \quad(1\le k\le3).
 \tag{1}
\]
The [fresh harmonic input](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-first-six/README.md#1-a-fresh-seventh-row-is-the-same-original-harmonic-commutator) has scalar model \(D\) after restoring the original clock scale. Let \(W\) be its actual first advance in that scale. This is a grade-five vector, zero through original 9, with honest values \(\psi_1(x_i)\). Its advance is grade six, zero through 10, with honest values \(\psi_2(x_i)\). These specific early zeros limit the number of unknown raw values that enter the moment equations.

Multiply the signed moments of \(W\) by \((s-s_q)(s-z)(s-v)\) and by \(s(s-s_q)(s-z)(s-v)\); for \(AW\) use just the former polynomial. In every equation the secondary raw, both exteriors and the honest score at \(q\) disappear. For the four remaining positive indices define
\[
 H_i\coloneqq S_i(s_i-s_q),\qquad
 M\coloneqq
 \left(\sum_{i:\,x_i\ne q} H_i f(x_i)s_i^k\right)_{
 f=\psi_1,\ (1-X)\psi_1,\ \psi_2;\ k=0,1,2}.
 \tag{2}
\]
The three equations say \(M(zv,-z-v,1)^\top=0\), so \(\det M=0\). This test eliminates both unknown exterior clocks without solving for them.

For computations with known projective weights \(g_i=\beta_i/S_i\), (2) is simply one homogeneous **linear** equation on those weights. Indeed \(M\) factors through the four honest coordinates as the three function values, the diagonal matrix of the \(H_i\), and the three monomial values. The Cauchy–Binet expansion of \(\det M\) has four terms, each a product of three of the \(H_i\). Multiplying by \(\prod_{i:\,x_i\ne q} g_i\) leaves in each term the single omitted \(g_i\). All coefficients are in the fixed Lobatto splitting field.

## First honest 13, or first honest 12 with a later exterior

If the first honest site is 13, all raws come before the five consecutive honest sites. The [five-score pencil, equation (4)](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-literal-five-score-pencils/README.md#all-scores-at-13–17-are-impossible) gives \(g_i=\beta_i/S_i\) projectively as five signed cofactors in a single scalar. At every scalar the maximal minors have unit gcd, and physical weights require all five cofactors nonzero. Pairing the grade-seven selector supported on the last four scores with the grade-eight relay imposes the fixed sextic in the same scalar. These consequences precede the old paired accessory identity and use no such identity. Substitution of the cofactors in (2) gives a polynomial coprime to the sextic for every permutation of the five clocks and **every** ordered choice of \(p,q\), including when these are the last two scores. This rules out first honest 13.

If the first honest site is 12 and the one remaining raw among 13–17 is exterior, [the after-third exclusion](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-literal-raw-after-third/README.md) and [the physical-14 exclusion](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-literal-raw-fourteen/README.md) force that exterior to be 13. Both arguments require only the honest interpolation corrections, signed moments, fixed last two relays, and that the single later raw is at a distinct clock. All hold here independently of the accessory locations. The [placement-independent part of the physical-13 pencil, equations (2)–(6)](../erk12-nineteen-protected-four-four-neutral-complementary-paired-complete/README.md#two-conditions-independent-of-the-accessory-assignment) gives raw reflection zero and slope \(1/5\) or \(1/2\). At each slope, solve the four-site pencil in that reference for \(\beta_i/(S_i s_i)\) on the last four sites using its cofactors; they are all nonzero. Its first equation (3), the zeroth moment of the second selector, recovers the first component with nonzero coefficient. Thus multiplying each of these five values by \(s_i\) recovers \(\beta_i/S_i\) up to one common scale. The linear form (2) on this vector is nonzero for both slopes and every ordered \(p,q\). This excludes the later-exterior placement without the paired accessory identity.

## First honest 12 with both exteriors earlier

The exteriors are now 10 and 11, the second \(q\)-raw is later than 12, and the value of \(AW\) at the first exterior is zero. Denote the reflection of the other exterior by \(v\). The two signed moments of \(AW\) using \((s-s_q)(s-v)\) and \(s(s-s_q)(s-v)\) give
\[
 m_0m_2-m_1^2=0,\qquad
 m_k\coloneqq\sum_{i:\,x_i\ne q}H_i\psi_2(x_i)s_i^k .
 \tag{3}
\]
This follows by \(m_1=v m_0,\ m_2=v m_1\) and does not divide by a moment.

We need one selector to determine the possible \(H_i\). At the honest \(q\)-site take value one, at the second \(q\)-raw take minus the ratio of their signed weights, and take zero everywhere else. All signed cubic moments vanish at this common clock, so this is an actual grade-six selector. Its advance vanishes at the first honest \(a=x_1\) since its earlier inputs are zero, including when \(a=q\). For the full seven-node cardinals \(l_i\), set
\[
 N_{ji}\coloneqq Jl_i(x_j)-G(x_j)Jl_i(a)/G(a).
 \tag{4}
\]
Calibrating the true primitive at \(a\) gives honest advances \(K_i=N_{iq}\). The advance is zero at both early exteriors. The two signed grade-seven moments using \(s-s_q\) and \(s(s-s_q)\) therefore imply
\[
       \sum_{i:\,x_i\ne q} H_i K_i
       =\sum_{i:\,x_i\ne q} s_i H_iK_i=0.
 \tag{5}
\]
For a set \(E\) of sites, write \(d_i(E)=1/\prod_{j\in E\setminus\{i\}}(s_i-s_j)\). Each \(K_i\) used as a denominator below is nonzero in the fixed field, as checked in the replay.

* If \(a\ne q\), \(K_1=0\). On the three sites other than \(a,q\), (5) fixes \(H_i=d_i(E)/K_i\) up to common scale. This follows since the nullspace of the first two moments at three distinct points is the barycentric line. Only the nonzero \(H_1\) is unknown.
* If \(a=q\), on the four other sites the same nullspace consists of \(d_i(E)\) times an affine function of \(s_i\). Thus \(H_i=d_i(E)(\alpha+\beta s_i)/K_i\), projectively. The affine numerator is nowhere zero on these four sites.

Substitution into (2) and (3) gives two polynomials in one parameter. In the second case the constant affine function is checked separately; otherwise normalize its slope to one. Their gcd is a unit after removing only factors at which a required \(H_i\) is zero. This holds for every ordered \(p,q\) and every orientation. We have now ruled out all positions with first honest 12.

## First honest 11

The [stage-eleven theorem](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-seven-eleven/README.md) (and the cited first-six transfer) puts the secondary \(q\)-raw at 10 and the honest \(q\)-site at 11. The first exterior, say \(z\), is at 12, and the other, \(v\), is later. Let \(E\) be the four honest sites after 11. The actual grade-six input \((C-qI)W\) is zero through 11; by the exact commutator in that theorem its advance on \(i\in E\), in the original scale, is
\[
 \phi_i\coloneqq (x_i-q)\psi_2(x_i)-\psi_3(x_i)
                + G(x_i)\psi_3(q)/G(q)\ne0 .
 \tag{6}
\]
Its advance is zero through 12. Put \(\xi_i=S_i(s_i-v)\ne0\) on \(E\), and abbreviate \(d_i=d_i(E)\). The two grade-seven moments using \(s-v\) and \(s(s-v)\) kill the later raw; the earlier raw advance was already zero. Hence \((\xi_i\phi_i)_{i\in E}\) has its first two moments zero, and so
\[
             \xi_i\phi_i=d_i(\alpha+\beta s_i)\quad (i\in E)
 \tag{7}
\]
for an affine function nonzero at all four points.

A second physical selector constrains *the same* \(\xi_i\). Prescribe the four honest values \(u_i=d_i/\xi_i\) on \(E\), use the later raw \(v\) to cancel the zeroth signed moment, and leave all other inputs zero (including \(z\)). This is genuinely grade six: divide a cubic minus its value at \(v\) by \(s-v\) and use that \(d_i\) annihilate quadratics. Its advance vanishes through 12 and on \(E\) it equals \(Nu\), restricting (4) to the four rows and columns in \(E\), with \(a=q\). As above, the two grade-seven moments give \(\xi_i(Nu)_i=d_i(\lambda+\eta s_i)\). Combining this with (7) requires
\[
     u_i=\frac{\phi_i}{\alpha+\beta s_i},\qquad
     (Nu)_i=(\lambda+\eta s_i)u_i \qquad(i\in E).
 \tag{8}
\]
Thus the four values \((Nu)_i/u_i\) must be affine at their four distinct \(s_i\). After scaling, test the constant denominator separately, and otherwise put \(\alpha+\beta s=s-r\). The two affine collinearity equations have unit gcd after dropping only \(r=s_i\), which (7) forbids. This holds for every \(p\) among the other four positive sites, at every orientation. No choice of the second exterior's time or its relay is required.

The exact checks cover fifteen representatives of the fixed-node Galois action (all \(5!\) physical orders), respectively \(300,600,300,60\) directed role/slope tests in the four cases. All gcds and substitutions are carried out over the characteristic-zero degree-eight Lobatto field, not by finite-field samples of free clocks. The nonliteral alternatives which may be changed into literal ones also exit by this result if the previously specified re-anchor preserves the chart; the genuinely nonliteral alternatives are not addressed. This is a written proof and an exact arithmetic replay, not a new Lean theorem.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
