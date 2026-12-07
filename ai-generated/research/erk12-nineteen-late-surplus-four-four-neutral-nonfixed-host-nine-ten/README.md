# Two consecutive early positive Q-scores are impossible at a neutral nonfixed four/four host

**Theorem.** Retain the strict real nineteen-stage ordinary ERK12 aligned full-spread late-surplus \((r,q)=(4,4)\) chart with ordinary neutrality and a nonfixed reverse host \(\kappa\), under the [distinct-repeat](../erk12-nineteen-late-surplus-four-four-neutral-nonfixed-host-distinct-repeat/README.md) and [literal suffix](../erk12-nineteen-late-surplus-four-four-neutral-nonfixed-host-suffix/README.md) theorems. The first two positive fixed honest scores \(a,b_*\) cannot occupy original physical indices 9,10. Consequently their remaining possible pairs are
\[
                         (9,11),\qquad (10,11).
\]
This is an exclusion of a whole original physical chronology within the named neutral nonfixed-host chart, independent of arbitrary real tableau entries. It does not change the unrestricted ERK12 interval 19–20.

## 1. Original numerical profiles fix the tap between the two scores

Use grades equal to tree size minus one and abbreviate \(b_*\) by \(b\) in this proof (the ordinary output row is not used as a scalar variable). Normalize \(P\) to monic and rescale the grade-three pure \(w\) by the same scalar, so that \(z=P(c)-w\) is a genuine grade-three column with scalar model \(P(X)\). All support assertions from the preceding packets are invariant under this common nonzero scaling. The complementary cubic and its roots are otherwise unchanged. Denote primitive from zero by \(J\), and put
\[
                            I_j(v)=J[X^jP(X)](v),\qquad j=0,1,2.
\]
The fixed labels \(a,b\) are two distinct positive interior roots of \(D_5\) not in \(P\), and \(Q\) has its third root at zero. The scalar \(s=c_3\ne0\) determines the mandatory forward repeat \(\tau=2s\ne\kappa\). Also the true stage-3 model has \(w_3=P(s)\ne0\).

The assumed physical pair (9,10), together with the literal suffix count, determines the entire donor status before the first score. There are four distinct model-raw labels
\[
                         s,\quad\tau=2s,\quad x=c_6,\quad y
\]
where the last is the one model raw in physical 7,8; the other of 7,8 is the earlier host score \(i\). The remaining predecessors are origin 1, dirty axis 2, and the raw accessory peer at the repeat. There is no new model between \(a\) and \(b\). At each model raw, \(z=0\). At the earlier host score \(z=P(\kappa)\); at the repeat accessory raw \(z=z_\tau\ne0\). Both actual grade-five accessory components \(u^\kappa,u^\tau\) are nonzero, and their sum \(u=u^\kappa+u^\tau\), with no physical-2 read, is genuinely grade five. The separate localized components need not themselves have grade five. On raw and nonfixed scored rows, after correcting the physical-2 contribution by a multiple of the genuine quadratic pure \(d\), the preceding support theorem gives
\[
                              z=\lambda_\kappa u^\kappa+\lambda_\tau u^\tau
\]
for two nonzero scalars \(\lambda_\kappa,\lambda_\tau\). At every honest score the \(u\)-read is zero. The nonzero \(\lambda_\tau\) follows also from the unequal \(w\)-reads at 4,5. The only other support of \(z\) is at the fixed honest scores where it equals \(P(c)\); in particular it vanishes at P-scores.

Among polynomials \(\ell\) of degree at most two with zero constant term, choose a nonzero one satisfying
\[
                    \lambda_\kappa\ell(\kappa)=\lambda_\tau\ell(\tau).
\]
Such a polynomial exists by one homogeneous equation in two coefficients. The actual input
\[
           \ell(C)z-\lambda_\tau\ell(\tau)u-\mu d
\]
can be made zero on all raw and nonfixed scored peers by choosing \(\mu\) (the dirty axis is exactly physical 2). Its scalar model is \(\ell(X)P(X)\), and its actual grade is at most five. On the honest origin it is zero because \(\ell(0)=0\), and its honest P-score reads are zero. All previous raw/host peers have been annihilated by the equal-accessory equation. Strictness at \(a\) gives an actual zero advance, and honesty through grade six therefore gives \(J[\ell P](a)=0\).

The exact fixed guards proved in §4 are
\[
                        I_1(a)\ne0,\qquad D_a=I_2(a)-aI_1(a)\ne0 .
\]
Writing \(\ell=X(A_0+A_1X)\), the equation just derived is \(I_1(a)A_0+I_2(a)A_1=0\); hence after a nonzero scale
\[
                         \ell(X)=X\{I_2(a)-I_1(a)X\}.
\]
At \(b\) only the preceding honest \(a\)-score contributes to this input. The actual coefficient \(k\) from the original a-row to b-row is forced:
\[
 k=\frac{I_2(a)I_1(b)-I_1(a)I_2(b)}
             {P(a)a[I_2(a)-aI_1(a)]}.                         \tag{1}
\]
Here \(aP(a)\ne0\). No polynomial approximation of an arbitrary tableau entry is made.

## 2. Four exact scalar moment constraints on the original donor hull

The true numerical inputs \(C^jz\), \(0\le j\le2\), have grade at most five and scalar models \(X^jP(X)\). Their advances at a and b equal the respective \(I_j\) by honesty through grade six. Use the actual original coefficients \(B_0(v),B_\kappa(v)\) from origin and earlier host score to receiver \(v=a,b\). At the silent repeat accessory raw, denote the actual coefficient multiplied by \(z_\tau\) by \(Z_\tau(v)\). The dirty axis contributes zero in either receiver, since \(Ad=w_{\rm original}\) and \(d\) has precisely its nonzero second coordinate while both receiver w-reads vanish. All other prefix raws have \(z=0\). Consequently
\[
 I_j(a)=P(0)B_0(a)0^j+P(\kappa)B_\kappa(a)\kappa^j
                                   +Z_\tau(a)\tau^j,
\]
where \(0^0=1\). At b the identical formula holds with
\[
                 g_j(b)=I_j(b)-kP(a)a^j
\]
in place of \(I_j(a)\), accounting for the earlier a-score. This remains a literal physical statement if the repeat clock equals a fixed positive Q-root: its raw peers and its later honest score are distinct original indices. Since \(0,\kappa,\tau\) are distinct and \(P(0)P(\kappa)\ne0\), two of the actual tap equations give
\[
 \begin{aligned}
 B_\kappa(a)&=\frac{I_2(a)-\tau I_1(a)}
                         {P(\kappa)\kappa(\kappa-\tau)},\\
 B_0(a)&=\frac{I_0(a)-[(\kappa+\tau)I_1(a)-I_2(a)]/(\kappa\tau)}
                         {P(0)}.
 \end{aligned}
\]
Define the constants
\[
       r=g_1(b)/I_1(a),\qquad C_0=[g_0(b)-rI_0(a)]/P(0).
\]
Formula (1) implies \(g_2(b)=r I_2(a)\). Uniqueness of the three pooled donor equations therefore gives
\[
          B_\kappa(b)=rB_\kappa(a),\quad
          Z_\tau(b)=rZ_\tau(a),\quad
          B_0(b)=rB_0(a)+C_0.                                  \tag{2}
\]

Now introduce the monic four-model hull
\[
                        M(X)=(X-s)(X-2s)(X-x)(X-y).
\]
Both scalar inputs \(M(c),CM(c)\) are actual degree-at-most-five numerical vectors. At the honest a/b receivers their advances are the ordinary primitives \(JM,J[XM]\). They have zero numerical read at every prefix model and the entire repeat fibre on its raw peers. The dirty-axis tap is zero. Thus at a,
\[
 \begin{aligned}
 JM(a)&=B_0(a)M(0)+B_\kappa(a)M(\kappa),\\
 J[XM](a)&=\kappa B_\kappa(a)M(\kappa).
 \end{aligned}
\]
The b equations additionally include \(kM(a)\) and \(kaM(a)\). Subtracting r times the a equations using (2) eliminates the unknown host coefficients. The resulting conditions, with the displayed nonzero original denominators cleared, are the following four linear conditions on M:
\[
\begin{aligned}
 &P(\kappa)(\kappa-\tau)J[XM](a)
            -[I_2(a)-\tau I_1(a)]M(\kappa)=0,\\
 &P(0)\tau\bigl[\kappa JM(a)-J[XM](a)\bigr]
      -[\kappa\tau I_0(a)-(\kappa+\tau)I_1(a)+I_2(a)]M(0)=0,\\
 &J[XM](b)-rJ[XM](a)-kaM(a)=0,\\
 &JM(b)-rJM(a)-kM(a)-C_0M(0)=0 .
\end{aligned}                                                   \tag{3}
\]
For the second line we used \(\kappa JM(a)-J[XM](a)=\kappa B_0(a)M(0)\). Thus (3) follows from genuine numerical advances of grade at most six. It is valid without assuming boundedness/integrality of the arbitrary donor clocks or A-entries, or that the other clock values differ from a fixed score.

## 3. Saturated degree-five and degree-four minors

Let \(L_j\) be the four linear functionals in (3), for \(j=0,1,2,3\), with \(\tau=2s\) substituted. Their coefficients are linear in \(s\) in the first two rows and independent of \(s\) in the other two. Because M is of the form
\[
                       M=(X-s)(X-2s)(X^2+u_1X+u_0),
\]
the \(4\times3\) matrix
\[
  E_{ji}(s)=L_j[X^{i+2}-3sX^{i+1}+2s^2X^i],\qquad 0\le i\le2,
\]
has a nonzero kernel at the actual s, with last coordinate 1. Every three-row minor vanishes. For the row triples \(012,013,023,123\) the respective a priori upper degrees in \(s\) are \(8,8,7,7\).

Every such minor has an **exact characteristic-zero monic factor \(P(s)\)**. To see this, let \(s_0\) be any of the three distinct P-roots and specialize \(\tau=2s_0\). Test the polynomial \(M_0(X)=P(X)(X-\tau)\). It is divisible by \((X-s_0)(X-2s_0)\), so corresponds to a nonzero kernel candidate (last coordinate 1). At a one has
\[
 JM_0(a)=I_1(a)-\tau I_0(a),\quad
 J[XM_0](a)=I_2(a)-\tau I_1(a),\quad
 M_0(\kappa)=P(\kappa)(\kappa-\tau),\quad M_0(0)=-\tau P(0).
\]
The first two rows of (3) vanish by direct substitution. The last two vanish by \(g_1(b)=rI_1(a), g_2(b)=rI_2(a)\), and \(g_0(b)-rI_0(a)=C_0P(0)\); these identities are independent of s. Thus each minor vanishes at every simple P-root. Division by monic P gives four polynomials with degree caps
\[
                             5,\quad5,\quad4,\quad4.
\]
In the actual tableau \(P(s)=w_3\ne0\), so all four quotient polynomials must vanish at actual s. This removes the factor only where its nonzero guard is genuinely known; no modular saturation or sample-based degree inference is used.

## 4. Complete exact residue exclusion

The proper fixed reflected roots of \(D_5(1-X)\) modulo the prime 283 are
\[
                         69,\ 106,\ 142,\ 178,\ 215 .
\]
They are simple, distinct, neither zero nor one, and the leader 132 is a unit. Iterate every three-element reflected P-root subset \(R\) and either order of the remaining positive forward roots \(a,b\) (20 cases). Work in the entire cubic coefficient quotient over \(\mathbb F_{283}\)
\[
       \mathbb F_{283}[p]/\bigl(p\,\mathcal P'(p)+2\mathcal P(p)\bigr),
       \qquad \mathcal P(X)=\prod_{\rho\in R}(X-\rho),
\]
with \(\kappa=1-p\). No assumption of irreducibility is made; coefficients inverted by polynomial Euclidean division are explicitly checked units there.

The attached elementary-integer checker computes the four minors of (3), divides each by monic P, verifies zero remainder, and computes their common monic gcd, using only unit leading divisions in this cubic coefficient ring. The exact receipt is:

* 20 ordered complementary-root cases;
* all five fixed denominator factors \(a,P(a),P(0),I_1(a),D_a\) nonzero in every case, product of the 100 residues \(238\bmod283\);
* all four quotient degrees exactly \((5,5,4,4)\) in every case; product of the 80 leading-coefficient multiplication determinants in the cubic ring \(108\bmod283\), each nonzero;
* 17 checked unit inverse operations per case (including the four monic divisions), 340 total;
* common gcd equal to 1 in all 20 cases.

This is characteristic-zero exclusion, not an assumption that an arbitrary real coefficient reduces integrally. In the characteristic-zero splitting field of the fixed quintic, take a place above 283 and extend it to include the true stationary host \(p=1-\kappa\); the fixed roots and p are integral there because their defining polynomials have unit leaders (132 and 5). The exact fixed guards are units by the complete residue table. Thus all coefficients of the four saturated characteristic-zero polynomials are integral. At least one, in fact all four, reaches its a priori degree cap with a unit leader at every such host residue, as proved by its unit multiplication determinant in the entire cubic quotient. Its vanishing would make actual s algebraic and integral at an extension of that place. Reducing all four equalities yields a common zero of the four quotient polynomials over a residue field extension. The computed Euclidean gcd 1 gives a Bézout identity in the coefficient quotient and hence in every such extension. This contradiction proves the stated physical chronology exclusion. Notice that the bound on degree, the factor P(s), and the original \(P(s)\ne0\) guard are all established before reduction; otherwise a lost leading term or a common zero at infinity could invalidate the argument.

This proof leaves (9,11),(10,11), makes no native Lean claim, and does not tighten the unrestricted 19–20 interval.
