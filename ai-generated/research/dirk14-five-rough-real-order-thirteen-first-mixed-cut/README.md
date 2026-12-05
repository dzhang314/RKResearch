# Both order-fourteen cut pairings at prefix ten, together with six terminal pairings

There is a real, twenty-stage DIRK tableau of exact order thirteen satisfying **both** prescribed order-fourteen pairings at the cut after stage 10 and all six at the cuts after stages 14–16. The six prescribed pairings at stages 11–13 are each nonzero. This improves the [comparison tableau](../dirk14-five-rough-spectral-inlet-six-terminal-cuts-real-order-thirteen/README.md), which satisfied only the six terminal pairings. It is not an order-fourteen method or a new stage bound.

We retain two witnesses in chronological order. **A** was the first to combine one prefix-10 pairing with all six terminal ones. **B** satisfies both prefix-10 pairings and is the stronger witness.

## Solve for the projective values of the actual support

Use the five-rough, one-hidden inlet and the terminal beta moments from the comparison tableau. We no longer require the unrelated spectral projective values of its original scalar center. The variables are the four real virtual roots \(z_i\) of \(P\), the first nonorigin measured abscissa \(s\), the first physical rough \(x\), the normalized second and fourth rough abscissae, and the three terminal parameters \(\theta,d,w\). Write \(Jp(x)=\int_0^x p(u)\,du\).

Seven common equations give (i) degree-thirteen scalar quadrature, (ii) the two required third-stage clock/mark matches, (iii) the original fourth and fifth rough marked actions, (iv) the four-terminal-site beta equation \(\mu[uP_b(u)]=0\), and (v) the fifth-terminal-site determinant. Here \(P_b(u)=P(1-du)\), \(K(v)=\mu[u(P_b(u)-P_b(v))/(u-v)]\), and the three as-yet-unplaced rough sites are obtained from the cubic residue interpolation of the comparison tableau. The fifth rough stage has zero diagonal by construction; the subsequent measured stage need not.

For clarity, let \(B_5\) be the hull of the first five physical rough sites, let \(Q(X)=X-\tau\) use their genuine physical pole, and write \(v_i=(1-z_i)/d\). At \(z_i\) the monic quartic hull of the first four reverse roughs, in reverse coordinate, is proportional to \(-v_i Q(z_i)/K(v_i)\). Its scale is common to the four virtual sites. Therefore the values interpolated by the compensating cubic, up to a common nonzero scale, are
\[
 \frac{Q(z_i)K(v_i)}
 {\Omega_i P'(z_i)B_5(z_i)v_i(v_i-w)}. \tag{1}
\]
If \(a\) is the compensating rough placed in the late block, the actual projective values \(D_i\), normalized by \(D_4=1\), are proportional to
\[
 \frac{v_i(v_i-w)(z_i-a)}{K(v_i)}. \tag{2}
\]
These are formulas for the **actual** support. The final replay independently reconstructs \(D_i\propto H_6(z_i)/Q(z_i)\) from the six physical late rough sites, and verifies the four early hull residues as well.

## Impose the two prefix-10 integrals

The seventh early rough \(u\) is at stage 11. In the notation of the [earlier cut derivation](../dirk14-four-rough-spectral-center-fourteen-cuts/README.md), put \(M=X(X-s)(X-m_1)\). The degree-at-most-six polynomials \(\pi_{11},\widehat\pi_{11}\) vanish at \(1,m_2,m_3\) and take values \(D_i,z_i D_i\), respectively, at the four virtuals. The cubics \(S_{11},S_{10}\) interpolate \(1/(N_iP'(z_i))\) and \(1/((z_i-u)N_iP'(z_i))\), respectively, with \(N_i=\Omega_i M(z_i)D_i\). The two prefix-10 equations are
\[
 \int_0^1 (\widehat\pi_{11}-u\pi_{11})(x)J(MS_{11})(x)\,dx=0,\qquad
 \int_0^1 (\widehat\pi_{11}-u\pi_{11})(x)J(MS_{10})(x)\,dx=0. \tag{3}
\]
The first is a linear combination of the two prefix-11 integrals. The second uses another right-hand polynomial and is not supplied by that combination.

Merely finding numerical zeros of (3) originally produced two nonreal terminal clocks. To keep the terminal hull real we impose one additional equation: its normalized quartic, already zero at \(1\), must vanish at **\(9/20\)**. The replay divides by these two known factors and brackets both remaining roots. Thus all four are real and distinct, rather than roots of an arbitrary numerically projected hull.

* **A.** Fix \(s=1149/2000,\ x=4779/12500\). The seven common equations, the \(9/20\) equation and the first integral in (3) form a nine-dimensional system. A strict interval contraction gives Jacobian determinant about \(-20.10645\). The possible compensators in physical order are approximately \(0.41977004,0.62346155,0.13194840\). The second integral is in \((7257.50,7257.51)\), so it does not follow from the first.
* **B.** Fix only \(z_4=63087/100000\), and impose both integrals in (3). The ten-dimensional raw system has a strict contraction, with Jacobian determinant approximately \(-124329.976008\), on a box of radius \(10^{-145}\). The compensators in physical order are \(0.07212543,0.39509795,0.63084925\). Two lie quite near virtual sites, but their separations are nonzero on the entire certified box. The terminal quartic has roots \(9/20\), one in \((0.466,0.470)\), one in \((0.833,0.838)\), and \(1\). No third or fourth prefix-10 equation is being silently assumed.

## Why these are actual order-thirteen tableaux

Both constructions re-solve all literal lower-triangular coefficients. The common system above includes the low rough clock/mark equations and the actual fifth rough zero-diagonal equation of the [genuine inlet](../dirk14-five-rough-genuine-inlet-at-spectral-cut-center/README.md). Its exact divided-difference identity then pays the two high forward equations with one genuine pole. The algebraic identity and all its rational-function inversions are rechecked **at each new root**. The measured row integrates through scalar degree five and annihilates the two actual marks by the same isomorphism of its five rough taps with its first five moments. The ninth rough determinant is nonzero. The terminal beta determinant has a nonzero complementary three-column minor. The quartic and compensator roots, pole, cardinal denominators, scalar masses and distinctness conditions are all checked before imposing the complete adjoints.

The [order-thirteen proof](../dirk14-five-rough-spectral-inlet-six-terminal-cuts-real-order-thirteen/README.md) depends only on these identities and ranks, not on that proof's numerical center. In detail:

1. The weight law on the thirteen roughs is \(b_i=\kappa Q(c_i)^2/(P(c_i)G'(c_i))\) with \(G\) their complete hull. The four matched residues transfer the exact scalar moments through degree thirteen. For \(g=P/Q\), the needed \(bg\) and \(bg^2\) moments through degrees ten and seven are cardinal identities. The only needed triple-mark moments have numerators proportional to \(Q^2P^2\) or \(QP^2p_1\) with \(\deg p_1\le1\); their degrees are at most eleven, hence their thirteen-site sums vanish.
2. The nine original forward equations put the size-seven stage vectors in \(\mathcal P_6+\mathbf g\odot\mathcal P_3+\mathbb R\mathbf h\). The terminal hull and its rank-three fifth-site condition supply the seven complete reverse equations of minimal marked degree. Integration by parts and the preceding cardinal moments make these compatible with the forward inputs. The two additional size-seven projections use first-twelve and last-nine minors. Both determinants are separated; for B their values are approximately \(-1.01644\cdot10^{-6}\) and \(3.79924\cdot10^{-31}\). Their correction has only the allowed index-12 diagonal overlap.
3. If every child of a rooted tree of size at most thirteen has size at most six, its output is exact by the scalar and marked moments. Otherwise it has a unique child of size at least seven. Transfer along that child with the seven complete reverse equations; the two remaining reverse actions can occur only against size seven and are exactly the two imposed projections. The hidden singleton is supported at a zero output weight. This is the same filtered tree induction, with all its hypotheses earned at the new parameters.

An independent enumeration evaluates all 20,299 original elementary weights for each matrix. The original tree giving \(\mathbf b^\top\! C^6 A\mathbf c^{\odot6}\) must have elementary weight \(1/98\) in order fourteen. Its defects are approximately \(-4.62052596\cdot10^{-8}\) (A) and \(-2.61394188\cdot10^{-8}\) (B), both strictly separated from zero.

## All fourteen physical pairings

For every pair the replay constructs the literal weighted row and stage column and checks the zero coefficients on opposite sides of the cut. The six terminal integrals are exactly zero by the complete reverse equations: their left cost is at most four, so the reverse scalar integral is exact and its marked correction pairs to zero by the \(bg,bg^2\) cardinal moments. The additional prefix-10 scalar integral(s) are exactly zero by the contraction on (3). The other entries below are **strictly nonzero outward enclosures**, not estimates of whether a small numerical residual is negligible.

| Physical prefix | A | B |
|---|---|---|
| 10 | first zero, second nonzero | both zero |
| 11 | both nonzero | both nonzero |
| 12 | both nonzero | both nonzero |
| 13 | both nonzero | both nonzero |
| 14 | both zero | both zero |
| 15 | both zero | both zero |
| 16 | both zero | both zero |

The next economical condition is one prefix-11 integral: on the exact first equation of (3), killing \(\int\pi_{11}J(MS_{11})\) kills its companion as well. Nothing here says that such an additional simultaneous zero exists.

Run `python -B replay.py` and compare `expected.txt`. `python -B export.py A` and `python -B export.py B` give the physical coefficient enclosures in `tableau-A.tsv` and `tableau.tsv`; B is the default. This is a real existence proof with exact algebra and outward arithmetic, not a Lean-native end-to-end proof.
