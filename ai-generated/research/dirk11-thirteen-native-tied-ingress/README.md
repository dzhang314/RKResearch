# Native low rows and clocks of the tied real DIRK11 chart

This packet specializes the [literal native order interface](../dirk11-thirteen-native-primitive-ingress/)
to the actual low rows of the [guarded real chart](../dirk11-thirteen-real-triangular-ingress/).
It formalizes those rows without assuming their stage defects, the
barycentric ratio, or any short-flag membership.

* [DIRK11EarlyRadauRows.lean](../../lean/RKCert/ReviewedNative/DIRK11EarlyRadauRows.lean)
  substitutes the tied dirty tap, the two early Radau clocks and their
  explicit rows. $E_2,E_3$ vanish on the Radau ghosts; $E_4$ has the
  same ratio as the taps. The normalized nontrivial numerators factor
  through $x+y=6/5$ and $xy=3/10$. The denominators $y,1-y,2-3y$ are
  proved nonzero from those two relations. The early rows include
  origin taps; discarding them is valid only on positive clock powers.
* [DIRK11EarlyRadauRatio.lean](../../lean/RKCert/ReviewedNative/DIRK11EarlyRadauRatio.lean)
  derives the exact ratio $h_x=\rho h_y$ from the same mass coupling
  used in the eight ghost moments. Let $\gamma=1-u$ and
  $f(U)=(1-U)((1-U)-2\gamma/3)$. Its primitive
  $(1-U)^2(\gamma-(1-U))/3$ vanishes at $u,1$. Integration by parts
  and Jacobi orthogonality give zero weighted integral against
  $\delta-\epsilon UJ_4(U)$. The ghost moment of $\Gamma f$ is zero.
  Their difference consists of only the two Radau terms, so
  $g_x\Gamma(t_x)\rho+g_y\Gamma(t_y)=0$ with
  $\rho=x(2-3x)/(y(2-3y))$. The barycentric read of $\Gamma$ has the
  same support and gives the asserted ratio. No independent
  individual ghost mass evaluation is needed.
* [DIRK11TiedLiteralIngress.lean](../../lean/RKCert/ReviewedNative/DIRK11TiedLiteralIngress.lean)
  proves the other five weighted row sums from the five reverse
  weighted equations and the two paid origin and pure-a rows via
  the five-site Vandermonde. The origin, dirty, two Radau-ghost
  and pure-a row sums follow directly. In particular the seven
  weighted clocks do not have to be checked in a separate tableau
  replay. From the ratio, the two cardinal taps cancel in
  $(Ah)_a$, paying the remaining first-pure action. Using only
  the six supplied low ghost moments, `TiedSource.exact_order`
  derives native `HasOrder 11 A b` and `¬HasOrder 12 A b`.

The chart inputs are still conditional: a literal triangular matrix
must be assembled from the reverse solves, supplying the eight
reverse vector identities, the three old ghost row sums and dirty
column; the actual coupled scalar data must be attached to the
direct real existence proof. This packet does not supply a Lean
width-13 existence theorem. The guard replay and the mathematical
width-13 proof remain separate exact artifacts.

Replay on the pinned native dependency pair:

    cd ai-generated/lean
    lake build RKCert.ReviewedNative.DIRK11TiedLiteralIngress

The source fingerprints and audited axiom sets are in [verified.txt](verified.txt).
