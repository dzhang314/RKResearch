# A width-eighteen ERK12 tableau cannot have only the physical origin weight zero

**Theorem.** A strict real eighteen-stage explicit tableau of ordinary
rooted order at least twelve cannot have $b_1=0$ and $b_i\ne0$ at
all physical positions $i=2,\ldots,18$. The eighteenth weight must
be nonzero by trimming and the ordinary width-eighteen floor.
Consequently, if such a
width-eighteen tableau has any zero ordinary output weights, at
least one must be internal (physical positions $2,\ldots,17$).
The all-live chart and the cases with an internal zero remain separate;
this is not an unrestricted nineteen-stage lower bound.

Use the notation of the existing
[pure ghost ingress](../erk12-eighteen-pure-ghost-ingress/README.md):
grade is size minus one; $F_j$ denotes true zero-model vectors,
$E_j$ the full numerical bank, and $L_j$ the actual backward rows.
The actual first clock is zero. Each genuine pure vanishes
at the **literal** physical origin, since both its numerical rooted
value and its model evaluate to the same constant there.
The singular diagonal $B=\operatorname{diag}(b)$ is therefore
injective on every $F_j$, and nonsingular on their allowed physical
supports. This does not say that $B$ is nonsingular on $E_j$.
Ordinary duality and the true grade-six polynomial separation give
\[
 f_5=5,\quad f_6=6,\quad \operatorname{Ann}(E_6)=BF_5,
 \qquad F_6=F_5+CF_5.
\]
For clarity, the first rank identities follow from
$f_5\ge5$, $f_6\ge f_5+1$,
$BF_5\subset\operatorname{Ann}(E_6)$, and
$\dim E_6=7+f_6$; the last follows from the ordinary
degree-five outgoing Hermite gain, excluding $C$ invariance.
There is no change to the ordinary moments or to the physical
first (or last) stage in this argument.

Exactly as in the ghost ingress, the full annihilator has zero
origin read, so $e_1\in E_6$. Its true grade-six model is the
ordinary shifted Legendre $L_6$ with $L_6(0)=L_6(1)=1$:
the six moments against $1,X,\ldots,X^5$ are zero because
$b_1=0$, and the actual origin read is $1$.
This is a true pair at the unweighted coordinate, not an
extrapolated numerical marker. In particular it meets the
origin-pencil hypothesis in the earlier two proofs: with *monic*
Jacobi $J_5,J_6$ for weight $X\,dX$,
\[
            L_6/924=J_6+(3/13)J_5 .
\]
That scalar identity and the vanishing fixed ordinary moments
are independently checked. The earlier exact degree-six
pencil resultants therefore include this model without a new
arithmetical exceptional case.

## 1. Localization and the former all-live decoders

Write the rank-one clock form
$F_5=U+wP_{r-1}(c)$, $F_6=U+wP_r(c)$, with $U$ the
maximal invariant core and $r=5-\dim U$. Every member
of $U$, every choice of physical head $w$, and the true
quadratic defect $d$ vanish at physical 1.
For any subset $S$ of a single numerical fibre, the rows
of $\operatorname{Ann}(E_6)$ supported on $S$ are exactly
$B$ times the $U$ directions supported on $S$:
a head coefficient of degree at most $r-1$ cannot be
supported at one of at least $r+1$ effective labels.
The support step legitimately uses injectivity of $B$
on pure physical coordinates; the automatic zero at 1
does not hide an extra coefficient. If $S$ includes
physical 1, every such localized annihilator still
has zero first entry; the full numerical rank argument
there remains valid. In particular an internal peer
with numerical clock zero is not silently removed or
identified with the physical origin.

Here are the old proof reductions, with their use of a
nonzero individual weight accounted for.

* **No invariant core.** The proof of the
  [no-core exit](../erk12-eighteen-no-core/README.md)
  uses the full $BF_5$ annihilator and the exact $F_5,F_6$
  ranks above. In the no-core bank its single-fibre
  ranks and different-head peer argument are numerical.
  The square-fit argument uses weights of *head-active*
  physical rows, including at the possible exceptional
  pole. They are all off the physical origin and are
  nonzero. The rank-four $E_7$ cap uses only injectivity
  of $B$ on $F_4$. The final moment-cut tests are
  genuine ordinary products with factors $X$ at the
  start; they use neither a positive origin weight
  nor any sign of the numerical clocks. The real
  rank-three pole uses the same positive quartic
  certificate. Thus $r=5$ is impossible here.
* **Nonzero first backward residual.** In the
  [nonzero first-residual proof](../erk12-eighteen-nonzero-first-backward/README.md),
  the exact $L_j$ ranks and $L_5=BF_5$ follow from
  the above annihilator and $\ell_1=bA-bY\ne0$.
  All clock shifts on the backward side lift through
  $B$ on the pure support, so the invariant low-rank
  exclusions and the $r=3,4$ bank comparisons are
  unchanged. The rank-one and rank-two local isotropic
  forms use the support of an actual backward row
  or $B$ restricted to the support of true $U$
  modes, all disjoint from the zero-weight origin.
  The varying-core four-moment groups are on such
  a support, even if its numerical clock happens
  to equal zero. The square and cubic head fits
  require only the real origin pair and the first
  nonzero numerical discrepancy after actual core
  correction. The constrained $r=4$ use of the
  tight-rank quadratic argument is the uniform-mask
  case, which does not spend a terminal premise.
  The two fixed primitive tests use the allowed
  degree-six pencil above, unaffected by $b_1=0$.
  Thus $\ell_1\ne0$ is impossible.
* **Minimal backward rank.** If $\dim L_5=4$,
  the [tight reverse proof](../erk12-eighteen-tight-reverse-all-live/README.md)
  takes $\ell_1=0$ and $c_{18}=1$; the last weight
  is nonzero here. The reverse eigenline lemma
  itself is valid for arbitrary weights and that
  exact paid rank ladder. Projecting its $h$
  and clock marks into $BF_5/BU$ only needs the
  same pure support injectivity. It leaves $r=4$,
  just as before. If $d$ is a head, the only
  weighted local nonvanishing tests use the
  support of actual $u\in U$ or nonzero $d$;
  neither includes physical 1. In the varying-core
  subcase, the marker is either the **live
  terminal** or a supported genuine pair at
  its numerical clock, with the same weighted
  scalar moment; none of those arguments reads
  $b_1$ as nonzero. If $d\in U$, the uniform
  mask and the test $h\odot s$ use genuine
  support rows, and the leakage and primitive
  tests borrow only the actual $e_1$ with its
  degree-six origin model. All exact fixed split
  and pencil certificates already apply.
  This excludes $\dim L_5=4$.

These transfers do not use the later literal endpoint-pair
detector (which would imply $b_1=1/42$ only in its own tighter
chart), nor do they involve a weighted transpose with singular
$B$. The arguments use original paid order and genuine
backward residuals, which are still defined when $B$ is singular.

## 2. The remaining rank-five zero-residual case

The only remaining possibility is $\ell_1=0$ and
$\dim L_5=5$: the ordinary order-twelve lower flag gives
$\dim L_5\ge4$, while $\dim \operatorname{Ann}(E_6)=5$.
The physical last weight is live, so $bA=bY$
gives $c_{18}=1$. The true terminal axis is in
$E_6$: $L_5=\operatorname{Ann}(E_6)$, and all these
backward rows vanish on the actual terminal because
$A e_{18}=0$ and $Y e_{18}=0$. Multiplying that true
grade-six axis by genuine $F_5$ and testing by $b$
makes every $F_5$ read zero at physical 18; its
$C$ advance $F_6$ also vanishes there. Now the true
origin pair $e_1=L_6(c)+F_6$ reads
$0=L_6(1)=1$ at physical 18, impossible.

This finishes the sole-origin ghost chart. The stock
certificate verifies only the new exact scalar model
ledger. The tableau implication is the written proof
and its scoped transfers above, not a native ERK bound.

