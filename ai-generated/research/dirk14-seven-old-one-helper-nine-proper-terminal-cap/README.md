# Nine live distinct proper labels with a terminal zero reverse clock are insufficient in this one-helper fold

Keep the seven-old \(P_4\) decoder, the literal leading zero-weight
raw helper at \(c=1/5\), and the true three low restores of the
[one-helper fold](../dirk14-seven-old-one-helper-repeat-free-cap/README.md).
There are twelve individually live new rows following the helper.
The last is \(X=1-c=0\), with no other new \(X=0\).
There are exactly nine **distinct proper** new labels \(0<X<1\);
all nine pooled proper weights are nonzero and no other clocks
are admitted except \(X=1\). The two surplus rows may be two
separate doubled proper labels, one tripled proper label, one
proper double plus one new \(X=1\), or two new \(X=1\) rows.
Their chronological positions are arbitrary; their actual
physical weights can have either sign.

There is no ordinary real order-fourteen tableau of width 20
in this chart, without assuming \(D_0=0\), \(D_1=0\), any local
defect, a tie or positive weights. The scope includes the
topology of the [literal exact-order-twelve continuation](../dirk14-seven-old-one-helper-two-repeats-order12/README.md),
but does not depend on its scalar choices. Zero-pooled proper
labels, later zero-weight rows, another new \(X=0\), a different
proper count/old fold or exterior clocks are **not** covered.
This is not an unrestricted stage lower bound.

## Original tests and pooled scalar projection

Use \(U=2X-1,\ B(U)=U^2-1,\ I=\tfrac12\int_{-1}^1\),
\(Jq(U)=\tfrac12\int_U^1q(T)\,dT\), and the raw
\(D_j=N^\top(wX^j)-wX^{j+1}/(j+1)\) with \(X^0=1\).
The original old/new integration and padded-tree calculation
is that in the linked one-helper fold. Its actual low coefficient
rank-six audit extends unchanged to repeated clocks: evaluated
\(BP_4\) is injective on the nine distinct proper labels.
Every source killing \(Z_7\) has zero helper entry. For \(m\ge7\),
\(Z_m\) contains evaluated \(BP_{m-3}\) and the helper unit.
Actual order fourteen therefore gives \(D_j\perp Z_{13-j}\)
for \(j=0,\ldots,6\).
For \(v\perp Z_m\), a polynomial pad of degree \(k\) gives
\(N^\top(p(U)v)\perp Z_{m-k-1}\) in the ranges below.
Indeed for a term \(c^j\) the true parent with \(j\) further
leaves has size \(|\tau|+j+1\), and its decoded correction
lies in the endpoint-factor subspace of polynomials of degree
at most \(5+j\). In all applications \(5+j\le m-1\);
the latter is within \(BP_{m-3}\). In particular
\(v^\top p(U)Nq=0\) on \(Z_7\) for \(p\in P_{m-8}\).

Let \(a,b\) be the first two *distinct proper* labels in physical
order. On \(q\in B(U)(U-a)(U-b)P_2\), with helper entry zero,
the *earliest* output at either of these two proper labels is
zero: until the second first occurrence, all available donor
entries are zero, also at physical endpoint copies.
The original seven \(D_j\) moments give
\(\sum_i w_i M(U_i)(Nq)_i=I(MJq)\) for \(M\in P_6\).
All these identities use original physical weights.

Put \(\Omega=B\prod_{y\ {\rm proper}}(U-y)\) on the nine
distinct proper labels. The scalar rule weights are pooled
over all physical equal-clock copies and the two old endpoints.
At proper \(y\) this nonzero mass is
\(\kappa(y)/\Omega'(y)\), with \(\kappa=I((\Omega(T)-\Omega(U))/(T-U))\).
For \(v\perp Z_m\), its **pooled** proper entries are zero if
\(m\ge11\) and otherwise have cofactor \(R(y)/\Omega'(y)\) of
degree at most \(10-m\), by the exact \(BP_{m-3}\) and Vandermonde
rank. Thus \(D_1,D_2\) have zero proper pools. They both also
have identically zero entries at the terminal \(X=0\), by
causality and \(X^j=0\) for \(j=1,2\).

Here is the contact test that will be applied to \(v\) with
\(m=9,10\), a zero entry at terminal \(X=0\), and enough
known equal-output constraints on \(q\). Take
\(p\in P_{m-8}\), \(M\in P_6\), a total of \(m\) coefficients.
At each of the seven proper labels except \(a,b\), require
\(\kappa M=pR\). At the terminal label impose \(M(-1)=0\).
These eight constraints are sufficient when a repeated group's
outputs are all equal, and when any new \(X=1\) output is
already zero. Across any proper group whose outputs coincide,
pairing with physical weights agrees exactly with the pooled
ratio. If nevertheless there is one uncontrolled group, it
will cost at most one extra constraint, as described below,
and any altered proper comparison will be at \(a,b\) only.

To see the obstruction, suppose \(R\ne0\) and that the endpoint
and group constraints make the actual weighted \(M\) action
equal to the paid \(p v\) action (or to it plus already-paid
actions). A nontrivial matching solution has \(p\ne0\), since
\(M\) then vanishes on all seven nonexceptional proper labels
if \(p=0\). It also has \(M\ne0\), since
\(\deg(pR)\le(10-m)+(m-8)=2<7\).
The scalar identity gives \(I(MJq)=0\). Subtract the degree
at-most-nine top Lagrange sum of \(pR Jq\) on \(\Omega\)
(degree eleven): all terms cancel except those at \(-1,a,b\)
and the term at \(+1\) is zero because \(Jq(1)=0\).
The three linear functionals \(I(q),Jq(a),Jq(b)\) are
independent: their differences are contiguous interval integrals
over the three intervals cut by \(a,b\) in \([-1,1]\), where the
fixed factor of \(q\) has strict sign and the free quadratic
cannot have three different real zeros. Hence \(\kappa M=pR\)
also at \(-1,a,b\). On \(Q_{10}=\Omega/(U-1)\) this gives
\[
   I((1-U)M^2)
           =-\sum_{Q_{10}(y)=0}\frac{(pRM)(y)}{Q_{10}'(y)}
           =0
\]
by degree-13 scalar precision and \(\deg(pRM)\le8<9\).
This is impossible. Therefore a matching system with fewer
than \(m\) homogeneous equations forces the proper cofactor
of the given source to be zero. For \(m\ge11\) that conclusion
already follows by rank, without matching.

One uncontrolled group in the \(m\ge10\) case is handled as
follows. An uncontrolled single physical \(X=1\) needs one
actual weighted ratio match. A proper group other than \(a,b\)
can be silenced by \(p(y)=M(y)=0\), replacing its one ordinary
constraint by two. A proper double at \(a\) or \(b\) needs
at most one real ratio constraint at the later copy, since
the first output is zero; this preserves the required Lagrange
matches off \(a,b\). Finally, for a proper triple at \(a\) or
\(b\), suppose a nonzero vertical form \(s\) on it is known to
kill \(Nq\). Its restriction to the two later indices is
nonzero (the sum of its coefficients is zero). Make the
two later components of \(p(y)v-M(y)w\) proportional to those
of \(s\), one homogeneous determinant condition. This is an
exact match modulo the already-paid \(s\) action, again with
no new scalar discrepancy outside \(a,b\).
When an excluded group is silenced, the added \(M=0\) at that
label still ensures the seven zero tests when \(p=0\).

## Two allowed singular axes, with completely general actual defects

Exclude initially the no-proper-repeat case, which is already
covered for arbitrary placement by the [repeat-free theorem](../dirk14-seven-old-one-helper-repeat-free-cap/README.md).
In the other cases the two-dimensional space \(\mathcal L\)
consists **exactly** of: the two pair lines if there are two
doubles; the full two-dimensional zero-sum vertical space of
the one triple; or the proper double line and the single
endpoint line \(\mathbb R e_{X=1}\). This is the joint kernel
of proper pooling and the helper and terminal coordinates.
Thus \(D_1,D_2\in\mathcal L\). At least one is nonzero:
at the physically last nonzero \(X=x\), the only later row
is terminal \(X=0\), so zero \(D_1,D_2\) there would require
the same self tap to be both \(x/2\) and \(x/3\).

* If \(D_1,D_2\) are linearly independent, the two form a
  basis of \(\mathcal L\); both kill \(Nq\) on the input space.
  This forces each proper repeat class flat in its **actual
  outputs**, and also any \(X=1\) output zero. Their transpose
  images kill \(Z_m\) with \(m\ge10\) and have terminal entry
  zero by chronology. The eight-contact test proves that both
  images have zero proper pools, hence \(N^\top\mathcal L
  \subset\mathcal L\).
* Suppose they span a line and it has live directions at two
  different clock labels. A linear clock pad isolates each of
  the two components of this nonzero source. The original
  unpadded action of each isolated component is zero on the
  input space, and its transpose image kills \(Z_m,\ m\ge9\)
  (the initial source kills \(Z_{\ge11}\)). Thus the two
  physical constraints are both paid and the eight-contact
  test applies again to each isolate's image. This proves
  invariance of \(\mathcal L\).
* Otherwise choose a nonzero actual source \(s\) spanning the
  line of \(D_1,D_2\), supported at one scalar label. It kills
  \(Z_{\ge11}\) and \(H=N^\top s\) kills \(Z_{\ge10}\).
  The terminal coordinate of \(H\) is zero. If \(s\) is one
  of the simple axes, that axis is flat or invisible on the
  input space, with at most one other uncontrolled group.
  If the support is a triple, the nonzero \(s\) relation
  pays the triple matching test. In either case at most nine
  equations are needed, forcing \(H\in\mathcal L\).
  If \(H\) is independent of \(s\), then both kill \(Nq\);
  hence all proper repeats are flat and any endpoint
  \(X=1\) is invisible. Now \(N^\top H\) kills \(Z_{\ge9}\)
  and the eight-contact test proves it in \(\mathcal L\).
  Since \(N^\top s=H\), all of \(\mathcal L\) is invariant.
  If instead \(H\) is proportional to \(s\), its **one**
  line is invariant. For a simple proper axis or simple
  endpoint axis this already suffices, as below.

In the remaining case \(s\) is a triple vertical and
\(N^\top s\in\mathbb R s\). The last physical proper row is
in the triple (otherwise its \(D_1,D_2\) would both vanish,
as at a singleton above). Write \(y\) for the common triple
reverse clock and \(j\) for the last singleton proper row.
For each triple member \(i>j\) all later nonterminal receivers
are at that same clock. Hence, using the true actual columns,
\[
                   (D_2-yD_1)_i=w_i y^3/6 .
\]
If \(D_1=c_1s,\ D_2=c_2s\), this forces \(c_2-yc_1\ne0\)
and \(s_i/w_i=y^3/[6(c_2-yc_1)]\ne0\) at **every** such later
member. Since \((N^\top s)_j=0\), their *total actual weighted
tap* into \(j\) is zero. Only the self tap can then contribute
to \(D_{1,j}\) and \(D_{2,j}\) (terminal \(X=0\) does not).
The two zero defects contradict the required \(X_j/2\) and
\(X_j/3\) self tap. This proves the triple rank-one case without
merging a single arbitrary triple relation under entrywise
products.

## Why invariant simple axes actually give a causal contradiction

For all of \(\mathcal L\) invariant, take its annihilator
as a literal raw coordinate subspace: equal inputs at each
proper repeat class, zero input at the new \(X=1\) if present.
For the remaining invariant line case do just its own
proper merge or single endpoint zero constraint. Let \(F\)
duplicate each merged proper group and put zero at the removed
\(X=1\) coordinate when needed; its image is precisely this
subspace. Transpose invariance gives \(NF=F\bar N\).
Order the reduced coordinates by **actual first occurrences**:
a stale later original donor can only belong to a group whose
first occurrence is earlier, so \(\bar N\) is lower triangular.
The reduced weights are \(\bar w=F^\top w\). The duplicate
clocks agree, so clock powers commute through \(F\), and the
exact raw defects of \(\bar N\) are
\(\bar D_j=F^\top D_j\). In each of these cases both
\(\bar D_1,\bar D_2\) are zero, since the eliminated forms
span the original sources. Every remaining physical nonzero
clock has a live weight, using nonzero pooled proper masses
where a merge occurs, and terminal \(X=0\) remains last.
At the last remaining nonzero clock the two zero defects again
require \(X/2=X/3\), a contradiction. This is a statement about
physical chronological matrices and does not assume that a
noncausal weighted compression preserves adjoints.

## Replay

Run `python3 -B replay.py` and `sha256sum -c SHA256SUMS`.
The exact rational audit confirms the coefficient counts,
source grades, triple tail identity and invariant-clock
contradiction; the preceding signed polynomial argument
is the real obstruction. The old low-rank replay is the
linked one-helper repeat-free packet.
