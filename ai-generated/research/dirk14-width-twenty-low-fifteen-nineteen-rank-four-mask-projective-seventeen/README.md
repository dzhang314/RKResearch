# The projective seventeen screen excludes all rational four-transitive eight-weight hulls

In the [rank-four eight-weight chart](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-fourth-obstruction/README.md) of the normalized real width-twenty DIRK14 seven-pair window \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), assume the eight distinct weighted clocks are nonzero. Write the ordinary hull as \(H=L_8+\lambda L_7+\mu L_6\) and let \(K=\mathbb Q(\lambda,\mu)\). Suppose the splitting-field group over \(K\) is transitive on ordered four-tuples of distinct roots (in particular \(S_8\) or \(A_8\)). If \(K\) has a valuation of residue characteristic \(17\) at which the projective parameter \([1:\lambda:\mu]\) reduces to a point over \(\mathbb F_{17}\), no actual tableau in this chart exists. **Every rational pair \((\lambda,\mu)\) satisfies this valuation premise**, without any denominator restriction. Thus a rational ordinary hull in this chart would have to fail four-transitivity.

The [affine residue proof](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-residue-seventeen/README.md) treats the \(17^2\) affine points. Here we treat every one of the \(18\) projective boundary points. The groups, valuations, and claims refer to the ordinary hull, not to rationality of the full tableau or to order conditions in a finite-characteristic ring.

## 1. Primitive projective reduction and lifts of finite residue roots

If the valuation coefficients are nonintegral, scale \(H\) by \(c\in K^\times\) so that the minimum valuation of the scaled coefficients is zero. More specifically, divide by an entry of minimum valuation in \((1,\lambda,\mu)\). Its first coordinate then vanishes in residue, and the remaining two coordinates give a nonzero pair over the prime field after unit normalization. Since the leading coefficients of \(L_7,L_6\) are both units, the reduction of the scaled \(H\) is a nonzero polynomial proportional to
\[
                       L_7+tL_6\quad(t\in\mathbb F_{17}),
                       \qquad\text{or}\qquad L_6 .
\tag{1}
\]
A further unit scalar can make the reduced polynomial monic if desired. This is a primitive degree-eight homogeneous polynomial before reduction, although its univariate reduced degree is seven or six.

Extend the valuation to the splitting field. To see exactly which roots can lift, write each actual root \(r\) as a primitive homogeneous linear factor. Use \(X-rZ\) if \(r\) is integral, and \(r^{-1}X-Z\) otherwise. All these factors have integral coefficients and are nonzero in residue. Their product is primitive, since a product of nonzero homogeneous polynomials over the residue field is nonzero. It agrees with the homogeneous scaled \(H\) up to a unit: both are primitive and their proportionality is over the valued field. Thus a nonintegral actual root contributes a factor proportional to \(Z\) in residue, accounting for the root at infinity. Every **finite** residue root has at least one integral actual lift, even when several factors reduce to the same finite root. Four distinct finite nonzero residue roots have four distinct integral lifts.

For each boundary polynomial (1), regard the finite extension used in the replay as embedded in the residue field of the lifted splitting field, using the full set of reduced factors. By four-transitivity choose an automorphism fixing \(K\) that sends the actual ordered stage roles to the chosen lifts, then precompose the valuation as in the affine proof. This preserves the projective coefficients and sends the actual four-role tuple to our checked four finite roots. No physical chronology is permuted.

## 2. The nonmonic quotient gives one common scale for \(v\)

Let \(\ell=\operatorname{lc}(L_8)\), so the actual ordinary monic hull is \(H/\ell\). For every actual weighted root \(r\) the fourth proof uses
\[
                    v_r=\left[\mathcal J\frac{H(x)/\ell}{x-r}(1)\right]^{-1}.
\]
Replacing the monic numerator by the scaled **nonmonic** numerator \(\widetilde H=cH\) changes this to
\[
             \widetilde v_r
                 \coloneqq \left[\mathcal J\frac{\widetilde H(x)}{x-r}(1)\right]^{-1}
                 = (c\ell)^{-1}v_r .
\tag{2}
\]
Any additional unit normalization of the reduced polynomial has the same common-scale effect. It is the same scalar for all roles, regardless of which root has an unbounded actual lift. Thus it spans the true residual line; the necessary fourth determinant still vanishes (its two rows have respective degrees one and two in \(\mathbf v\)). No equality of actual residue rank spaces is assumed.

For an integral selected root, division by \(x-r\) is synthetic, with integral coefficients in the quotient. It commutes with reduction: the coefficients of the higher terms simply drop when the leading terms become zero. This holds even at a repeated finite residue root. The chosen witnesses have distinct nonzero residue role clocks and nonzero reduced primitive denominators in (2). All needed Hermite differences and integer primitive denominators are units. A root at infinity or a collision at an omitted root gives no other denominator; neither those roots nor actual head data are reduced in the proof.

## 3. Exact boundary census and consequence

The two finite modes check all \(17+1\) boundary reductions in (1), including two with repeated finite roots and one with a finite root at zero. For each they find four distinct nonzero finite residue roots with unit fixed denominators, unit third and fourth pivots, and nonzero fourth determinant from (2). Each checked determinant lifts by §§1–2 and contradicts the actual fourth equation. Together with the \(289\) affine residues this exhausts \(\mathbb P^2(\mathbb F_{17})\).

Residue conditions on algebraic parameters are exactly the stated projective valuation premise; no separate rationality assumption on coefficient-field extensions of the actual tableau is made. This leaves the possibility of Galois groups not transitive on ordered four-tuples and algebraic parameters without the stated prime-field projective place, and does not cover the eight-weight separate zero case, nine weights, or an unrestricted stage-bound improvement.

## Replay

The executable reuses the pinned characteristic-seventeen affine engine with degree-seven and degree-six boundary polynomials. Both modes divide the actual degree of the reduced monic representative, enumerate the distinct finite roots with their full factor multiplicities, and agree on the normalized determinant digest. This is an exact arithmetic proof, not Lean-native.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
