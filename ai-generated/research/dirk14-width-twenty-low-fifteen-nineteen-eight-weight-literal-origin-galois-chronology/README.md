# A Galois criterion excluding late weighted-class debuts

For the [eight-weight literal-origin chart](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-parametric-chronology/README.md) of normalized real width-twenty DIRK14, suppose the Galois group of \(W_\theta=J_7+\theta J_6\) over \(\mathbb Q(\theta)\) is transitive on unordered pairs of roots and the stabilizer of an unordered pair fixes no root outside that pair. Then **all seven nonzero weighted classes physically debut by the second nonorigin physically weighted row**. This holds in particular for \(S_7\) and \(A_7\).

It excludes the late-debut branch in this chart, not the chart itself. In particular there can be at most two nonorigin weighted exterior singletons. There can be at most three weighted exterior singletons in all if the origin is exterior, and at most two if the origin belongs to a dirty pair.

## 1. One pair admits at most one comparison equality

The full scalar grid consists of zero and seven distinct nonzero real roots of \(W_\theta\). There is at most one negative root. For different nonzero roots \(r,s\), let \(M(r,s)\) be the set of roots \(\tau\notin\{r,s\}\) for which the comparison from the parent result vanishes:
\[
 M(r,s)\coloneqq
 \left\{\tau:\,
 \frac{\mathcal J\ell_\tau(r)}{v_r}
       =\frac{\mathcal J\ell_\tau(s)}{v_s}\right\},
 \qquad
 \mathcal J p(x)\coloneqq\int_0^x p(t)\,dt,\qquad v_r=rJ_6(r).
\tag{1}
\]
Here the set in (1) is taken only over the five other nonzero roots, and \(\ell_\tau\) is the degree-seven cardinal of the full eight-node grid. The fixed \(v\) scale is legitimate and \(v_r\ne0\).

Take only the **two numerically smallest nonzero roots** \(r<s\) for the following ordered-real argument. If \(m=|M(r,s)|\ge2\), let
\[
 P(x)\coloneqq x\prod_{c\notin M(r,s)}(x-c),
 \qquad
 \mathcal D[p]\coloneqq\mathcal Jp(r)/v_r-\mathcal Jp(s)/v_s,
\tag{2}
\]
where the product is over the nonzero roots not in \(M(r,s)\). By interpolation, \(\mathcal D\) vanishes on \(P\mathcal P_{m-1}\): all these polynomials have degree at most seven and are supported in cardinal coordinates only at \(M(r,s)\).

If \(0<r<s\), the density of \(\mathcal D\) on \((0,r)\), \((r,s)\) is \(1/v_r-1/v_s,\ -1/v_s\). If \(r<0<s\), its density on \((r,0)\), \((0,s)\) is \(-1/v_r,\ -1/v_s\). No other root of \(P\) lies inside these open intervals because \(r,s\) are the two smallest nonzero roots and at most one root is negative. Thus after multiplication by \(P\) the density has a constant sign on each interval where it is nonzero, and is nonzero on at least one interval. A constant polynomial makes its integral strictly positive if the nonzero signs agree; otherwise a degree-one polynomial with a zero at the split and the appropriate overall sign does so. This contradicts its annihilation of \(\mathcal P_{m-1}\). Hence \(|M(r,s)|\le1\) for this one pair. No claim that automorphisms preserve its numerical order is needed.

## 2. Algebraic preservation and the orbit obstruction

All grid roots lie in the splitting field of \(W_\theta\) inside \(\mathbb R\). The coefficients of \(\ell_\tau\) are rational expressions in these roots, with denominators nonzero because the nodes are distinct. The primitive integrates polynomials coefficientwise over \(\mathbb Q\). Hence a splitting-field automorphism over \(\mathbb Q(\theta)\) sends the comparison for \((r,s,\tau)\) to that for \((g r,g s,g\tau)\). Equivalently, (1) is the vanishing condition of the rational polynomial comparison \(F_\theta(r,\tau)J_6(s)-F_\theta(s,\tau)J_6(r)\) from the parent proof. This gives \(g M(r,s)=M(g r,g s)\) without using any real ordering or any sign under \(g\).

Pair transitivity now gives cardinality at most one on every pair. If one is nonempty, its unique member is fixed by the pair stabilizer; the hypothesis rules that out. Thus every comparison in the parent product \(\Pi(\theta)\) is nonzero. This is a criterion for avoiding the chronology exception, not a relation between \(\Pi\) and the separate necessary parameter spectrum. In \(A_7\) or \(S_7\), pair transitivity holds and the stabilizer can move each of the five remaining roots using, for example, a 3-cycle on them.

As a narrower structural consequence, if only pair transitivity is assumed and a comparison vanishes, every pair has exactly one comparison label. The action is also transitive on roots: otherwise same-orbit and cross-orbit pairs cannot lie in one orbit (and a group fixing all roots is not pair transitive). There are \(21\) pairs, so each fixed label \(\tau\) occurs on exactly three pairs. For fixed \(\tau\), equality of the normalized primitive values on the six other roots is an equivalence relation. Its three equality edges therefore form either one triangle with three singletons or three disjoint pairs. This observation makes no claim about realizing those patterns.

## 3. Consequence for the actual physical chronology

By the parent causal comparison, if the class at \(\tau\) has not debuted by the second nonorigin weighted row, the two first nonorigin weighted rows have zero actual taps into that entire class, forcing (1) for their clocks. Since (1) is impossible here, all seven classes have debuted. A weighted exterior singleton debuts only at its own weighted raw, irrespective of any unweighted class with the same numerical clock: the causal tap equation is for the actual weighted class, not a numerical pooling. Thus only the first two nonorigin weighted rows can be nonorigin weighted exterior singletons.

With \(m\) total weighted exterior singletons and \(z\) unweighted dirty pairs, the normalized class count is \(7-z+m=8\), so \(z=m-1\). Thus this case also has at most two unweighted dirty pairs, or at most one if the literal origin belongs to a dirty pair. The conclusion excludes both a genuinely late weighted-class debut and any exterior-weight count beyond these limits; it does not exclude other completion clocks or prove an unrestricted stage bound.

One concrete arithmetic family is rational \(\theta\) integral and congruent to zero at both \(29\) and \(37\). The [Radau modular calculation](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-radau-complete/README.md#1-every-five-root-role-can-be-put-at-one-residue-representative) gives irreducibility at the first prime and factor degrees \(1,1,2,3\) at the second. Those same reductions apply to \(W_\theta\) here, so the group is \(S_7\) by the transposition argument. This chronology consequence needs no split place at \(77569\) and is not an exclusion of the entire rank chart at these parameters.

## Replay

The proof above is symbolic; the replay pins the parent definition, causal comparison and exact small-prime factor evidence. It introduces no new finite-field tableau calculation.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
