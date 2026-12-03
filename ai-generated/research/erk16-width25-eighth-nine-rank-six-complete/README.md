# The zero-first, rank-six eighth-nine chart is impossible

Let \(K\) be a field of characteristic zero or \(103\).
Consider an original strictly explicit 25-stage Runge–Kutta
tableau satisfying all ordinary rooted order-sixteen equations
over \(K\). Use rooted grades equal to size minus one,
the pure spaces \(F_j\), full spaces \(E_j\), and original
monomial reflected flag \(L_j\). Put
\[
 c=A\mathbf1,\qquad y=1-c,\qquad N=A^{\mathsf T},\qquad
 s=Nb-yb,\qquad d=2N(yb)-y^2b.
\]
Then the following three conditions cannot hold together:
\[
                  \dim F_8=9,\qquad s=0,\qquad \dim L_6=6.
\]
No original terminal-axis condition, pool condition, numerical
seed count, or physical chronology is added to these premises.

## 1. Seed-only exclusion, independently of reverse rank

With \(\dim F_8=9,\ s=0\), suppose the physical nonzero
quadratic seed sites \(\{i:d_i\ne0\}\) carry \(n\ge7\)
distinct numerical labels \(y_i\), and every row of
\(E_8^\perp\) is supported on these sites. This branch
is impossible whether the original reverse rank is
six or seven.

* For \(7\le n\le14\), apply the
  [seven-to-fourteen seed-only theorem](../erk16-width25-eighth-nine-seed-only-seven-to-fourteen/README.md).
  That input is all-paid, meaning \(16!\ne0\).
* For \(n\ge15\), the
  [activated-extra classification](../erk16-width25-eighth-nine-seed-only-activated-extra/README.md)
  earns an actual extra \(dF_5\) read and gives a localized
  extra, a polynomial extended band, or an unshared divided
  extended band. This use of automatic activation is confined
  to characteristic zero and \(103\). At \(n=15\), the
  [fifteen-label theorem](../erk16-width25-eighth-nine-seed-only-fifteen-labels-complete/README.md)
  applies directly; in particular it needs no assumption of
  a vanishing signed \(d\)-pool. At \(n\ge16\), a localized
  representative inside one true seed fibre is excluded by
  the [localized high-label transfer](../erk16-width25-eighth-nine-seed-only-localized-sixteen-labels/README.md).
* For either extended form, the
  [extended physical reduction](../erk16-width25-eighth-nine-seed-only-extended-band-residual/README.md)
  earns exactly seventeen physical seed rows, and the
  classification earns at least sixteen numerical nonzero
  pools. Thus \(n=16\) or \(17\). The
  [sixteen-label extended exclusion](../erk16-width25-eighth-nine-seed-only-extended-sixteen-labels/README.md)
  treats the first, and the
  [original grade-four square](../erk16-width25-eighth-nine-seed-only-seventeen-square/README.md)
  treats the second without replacing a divided trace by
  an ordinary polynomial one.

The two high-label counts in the last bullet are not
identified: one counts physical coordinates and the
other distinct numerical clocks. This argument never
assumes zero signed pools at \(n\ge15\).

## 2. The original rank-six branch earns seed-only support

The all-paid [backward census](../erk16-width25-eighth-nine-backward-census/README.md)
applies because both stated characteristic domains have
\(16!\ne0\). Under the three hypotheses of the theorem it
earns \(n\ge7\) and the rank-six band
\(L_6=dK[Y]_{\le5}(y)\), inside the rank-seven
\(E_8^\perp\); it does not assert equality of these spaces.
The [rank-six offseed transfer](../erk16-width25-eighth-nine-rank-six-offseed-complete/README.md)
then forces all of \(E_8^\perp\) to be seed-supported in these
two domains. Its hypotheses are precisely width, explicitness,
order, the characteristic, and the same three ranks/seeds
conditions stated above. Now Section 1 applies.

This excludes a full rank-six branch of the original width-25
problem, not every width-25 tableau. The rank-seven branch
with fewer than seven seed labels or an offseed annihilator
direction, nonzero first seed, and other eighth pure ranks
do not follow from this theorem.
