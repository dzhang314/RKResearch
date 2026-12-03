# The localized seed-only shape with at least sixteen labels is impossible

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen in characteristic zero or
\(103\). Use original rooted grades, \(c=A\mathbf1,\ y=1-c\),
\(N=A^T,\ s=Nb-yb\), and \(d=2N(yb)-y^2b\). Assume \(f_8=9\),
\(s=0\), at least sixteen distinct numerical seed labels,
and an entirely seed-supported \(E_8^\perp=D_6+K\ell\),
\(D_6=dK[Y]_{\le5}(y)\). Suppose the nonzero extra row
\(\ell\) is supported wholly inside one true seed fibre.
Then this localized shape is impossible. The two extended
bands are not part of the statement.

## 1. The physical pair is forced directly at sixteen labels

The [localized physical reduction](../erk16-width25-eighth-nine-seed-only-localized-band-residual/README.md)
gives seventeen physical seeds, three blind rows, a
rank-two active graph for the ordinary fifth polynomial
trace off the exceptional fibre, and three or four
effective numerical contrasts for \(Q'=(Y-\xi)Q_*\).
Here \(\xi\) is the exceptional fibre's label and
\(\deg Q_*\le4\). With seventeen distinct labels every
fibre would be a physical singleton, impossible for
the nonzero localized row annihilating the constant.
Over seventeen labels is impossible by physical count.

Thus there are exactly sixteen numerical labels, one
fibre being a double and the other fifteen singletons.
The exceptional fibre must be the double, with physical
members \(i<j\) at \(\xi\). The constant moment gives
\(\ell_i=-\ell_j\ne0\), so all \(E_8\) reads at the
two sites are equal. An actual activating \(w\in F_5\)
with polynomial trace \(Q_w\) satisfies
\[
             w_i=Q_w(\xi)+\lambda\,\ell_i/d_i,\qquad
             w_j=Q_w(\xi)+\lambda\,\ell_j/d_j,\qquad \lambda\ne0 .
\]
The equality of reads implies \(d_i+d_j=0\).
Thus the opposite \(d\) and opposite \(\ell\) pair is
earned directly, without the separate triple-fibre
moment argument for fifteen numerical labels.

## 2. Audit the post-pair physical transfers

The following parts of the
[fifteen-label pair port theorem](../erk16-width25-eighth-nine-seed-only-fifteen-local-pair-ports/README.md)
use only this opposite-pair property:
* The actual \(F_4\) base \(w_0\) of \(Q_*\) follows
  from the rank-two single step and the incoming
  invariant-kernel veto; comparisons only need
  the at-least-seven separated labels outside
  the exceptional fibre. In particular it does
  not use a third physical site at \(\xi\).
  The same grade-four product gives
  \(\ell\in E_9^\perp\) from \(dw_0-dQ_*(y)\).
* The raw contrast \(V=Yb(Q_*(y)-w_0)\) is
  supported on the pair and live offseed \(J\).
  Its two actual marked \(bw_0\)-rows pay the
  scalar moments through degree ten and the
  degree-one right ports on \(J\). Every
  \(E_8^\perp\) row has pair sum zero because
  both \(d,\ell\) have opposite entries at
  \(i,j\). Thus the **summed** right port at
  the physical pair is exact as well.
* If its combined weight \(B=b_i+b_j\) vanishes
  (or if \(\xi=0\)), the pair part of \(V\) is
  zero or proportional to \(\ell\), removable
  with no moment or offseed transpose effect
  since \(N\ell\in E_8^\perp\). This would leave
  at least five offseed numerical contrasts
  by the paid weak-four gate, against only
  four actual offseed slots. Therefore
  \(B\ne0,\ \xi\ne0\), and all actual \(F_7\)
  reads at both pair sites are zero because
  the \(bF_7\) rows have pair sum zero.
  In particular \(Q_*(\xi)\ne0\) and the raw
  pair contributes the genuine nonzero pool
  \(\xi BQ_*(\xi)\).
* The same \(\ell\in E_9^\perp\) gives
  \(A_{j,*}-A_{i,*}\in E_8^\perp\). This
  difference is seed-supported and its
  pair sum is zero, so \(A_{j,k}=0\)
  for every physical offseed \(k\ge i\)
  and \(A_{j,i}=0\) by strictness.
  The proof of the optional bound of five
  future singleton labels also still
  applies: the fifteen other seeds are at
  mutually distinct labels, and six
  future singleton zeros kill the actual
  degree-five difference polynomial.
* The actual compensated blind carrier
  equals the pure fifth kernel, both
  having rank three. Thus the forward
  masks of degree at most two pay the
  left primitives of \(Q_*\) at original
  pair readers and live \(J\)-readers:
  both the marked advance of \(w_0\) and
  the scalar primitive defect vanish at
  them in \(F_7\), and blind corrections
  advance through \(F_6\). The only
  possible extra source is the dead
  physical origin, killed by a factor
  \(Y-1\). This argument does not count
  any additional physical row at \(\xi\).

## 3. Both effective contrast counts use the same pair ports

With three effective labels, the original origin
is dead by the localized physical reduction.
The total physical count leaves just three
genuine offseed contrast sites with different
labels, none equal to \(\xi\). The raw contrast
adds the pair clock to make four numerical
labels, none equal to 1 since the effective
\(Q'(1)\ne0\). At the first physical unmasked
reader among the pair and \(J\), use
\(1-Y,(1-Y)^2\) to kill the dead origin.
This is the same forward inference as in the
[three-effective-label physical case](../erk16-width25-eighth-nine-seed-only-fifteen-local-pair-v3/README.md).
The seven raw hull moments and these two actual
left stops give the
[opposite-weight weak-four gate](../erk16-opposite-weak-four-left-compound/README.md)
over characteristic zero and \(103\).

With four effective labels all four \(J\)-sites
are physical singleton contrasts distinct from
the pair label. The raw contrast now has five
numerical labels. For the latest offseed
contrast \(k\), if \(k>j\) the two original
right stops at \(k\) are zero by strictness;
if \(i<k<j\), the only possible later raw
entry is \(j\) and \(A_{j,k}=0\);
if \(k<i\), the pair-summed right reads are
zero because both members lie after all
offseed contrasts and \(A_{j,i}=0\).
These are precisely the required unmasked
\(R=1,Y\) right moments.

If the origin supplies the raw label 1
(either it is offseed or it is in the pair),
take the first nonorigin raw reader with
\(1-Y,(1-Y)^2\). The raw hull factor \(Y-1\)
gives the six beta-weight equations for
the four **internal** labels. The exact
outer stops then give the original
[quartic weak-five exclusion](../erk16-weak-five-quartic-split-projective/README.md).
If the origin is an original seed outside
the pair, \(Q_*(1)=0\) and all five raw
contrast labels are internal. At the
first raw reader use \(1,1-Y\); after
reflection \(q_4=Xq_3\), these are the
two left tests \(Xq_3,X^2q_3\).
The same two true right reads become
\(X(1-X)q_3,X(1-X)^2q_3\).
The **five** raw hull factors give the
six beta moments of the
[five-internal-label cubic exclusion](../erk16-five-internal-seed-origin-cubic-outer/README.md).
Thus both physical origin alternatives
are impossible.

These transfers use the original two-site
premise and original width counts, not the
third row of the fifteen-label exceptional
fibre. The extended seed-only bands remain
distinct from this localized result.
