# With two unseen clean clocks the first score and the first clean mate are physical 9 and 10

**Result.** Retain the protected real strict nineteen-stage ordinary
ERK12 two/five, two-layer, rank-two \(L_3\), zero-marker
[three-dirty chart](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-charge/README.md)
in its genuine positive normalization.
Suppose exactly two of the other fixed interior clean labels
were seen before the first positive score \(x\).
Denote the unseen raw clean mates in physical order by
their reflected clocks \(a,b\).
All three later dirty peers follow the \(a\)-mate.
At least two follow the \(b\)-mate.
Consequently \(x\) is physical 9, the \(a\)-mate is physical 10,
and the \(b\)-mate is physical 11 or 12.
If it is physical 12, physical 11 is the sole dirty later
peer between the two unseen mates.
These are true physical restrictions, not deletion of any
row or an unrestricted lower improvement.

Use rooted grade equal to size minus one.
The existence of the clean mates and their placement before
the second positive score are from the
[fixed cardinal theorem](../erk12-nineteen-protected-two-five-zero-marker-cardinal-closure/README.md).
At each of the four noninitial positive scored interior labels,
the clean group has one earlier or later raw mate and both
\(s\)-reads are nonzero. In this case the two unseen mates
are both strictly between the first and second positive
scores. The three later dirty peers have three different
clocks distinct from all four paired clean head labels.
They have \(b=0,\ s\ne0\).
After the first score, the only raw stages are these
one-per-dirty-block later peers and the two unseen mates.
The true graded annihilators are
\[
                      L_4=\operatorname{Ann}(E_7)=sP_3(Y),
                  \qquad W=\operatorname{Ann}(E_6)=sP_4(Y).
\]

For clarity, all reflected densities below are polynomials in
the reflected scalar variable \(Y\); write \(J\) for its
primitive from zero. A supported full original row
\(\lambda=b\rho(Y)+sP(Y)\) with \(\deg\rho\le4\)
and \(P\in P_3\) is exact through grade seven for
density \(\rho(Y)\).
Its actual advance is supported strictly before the last
position of its prefix and differs from \(b(J\rho)(Y)\)
by \(sQ(Y)\), \(\deg Q\le4\), on the original full width.
This is the true grade-six weighted Fubini identity.
At an omitted zero-score row with \(s\ne0\), the respective
correction polynomial must be zero at its clock.
The same holds for the advanced correction at a retained
zero-score row that is the literal last position of the
chosen prefix. No shortened ordinary tableau is assumed.

## 1. The cut including the first unseen raw mate

Take the literal prefix ending at the \(a\)-mate
(it is included). Assume that at most two of the
three later dirty peers follow this cutoff.
The \(b\)-raw mate and all four positive interior
scores other than \(x\) are strictly later.
Choose the densities and cubic corrections by
\[
 \rho\in Y(Y-b)P_2(Y),\qquad
 P(b)=0,\qquad P(\theta)=0
          \text{ at every late dirty clock }\theta .
\]
The terminal is canceled by \(\rho(0)=0\) and \(s_{19}=0\);
the two reads of the omitted \(b\) pair cancel already.
There are three other score constraints, at \(a,c,d\),
where \(c,d\) are the other two positive interiors.
The solution dimension is at least
\(3+(3-\#\{\theta\})-3=3-\#\{\theta\}\).
Projection to \(\rho\) has zero kernel: when \(\rho=0\),
\(P\) has the four distinct roots \(a,b,c,d\).
Thus at least one nonzero density exists.

In the actual advance, the raw \(b\) row and the last
included raw \(a\) row both have zero reads and raw
weights zero, so \(Q\) has both roots \(a,b\).
Their later scored partners now force
\(J\rho(a)=J\rho(b)=0\).
Also \(J\rho\) has double roots at zero and at \(b\),
from the derivative \(\rho\).
In degree at most five, the possible primitives have
dimension one and take the form
\[
                           J\rho(Y)=v\,Y^2(Y-b)^2(Y-a).
\]
This already rules out at most one late dirty peer,
when the true density space had dimension at least two.
In the case of exactly two late dirty peers at
\(\theta_1,\theta_2\), write
\[
 \begin{split}
      P(Y)&=\alpha (Y-b)(Y-\theta_1)(Y-\theta_2),\\
      Q(Y)&=\beta (Y-a)(Y-b)(Y-\theta_1)(Y-\theta_2).
 \end{split}
\]
These are forced by the degree caps and the exact
support zeros of the initial and advanced rows.
Both \(\alpha,\beta\) are nonzero:
\(\rho(a)=v a^2(a-b)^2\ne0\) forces \(\alpha\ne0\)
at its scored partner, and \(J\rho(c)\ne0\)
forces \(\beta\ne0\) at that actual later score.
At \(c,d\) the same genuine ratio \(b/s\) in the
initial and advanced equations gives
\(J\rho/\rho=(\beta/\alpha)(Y-a)\).
The denominators \(\rho(c),\rho(d)\) cannot vanish
there because \(P\) has its three different roots.
Differentiating the explicit primitive and
dividing by the nonzero fixed factors, we obtain
\[
           \frac{(c-a)(2c-b)}{c(c-b)}
                =\frac{(d-a)(2d-b)}{d(d-b)}.                 \tag{1}
\]
The [fixed split-prime replay](replay.js) excludes (1)
for all 120 orientations of four distinct positive
fixed reflected interior labels.
Indeed the reflected fixed set is again the five roots
of \(D_5\) (the polynomial is antisymmetric about \(1/2\)).
Clearing the denominators in (1) gives a polynomial
checked on all split residues. Products are 629 and
1336 at 653 and 1373. The five integral roots have
distinct reductions and every ordered original
quadruple therefore reduces to a checked one.
No free stage coefficient or dirty clock is reduced.
Thus all three dirty peers are after the \(a\)-mate.

## 2. The cut immediately before the second unseen raw mate

Now cut just before the \(b\)-mate.
The latest raw \(a\)-mate is retained.
There are still no later positive scores in this prefix
except the initial \(x\): all other four scores follow
\(b\) because both mates precede the second score.
At least one dirty peer must be omitted, by the
[earlier one-omitted-mate argument](../erk12-nineteen-protected-two-five-zero-marker-three-dirty-weighted-cuts/README.md#3-one-unseen-clean-mate-with-too-few-late-dirty-peers):
if there is none, every \(\rho\in Y(Y-b)P_2\)
is admitted using a cubic correction with root at \(b\)
and interpolation on the other three scores, but the
advance requires \(J\rho(b)=0\) on all of them.

Suppose exactly one dirty peer is omitted, at \(\theta\).
The last retained row is then an actual dirty peer
at some \(\delta\ne\theta\): two dirty peers have
already occurred after \(a\), and there are no
other scores or raw types between \(a\) and \(b\).
The domain for the same supported densities now has
dimensions three for \(\rho\) and two for \(P\)
(roots \(b,\theta\)), and three score conditions.
It gives at least a two-dimensional density space;
again the projection to \(\rho\) is injective.
The true advance requires \(J\rho(b)=0\), hence
this density space is exactly the two-dimensional
room
\[
                        J\rho=Y^2(Y-b)^2 R(Y),
                        \qquad R\in P_1.
\]
The corresponding original corrections have shapes
\[
       P=(Y-b)(Y-\theta)L(Y),\qquad
       Q=(Y-b)(Y-\theta)(Y-\delta)M(Y),
                       \qquad L,M\in P_1 .
\]
Here the new root \(\delta\) is furnished by the
shortened advance at the literal last retained raw.
At the three later scores \(y\in\{a,c,d\}\),
the advanced \(M\)'s for \(R=1\) and \(R=Y\)
have values related by the factor \(y\), since
both are determined by
\(-b_y J\rho(y)/[s_y(y-b)(y-\theta)(y-\delta)]\).
As both \(M\)'s are affine, the one for \(R=1\)
must be a constant: its product by \(Y\) agrees
with an affine polynomial at three distinct labels.
The constant \(M_0\) is nonzero from the nonzero
actual \(b,s\) and the primitive \(y^2(y-b)^2\).

For the other density (\(R=Y\)), its actual
initial \(\rho\) is \(Y^2(Y-b)(5Y-3b)\).
Eliminate the same \(b/s\) ratios using \(M_0\).
Its initial affine \(L\) must therefore satisfy
\[
                    L(y)/M_0=\frac{(y-\delta)(5y-3b)}{y-b}
                           \quad(y=a,c,d).
\]
After multiplication by \(y-b\), a degree-at-most-two
polynomial with these three roots must be identically
zero. Evaluation at \(b\) gives the forbidden
nonzero \(2b(b-\delta)\).
This proves that at least two dirty peers follow the
\(b\)-mate.

Since all five \(U\)-blocks have their first reps before
\(x\), exactly two clean mates plus origin also precede
it, and no doubled dirty later peer precedes the
\(a\)-mate, there are exactly eight rows before \(x\).
Thus \(i_x=9\). Nothing can intervene before the
\(a\)-mate after \(x\), so its actual position is 10.
Between \(a\) and \(b\) there can now be at most one
of the three dirty later peers and no scored row.
This is the claimed literal placement.

The tableau deductions are written; run `node replay.js`
for the one fixed polynomial comparison.
