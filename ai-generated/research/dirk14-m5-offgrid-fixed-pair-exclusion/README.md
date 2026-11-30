# Original real DIRK14 M5 off-grid overlap cannot have two fixed effective reverse clocks

**Result and scope.** In the original real order-14 ordinary DIRK
width-19 full-\(E_{11}\) \(M_5\) double-gain,
\((k,z)=(2,2)\), all numerical \(q\)-pools zero,
\(f_5=4,\ f_4=2,\ F_4\ne U_f\), suppose the actual second
pure direction overlaps the head at an off-grid clock
\(\tau\) with \(G(\tau)\ne0\). The two effective nonzero
reverse correction clocks of the
[off-grid overlap theorem](../dirk14-m5-two-two-zero-pool-escaping-offgrid-overlap/README.md)
cannot both be fixed Lobatto labels, irrespective of \(\tau\)
and without assuming either off-grid amplitude is late.
Consequently a survivor in this off-grid overlap chart has
two distinct effective nonzero clocks: the genuine off-grid
\(u=1-\tau\) and one fixed \(v\ne a\), where \(a\) is the
first proper retained reverse clean. The two repeated classes
are at these two clocks. This neither excludes the remaining
off-grid plus fixed pair nor transfers to a \(G\)-root overlap
or to invariant \(F_4\).

## 1. The fixed pair pencil and polynomial head clock

Use the authentic \(M_4=U_r,\ E_9=\operatorname{Ann}U_r\)
class quotient. By the
[two-fixed-clock analysis](../dirk14-m5-offgrid-terminal-repeat-exclusion/README.md),
if both effective clocks \(u,v\) are fixed, neither equals
the first proper retained reverse clean \(a=y_1\).
The exact anchored degree-at-most-six scalar identities
use correction
\(\Lambda(p)=g_a(v)p(u)-g_a(u)p(v)\), where
\(g_a(y)=y(y-a)(y-a/2)\).
The genuine headed advance is \(N'W\in W P_2\).
Write
\[
 \mathcal R[p](y)=\sum_{j=4}^6 p_j R_j(y)-\Lambda(p)L(y),
 \qquad \deg R_j\le j-3,\quad \deg L\le1.
\]
Normalize \(B_1=1\), \(B_i=\beta_i/W_i\) for \(i=1,\ldots,5\),
and use the actual affine pencil in \(t=[y^3]R_6\)
from the fourteen square prefix equations in the cited analysis.
Here all **fifteen** scalar prefix equations hold identically
on this affine pencil, not just on any physical solution.
Indeed the omitted first degree-two equation for \(y(y-a)\)
follows from its degree-three partner for \(y^2(y-a)\):
subtract \(a/2\) times the former from the latter.
The result is the equation for \(g_a\), identically \(0=0\)
because \(Jg_a(a)=0,\ \Lambda(g_a)=0\) and
\(\deg g_a=3\). Since \(a\ne0\), this proves the
necessary formal redundancy.

For \(j=3,4\) form the rooted prefix hull
\[
       P_j(y)=y\prod_{i=1}^j(y-y_i).
\]
For any signed-only retained head before the \((j+1)\)st
proper clean (ordinary \(\beta=0\), signed \(W\ne0\)),
the actual scalar vectors on \(P_j,yP_j\) vanish
through that head's physical prefix. Its clock \(\rho\)
therefore gives two affine equations in \(t\):
\[
       \mathcal R[P_j](\rho)=\mathcal R[yP_j](\rho)=0.
 \tag{1}
\]
In particular the determinant \(D_j(y)\) of their two
constant/linear-in-\(t\) coefficient rows vanishes at \(\rho\).
The two constituent polynomials have degrees at most
\(j-2,j-1\) in the head clock, respectively, so
\[
                       \deg D_3\le3,\qquad \deg D_4\le5 .
\]
At every one of the first \(j\) proper cleans the
two polynomials \(P_j,yP_j\) are in the paid
prefix spans of the fifteen genuine equations.
Their values thus have
\(\mathcal R[P_j](y_i)=-B_i(t)JP_j(y_i)\) and
\(\mathcal R[yP_j](y_i)=-B_i(t)J[yP_j](y_i)\)
**as identities** of affine polynomials in \(t\).
The two rows are proportional there, so
\[
      D_j(y)=\left(\prod_{i=1}^j(y-y_i)\right)K_j(y),
      \qquad \deg K_3\le0,\quad \deg K_4\le1 .
 \tag{2}
\]
This exact factorization is independent of the reduction
of any clock at a prime or of a possible zero of a formal
\(B_i(t)\). For a competing head at one of these already
rooted proper clocks, (1) and the clean equation already
contradict the actual \(B_i\ne0\) and \(JP_j(y_i)\ne0\).
Those exact primitive guards are replayed.

## 2. The actual first-four quadratic read and the single possible gap clock

The exact replay finds the constant \(K_3\ne0\) for
every order of the six proper labels and every
fixed pair \(u,v\). By (1)–(2) and the \(JP_3\) guard
there is no signed-only retained head before the
fourth proper clean, **at any real clock**. Hence the
quartic polynomial condition \(Q_4(t)=0\) from the
first-four genuine \(N'W\) quadratic divided difference
is fully paid: through each of those rows the actual
signed source agrees with the scalar Lagrange interpolant
on the weighted classes. No earlier off-grid head tap
is being silently dropped.

If a signed-only head is before the fifth proper clean,
it is now in the fourth-to-fifth physical gap.
Use \(j=4\) in (2); the first four labels are excluded
by their primitive guards. Write \(K_4(y)=k_0+k_1 y\).
The replay checks that \((k_0,k_1)\ne(0,0)\).
When \(k_1=0\) there is no such head. Otherwise its single
possible clock is \(y=-k_0/k_1\), so its two equations
imply the zeros of the following affine polynomials:
\[
   A(t)=k_1^2\,\mathcal R[P_4](-k_0/k_1),\qquad
   B(t)=k_1^3\,\mathcal R[yP_4](-k_0/k_1).
\]
These are evaluated **homogeneously**, without dividing
by a possibly vanishing \(k_1\) in any finite reduction.
At least one of the fixed-degree \((4,1)\) Sylvester
determinants for \((Q_4,A)\) and \((Q_4,B)\) is nonzero,
for every fixed choice. A shared finite root would
make the determinant zero even if a leading coefficient
drops: evaluation at that root annihilates the image
of the fixed multiplication map defining the determinant.
Therefore the gap contains no signed-only head.

Now the whole prefix through the fifth proper clean
has no signed-only head, regardless of the actual real
off-grid clock. The paid \(N'W\) quadratic constraints
on the first four and on clean subset \(\{1,2,3,5\}\)
follow as in the pinned fixed-pair proof. Its already
verified nonzero degree-\((4,5)\) resultant exactly
uses these same two polynomials for every fixed pair.
That closes the claimed fixed-pair branch.

## 3. Deductions about the residual actual shape

The empty and singleton effective sets are excluded by
the original overlap and singleton packets, so two nonzero
effective clocks remain. An off-grid label other than the
actual overlap is a pure \(h\)-only block and has discarded
ordinary weight in \(\mathbb R d\) with \(\pi Nd=0\), as
proved in the original overlap theorem. Thus the two
effective clocks must be the one off-grid \(u=1-\tau\ne0\)
and one fixed \(v\). The literal overlap at \(\tau=1\)
is already excluded by the separate terminal-repeat proof.

In fact \(v\ne a\). Otherwise the first proper cubic
condition at \(a\), with two nonzero effective coefficients,
forces \(u=a/2\) (substitute \(v=a\) into
\(\gamma_u g_a(u)+\gamma_v g_a(v)=0\)).
The actual quadratic test \(p=y(y-a)\) gives
\(\gamma_u p(u)\ne0\), so the common correction output
\(H\in W P_1\) is zero strictly before the first proper
clean \(a\): \(\beta p\) vanishes on the earlier weighted
prefix and \(Jp\) vanishes at its only weighted clock 0.
On retained \(N'\), add the rank-one operator
\[
                 x\longmapsto
                   H\,(\gamma_v/\beta_a)\,x_a .
\]
It is causal because its first possible output is at
the source row itself. It restores the \(p(a)\) portion
of the correction on every anchored scalar read, and
changes \(N'W\) only by a multiple of \(H\), still in
\(W P_2\). Thus the entire **paid** scalar/one-advance
interface of the singleton contradiction holds after
this repair with only \(u=a/2\); no reduced Runge–Kutta
order claim or higher headed advance is needed.
This contradicts the singleton replay.

Each effective clock has nonzero local \(U_r\).
Because \(\dim U_r=2\) and all physical classes are
literal, there is precisely one same-class duplicate
at each of these two different clocks, and no others.
The actual \(d\) is not clock-local by the singleton
theorem, hence its two local parts are both nonzero.
The true \(bH_{\rm mask}\in\mathbb R d\) is clock-local
and is therefore zero. The duplicate at the off-grid
clock must consequently belong to one of the two
opposite amplitude classes, rather than a coincident
pure mask; the other amplitude class is a singleton
of ordinary weight zero. No individual sign at the
fixed duplicate is imposed.

## 4. Exact verification

```sh
bash replay.sh
lean -j1 M5OffGridFixedPair.lean
sha256sum -c SHA256SUMS
```

The direct pin is the terminal-repeat packet;
its replay in turn reads and verifies the frozen
singleton arithmetic dependency. The new certificate
uses the same split places 202751 and 202987, each
with 720 orders times 15 fixed-clock pairs.
It replays the two square and affine regimes,
both monic divisions (checked remainder zero),
the nonzero quotients and the fixed \((4,1)\)
resultant family. Integer Bareiss and modular
arithmetic are independent of the optional
FLINT computations. Only fixed root labels and
coefficients obtained by a unit 14-by-14 solve
are specialized. The arbitrary real head clock and
the formal pencil parameter are not reduced.
The Lean module checks the generic affine factor
trigger and homogenized evaluation identities, not
a complete native proof of the classes or census.
