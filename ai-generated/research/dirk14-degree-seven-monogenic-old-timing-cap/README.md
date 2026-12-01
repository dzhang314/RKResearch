# Complete monogenic four-direction timing cap for the degree-seven old bank

This is an old architecture result, not a general DIRK14 lower
bound. Suppose a literal real causal old block starts at clock zero,
with actual original ranks $\dim F_6=3,\dim F_7=4$ and at least
one literal proper quiet stage through size seven. Its physical
feature rows on $P_7+F_6$ are independent. Let $h=Ac^2-c^3/3$,
and assume **at least four distinct numerical live $h$ labels**.
Then the old bank is impossible. This timing proof uses only
local branches of earlier chronological certificates, not their
weight/overlap assumptions or any global signed quadrature.

The original clock pads give $F_6=hP_2$, $F_7=hP_3$.
Moreover $F_5=hP_1$ and $C(2)$ by the
[actual grade proof](../dirk14-degree-seven-frozen-six-rank-four-cap/README.md).
The genuine scalar and marked laws are
$Ac^j=c^{j+1}/(j+1)+hT_j(c)$ for $0\le j\le5$ and
$A(c^jh)=hR_j(c)$ for $0\le j\le2$,
with $\deg T_j\le j-2$ for $j\ge2$ and
$\deg R_j\le j+1$. All powers and marks here are actual
physical stage vectors. The actual paired-size-three product
also gives $h^2\in F_7$, so on every live label the true
height equals one fixed cubic. In particular two live
stages at the same clock have identical feature rows.

The initial origin is a zero row and height zero.
There is at most one live origin return: any further
origin repeats duplicate either its live height or the
initial zero height. It needs at least two prior proper
donors, since $Ac=0$ at a zero clock kills the lone
nonzero donor when there is only one. Until the first
proper quiet row or origin return, all proper labels are
live and distinct. A pure proper stage with at most
three preceding live donors at distinct labels would
kill all their taps by the three original $h$ moments.
Only initial origin and self remain, and the true
$C(2)$ then forces a trapezoid with nonzero height.
Thus the only cases left are the following.

## Four separated dirty donors or a later special row

If the first proper quiet is immediately after four
live proper donors, its full timing is the
[separated first-quiet dispatch](../dirk14-degree-seven-separated-first-quiet-cap/README.md).
Its only nonmonomial sixth is the already excluded moving
first-quiet family; no seventh can follow. At least seven
rows are required here since reproduction of $P_7$
needs eight numerical labels.

If no special row arrives until there are five proper
separated dirty clocks, the actual
[fifth-separated determinant](../dirk14-eight-old-diffuse-d2-separated-five-cap/README.md)
rules out its nonmonomial branch. Only the local
determinant part is used, including its original
fourth liveness and polar guards. In its $k=0$
branch the first three proper heights follow one
monomial $\lambda c^m$, $1\le m\le3$. The first
two marked identities at those three enforce the same
monomial at the fourth, since a first nonzero departure
would require two different self taps $x/(m+1)$ and
$x/(m+2)$. At the four live labels now calibrate
$R_1,R_2$ with the actual polynomial identities obtained
by applying the original scalar rules to
$c^j h=\lambda c^{m+j}$, $j=1,2$. They forbid any
future nonzero-clock departure by $x/(m+2)$ versus
$x/(m+3)$; a live origin return cannot interfere because
$ch,c^2h$ kill it. Thus there is no proper quiet,
without using the earlier continuous moment obstruction.

## Live origin return before the first proper quiet

* **After two proper clocks:** the first pattern is
  $(0,1,r,0)$ after scaling its first proper clock.
  The fifth cannot be an origin repeat, a live alias, or
  a proper quiet killing its three prior dirty donor taps.
  The local
  [earliest-return prefix and separated sixth cap](../dirk14-eight-old-diffuse-d2-origin-return-cap/README.md)
  therefore supplies its actual fifth clock $z$ and height,
  including both polar embeddings, and excludes a
  numerically separated sixth. Its proof through this
  point uses exactly the nine actual reads above and no
  late equation. The remaining sixth could only be a
  quiet copy of $1,r,z$; that additional case is checked
  explicitly below.
* **After three proper clocks:** the local
  [origin transfer](../dirk14-eight-old-diffuse-d2-three-before-return-cap/README.md)
  forces the first three heights to be monomial and
  $R_1,R_2$ to be the corresponding exact polynomial
  actions, including the true returned origin contact.
  Use its same future proper-clock propagation, but
  here simply contradict the required proper quiet stage,
  not an output-weight condition.
* **After four proper clocks:** use the local
  [after-four origin transfer](../dirk14-eight-old-diffuse-d2-four-before-return-cap/README.md).
  Its two quotient ranks and original first-three scalar
  actions exclude the nonmonomial shapes, and its final
  two scalar hull coefficients exclude monomial exponent
  four. Lower exponents again propagate on proper clocks
  by the original $R_1,R_2$ law, incompatible with a quiet.
* **After at least five:** already excluded by the
  preceding separated-clock/monomial argument.

The local origin caps were originally motivated by a different
reverse block. All transferred parts use only the actual
nine scalar/marked read laws, physical causality and distinct
liveness here; none uses the former restored mask, off-pool
support, or ordinary quadrature.

## Exact original repeated sixth after the earliest origin return

The local cap gives
\[
 D=r^2-4r+1,\quad E=5r^2-14r+5,\quad U=r^2-3r+1,\quad
 z=-r(r+1)/D,\quad
 h_r=-r^2(r-2)/[6(2r-1)],\quad
 h_z=-r^2(r-2)(r+1)E/(6D^3).
\]
The prior original checks include the polar $U=0$.
A sixth proper quiet at an existing label $q$ must
integrate both $C=t(t-1)(t-r)(t-z)$ and $t C$ exactly.
They vanish on every physical donor, including both
origins and the new self. The replay proves the numerator
gcd of their primitives at $1,r,z$ is respectively
$1$, $r^4$, and $r^4(r+1)^3U$.
Thus $q=z$ with $U=0$ is the only remaining guard branch.

Let $P\in P_3$ interpolate the earlier true $c^2h$
values on $0,1,r,z$. Both original origin coordinates
agree on this input because it is zero there, even at
the dirty return. The actual input $(c-z)c^2h$ is also
zero at the proposed self. It therefore matches
$(t-z)P$ on every physical donor, a scalar polynomial
of degree at most four. Actual quiet scalar action
and the zero original marked action require
$J((t-z)P)(z)=0$. Its exact reduction at $U=0$ is
$35r/72-5/24$, nonzero at both real roots. Every
denominator used here is a unit on those embeddings.
This closes the final proper repeat, independently
of the earlier cap's hypothesis of a separated sixth.

## Replay

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The new algebraic check is standalone Python and SymPy.
The linked proofs supply the separate local prefix transfers.
