# The unique rank-two old truthful horizon finishes at physical row five

Keep any real strictly explicit six-row old primitive with a
true cubic decoder on all original old words through length three.
Assume the actual fourth-word excess \(V\) has rank two.
The previous exact results give a unique nonzero **clock-supported**
truthful fourth horizon \(\ell_r={\rm ev}_rD_R\), which need not be
an individual raw row. We now prove:

1. Its final actual nonzero support is **physical row five**,
   one-based. This is true before any row change.
2. The immediately preceding physical row four has that same actual
   clock \(r\).
3. A strictly causal same-clock row change can make the truthful
   datum itself literal at row five, without changing any actual
   decoded old word, old clock, or \(V\).

This is an unrestricted old rank-two theorem, not an ordinary
ERK12 bound. The two-dimensional old fourth rank is a premise;
rank three is not treated here.

## Physical location, independent \(d,Cd\)

Use the full actual cubic old frame and the
[repeated-clock theorem](../erk-cubic-old-rank-two-necessary-repeat/README.md).
In this case a repeated nonzero clock has precisely two physical
copies and immediately gives a supported truthful fourth
evaluation by eliminating its two distinct \(d\)-values.
Such a supported observation has a true nonzero fourfold
chain \(r^4/24\); its last support is at least row five.
The same-chain argument delays any **clean** nonzero row too,
using the true quadratic ratios for \(Lc^3-c^4/4\) and \(L(Cd)\).
Thus before row five every nonzero row is dirty, and no nonzero
label repeats.

The actual prefix determinant of the previous repeated-clock
theorem applies to a proposed row-five clock that is new
and nonzero, even if this proposed row were clean. In the
regular nonzero-label predecessor case it is nonzero; if
row five were instead a dirty zero, its two actual affine
coefficients vanish at zero and contradict the known exact
order-two vanishing of that determinant. The earlier single
dirty-zero possibilities are the same branches checked
in that theorem. In the \(j=0\) or \(b^2-b-2j=0\)
branches the true \(Cd\) propagation forces the same
pure polynomial on **every** subsequent nonzero row,
including any proposed repeat at row six; thus a later
repeat cannot cure the earlier contradiction.
If the earlier dirty zero is in raw three, the nonzero
new-clock determinant again applies at raw five, and a
second extra zero would lose the full actual low frame.
Consequently row five must repeat a nonzero clock.
It already produces the true supported horizon, and at
most two physical copies at that label show that no later
row can belong to its support.

## Physical location, dependent \(d,Cd\)

Write \(a\) for the only dirty label. The same theorem
proves that all true local data at a different label depend
only on \(1,f\), so a repeat there gives a supported true
fourth horizon and there are at most two copies. At \(a\),
three physical copies also give a supported fourth
evaluation, because their local \(1,d,f\) frame is full;
there can be at most three. Neither a non-\(a\) repeat
nor a third \(a\) can therefore occur by row four, from
the true fourfold chain.

If the second \(a\) is in raw three or four, the first
other nonzero clock \(b\) has the actual lower
relations of the
[dirty-repeat chronology proof](../erk-cubic-old-rank-two-truthful-horizon/README.md).
That proof's next row-five determinant excludes a new
nonzero clock at row five, and the actual homogeneous
minors there exclude zero. These calculations only
use existing inputs; a possible future repeat or a
future true horizon is not used in their derivations.
Thus row five either repeats \(b\) or is the third \(a\);
both already give the true horizon.

If there is no earlier second \(a\), raw three and four
are the first two distinct nonzero labels \(b,x\) after
\(a\). A clean zero there duplicates the origin by the
actual \(f\)-formula; a repeat of \(b\) there would be
a too-early supported true fourth evaluation.
The exact next new-clock/zero gates close those two
possibilities at row five, and its homogeneous
repeat-\(a\) gate is nonzero. Hence row five repeats
\(b\) or \(x\), yielding the truth. In every case
its local frame is then saturated; no future copy can
share that same label. This proves the claimed final
physical support in the dependent case as well.

## Literalization and the adjacent old clock

Use zero-based indices for the following calculation.
Let \(S\) be the identity except that row 4 is \(\ell_r\).
The coefficient of \(\ell_r\) at physical row 4 is live,
so \(S\) is lower triangular and invertible.
It commutes with \(C\), because every nonzero coordinate
of that replacement row is at the same actual clock,
and \(S\mathbf1=\mathbf1\).
It is valid with signed coefficients; this is a
change of actual old coordinates, not a change in
the scalar construction or a claim about conjugating
arbitrary nonlinear full-tableau rooted products.

Put \(L'=SLS^{-1}\), \(D'_R=D_RS^{-1}\).
Then \(L'\) is strictly lower triangular with the same
clock column \(c\). Every actual old word in the two
linear operations \(C,L'\) starting at \(\mathbf1\)
is precisely \(S\) times its original word. The decoded
old words and every excess polynomial are identical.
Now \({\rm ev}_rD'_R=e_4^\top\) is the literal row.
Its primitive \(\beta=e_4^\top L'\) is supported on the
first four physical rows and is true on all old words
through length three, i.e. is an ordinary-four output
on those four rows.

The four actual columns \(1,c,c^2,d\) are independent
on that prefix. The exact \(\beta c,\beta c^2,\beta c^3\)
moments require at least two distinct nonzero clocks,
since a single nonzero label would have to be both
\(2r/3\) and \(3r/4\).
If \(d\) were dependent on the three pure columns,
origin's zero gives \(d=c\,q(c)\) with \(q\) linear.
Then the actual \(\beta d=\beta Cd=0\) and the pure
moments give \(\int_0^r Xq(X)^2\,dX=0\).
For nonzero real \(r\), scaling to \([0,1]\) shows
this is strictly positive for nonzero \(q\), even if
\(r<0\). Thus \(d=0\), contrary to the first dirty row.

The actual genuine fourth primitive/clock moment
identity now yields \(\beta L'=\beta(r-C)\) on that
entire four-coordinate prefix: test it on the four
independent columns using
\(\int_0^r I_Yp=\int_0^r(r-Y)p\) and their original
nominal-zero reads. Both rows vanish outside that
prefix. Also
\(\beta L'^3\mathbf1=r^4/24\ne0\), forcing
\(\beta_3\ne0\) by strict chronology.
At column 3 the left side of the physical identity
is zero, so \(\beta_3(r-c_3)=0\) gives \(c_3=r\).
The same-clock row change preserved \(c\), proving
the adjacent raw-four clock statement for the original
tableau too.

## Replay

Run `SYMPY_GROUND_TYPES=flint python3 -B verify.py`
and `sha256sum -c MANIFEST.sha256`.
The verifier pins both earlier exact chronological determinant
checks and adds the symbolic same-clock transformation and
moment identities. Use `--repeat` and `--horizon`
if the prior packets are not relative siblings.
