# An adjacent twin cannot occupy the last two early clean slots

**Result.** In the maximal all-live rank-two nonhalf \(N=10\)
chart with seven physical clean rows, exactly six distinct active
clean labels, and \(c_{11}=c_{12}\), it is impossible that
rows 10 and 11 are both clean at the same clock.
This is a characteristic-zero proof after the inherited
hypotheses, and does not assert a bound beyond 17–18.
It does not exclude a nonadjacent repeat. The
[repeated late-label proof](../erk11-repeated-eleventh-clean/README.md)
already rules out repeats at \(\theta=c_{13}\) or 1 in row 11,
so the repeated early clock here is distinct from those two.

Let \(v=c_{10}=c_{11}=c_{12}\), and let \(R_1\) be the
slotwise representative of the grade-six \(W_1=Y^2(Y-y)^2\)
read from the [eleventh-row law](../erk11-nonhalf-eleventh-endpoint-law/README.md).
The exact last-column edge formula there is multiplied:
\[
 b_{11}W_1(v) A_{11,10}=R_1(10)(v-c_{10}).
\]
Its derivation does not divide by \(v-c_{10}\), so it applies
to this actual zero difference. The left scalar coefficient
is nonzero by the clean clock guards and \(b_{11}\ne0\);
hence \(A_{11,10}=0\).

On the full numerical \(E_5\) restriction to rows 1–11
choose a literal prefix lift \((V,P)\) with only two possibly
nonzero prefix coordinates, \(V_{10}=1\) and
\(V_{11}=-b_{10}/b_{11}\).
The six earlier distinct carrier zeros and degree-at-most-five
carrier trace force \(V\) to vanish on every carrier.
Its only possible further support is at the physical clean
rows 13 and 17. Strictness gives \(AV=0\) on rows 1–10, and
the edge just proved zero gives \(AV=0\) on row 11 as well.

The paid \(W_1\) read of \(AV\) gives \(\int P J_1=0\) with
\(J_1=\int_X^1 W_1\). Also the actual pairing with \(J_1(C)\)
costs at most ten. Because the weighted values at the two
twins cancel at their common scalar clock and \(J_1(1)=0\),
only physical row 13 can contribute. Since
\(b_{13}J_1(\theta)=b_{13}y^5/30\ne0\), it follows \(V_{13}=0\).
The scalar degree-five moments of \(P\) now see only the
terminal value \(b_{17}V_{17}\).
By the endpoint reproducing argument of the preceding
repeat packet, \(P=b_{17}V_{17}K_5(1,X)\), and
\(P(0)=V_1=0,\ K_5(1,0)=-6\) force \(P=0,V_{17}=0\).
Thus this is an actual grade-five pure vector supported
on the two early twins only.

Its paid pure square and the early linear cancellation
give \(V_{11}=1,\ b_{11}=-b_{10}\), exactly as in the
earlier pure-pair proof. In particular
\(F_5=\delta K[X]_{\le3}\oplus K V\), by the known
dimension five and the independent nonzero clean direction.
Every polynomial model has the same read at the two equal
clocks, and their pure reads also agree: the four
carrier-only directions are zero at both and \(V\) equals
1 at both. Therefore **every actual grade-five stage vector**
has equal values at rows 10 and 11.
This contradicts the literal \(E_5\) prefix rank eleven.

No algebraic root search is needed.
The only scalar gates used in addition to the endpoint
row identity are the endpoint reproducing constant and
the paid square-to-linear-weight cancellation from
the preceding packet, already replayed there.
