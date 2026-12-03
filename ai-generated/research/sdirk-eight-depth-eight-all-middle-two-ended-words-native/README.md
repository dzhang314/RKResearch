# Depth eight: four paid two-ended words on every attainable middle placement

Let \(K\) be any characteristic-zero field. Suppose the original tableau \((A,b)\) has ordinary rooted-tree order at least eight, width at most ten, and is lower triangular with common diagonal \(g\ne0\). Assume no nine-edge nonzero strict walk ends at an individually nonzero weight. The [native depth floor](../sdirk-eight-depth-seven-closed-eight-original-edges-native/README.md) supplies an actual eight-edge walk; the width must be ten. This packet proves a **necessary** system on this exact-depth-eight branch. It does not exclude any middle layout or handle the nine-edge branch.

## The actual theorem

Choose one full increasing physical spine \(i_0,\ldots,i_8\) ending at \(b_{i_8}\ne0\). For the unique extra original row, write \(a\) for its true maximum incoming height and \(r\) for its true maximum outgoing height to any nonzero weight. An assigned height \(m\) is possible exactly when \(a\le m\le8-r\). The [two-sided height restriction](../sdirk-eight-depth-eight-no-true-reverse-second-native/README.md) allows silent interior rows and does not assert every row is on a longest walk.

Put \(c=A\mathbf1,\ C=\operatorname{diag}(c),\ N=A-gI\), and use the two original shifts \(t=c_{i_1}-g,\ u=1-g-c_{i_7}\). For **each** possible \(m\in\{3,4,5\}\), \(t,u,b_{i_7}\) are nonzero, \(c_{i_2}-g=2t\), and \(1-g-c_{i_6}=2u\). All of the following four scalar equations hold with those same parameters; retiming the extra stage never changes the spine or its clocks.

Write
\[
s(t)=g^2(3t-2g),\qquad e(t)=4tg^2-(g^2+2gt-t^2)(2g-t).
\]
Use the original column and signed output row (here \(b\) is a column):
\[
U=s(t)(C-(g+t)I)N\mathbf1-e(t)N^2\mathbf1 ,
\qquad W=-s(u)b^\top N(C-(1-g-u)I)-e(u)b^\top N^2 .
\]
In a cover realizing \(m\), \(U\) vanishes below height 3 and \(W\) vanishes above height 5. For height \(j=3,4,5\) choose \(O_j=N\), or \(O_j=C-c_{i_j}I\) if \(j\ne m\). Then
\[
W O_5O_4O_3U=0 .
\]
There are four choices for each \(m\). Each hop traverses at least one level, even across skips; a mark vanishes on the sole active row of that level. Thus the column on reaching the row has minimum height six. In particular, one does not treat the off-spine row as though it belonged to a full path. If there is no possible middle placement then \((a,r)\) is \((1,6),(1,7),(6,1)\), or \((7,1)\); these four terminal alternatives are not excluded here.

The result is an actual scalar order condition, not just a support identity. The opening two operations, each of the three middle operations, and the closing two operations all fit in the rooted order budget \(1+2+3+2=8\). The four literal endpoint expansions are read by \(\mathrm{model}\) from \(\mathrm{HasOrder}\), with a minus sign on the reflected output clock and both chronological orderings preserved. No coefficient is inverted: in particular there is no normalization by an eight-hop moment, a delayed norm, either acceleration coefficient or an interior output weight. \(\mathrm{Frame.every\_middle}\) gives the simultaneous conditional read for *every* original physical frame; \(\mathrm{two\_ended\_middle\_or\_terminal}\) starts from the tableau hypotheses alone and constructs such a frame.

## Exact comparison and replay

Set \(t=gx,\ u=gy\) only for comparison with the [earlier coefficient proof](../sdirk-eight-depth-eight-two-ended-accelerated-quadratics/README.md). The new raw input column represents \(g^3P_x\); the signed row represents \(g^3P_y(1-z)\), where
\[
P_x(z)=\tfrac12(x-1)^2(x-2)z^2-gx(2x-1)(x-2)z+g^2x^2(x-1).
\]
The independent script evaluates the paid rooted-word recurrence and the reflected monomial integral separately, including the factor \(g^6\). In three middle slots their coefficients in the basis \((N,C,I)\) are polynomials in \(g,x,y\) of separate degrees at most \((13,3,3)\): each end has an overall \(g^3\), its remaining two slots contribute at most two further powers of \(g\), and every middle hop contributes at most one more. At either end the cubic shift coefficient and the product of the linear slope with its centered clock have ratio degree at most three. Thus the full \(14\times4\times4\) grid proves all 27 exact tensor entries equal, including the zero-\(g\) specialization as an arithmetic control only. Centered marks follow by multilinearity; this test neither assumes nor proves existence of a tableau.

From this directory in a canonical checkout:
~~~sh
sha256sum -c SHA256SUMS
sha256sum -c SOURCE-SHA256SUMS
python3 -Bu direct.py | cmp - direct-exact.txt
python3 -Bu replay.py plan --repo "$REPO" | cmp - closure.txt
python3 -Bu replay.py run --repo "$REPO" --lean "$LEAN436" \
  --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output >actual.txt
cmp actual.txt native-exact.txt
~~~
The closure has 969 source modules. Relative to the preceding reverse-height replay, 958 source hashes coincide, ten new proof files and the separate thirteen-theorem consumer do not. All new sources were checked serially under 30 seconds each, with no new warning; the output includes the pinned historical GradedProducts warning and inherited tactic suggestion. The imported theorems use only the usual standard axioms.
