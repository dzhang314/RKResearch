# Three live offseed clocks rule out small pooled rank in the fixed-grid sixteen-site chart

Consider the real width-26 maximal-midpoint chart, \(f_8=11\), with eight numerical labels on sixteen actual quadratic seed sites. Use the [sixteen-site census](../erk16-width26-eight-label-sixteen-sites-census/README.md) and suppose its invariant pure carrier \(G\) has rank nine and \(f_7=8\); thus \(f_5=5,f_6=6\), and the ordinary quadrature is exactly the nine Lobatto nodes, with one living source per clock. Write \(r\) for the number of seed fibres with nonzero pooled ordinary weight. Then \(r\ge3\), and if the literal origin is in a living seed fibre, \(r\ge4\).

More generally, before the third positive individually live offseed clock, if it precedes the literal terminal, at least three distinct positive living seed clocks have already opened. The proof does not assume any ordering of the Lobatto node values in physical time.

## 1. The actual projected rank is only two

The census gives the exact actual pure space
\[
              F_8=G+\operatorname{span}(\mathbf w,C\mathbf w)
\]
with \(\mathbf w\in F_7\), for the new seventh-grade seed direction. At every individually live offseed row \(F_8\) vanishes: \(G\) uses only offseed silent axes and seed pair indicators, while \(\mathbf w,C\mathbf w\) vanish on the live offseed rows by the actual grade-seven pairing with their original axes in \(E_8\). Thus the ordinary scalar primitive equations of input degree at most seven are exact on those offseed rows.

Let \(W_7\subset G\cap F_7\) be the rank-seven actual marked space. Then \(A W_7\subseteq F_8\). Projecting onto the live offseed rows kills \(A W_7\), so the image of \(A G\) on these rows has rank at most \(\dim G-\dim W_7=2\).

## 2. Three chronological primitive outputs produce three independent values

Suppose \(x_1,x_2,x_3\) are the first three distinct positive live offseed labels, in original physical order, before the literal terminal. Let \(T\) be the set of positive living seed labels which have already appeared before \(x_3\). If \(|T|\le2\), let \(H\) be the hull of \(0,x_1,x_2\) and \(T\). When \(0\) is itself a living seed label it is covered by the same single root. Its degree is at most five.

For an arbitrary polynomial \(P(X)=H(X)Q(X)\) with \(\deg Q\le2\), every input at a living seed site or live offseed site before any of the three chosen rows vanishes. Earlier positive living seed labels belong to \(T\); earlier positive live offseed labels are \(x_1,x_2\) only, if already seen. All retained zero-clock inputs are killed by \(X\). The remaining earlier scalar inputs are supported on pooled-dead seed pairs (with an equal value at both original sites of any pair) and silent offseed axes. Those are a single actual vector of \(G\) for the input \(P\), by the two constructions of \(G\) in the census. Strictness means unrestricted future scalar values do not matter. Since \(F_8\) vanishes at the three output rows, the exact primitive values there are a projection of \(A G\) and therefore form a space of rank at most two.

The attached exact calculation gives a contradiction: on the fixed seven positive proper Lobatto labels, for every choice of such \(T\) and the three disjoint output labels, with any of the three as the latest physical label, the three-by-three matrix
\[
              \left( I_{x_i}(X^j H(X))\right)_
                                        {\substack{i=1,2,3\\j=0,1,2}}
\]
is nonsingular. The exact replay uses disjoint rational sign-change brackets for the positive roots of \(715u^6-1001u^4+385u^2-35\), and outward dyadic interval arithmetic for the matrix; no ordering or approximate value of a coefficient is assumed. It checks all \(105+525+1050+630\) cases, including the case displayed as three living seed labels with one of them zero. Thus at least three positive living seed labels must have opened before the third positive live offseed row.

Finally, if \(r\le2\), or \(r=3\) and the origin is a living seed, there are at most two positive living seed labels available at all. There are sufficiently many live offseed sources (\(h=9-r\)) that the first three positive such labels exist and precede the literal terminal. This contradicts the result just proved. The conclusion excludes those fixed-grid charts only; it does not assume a fixed grid when \(f_7=7\) or \(\dim G=8\).
