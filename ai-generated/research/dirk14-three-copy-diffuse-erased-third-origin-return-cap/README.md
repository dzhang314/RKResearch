# An erased third proper row cannot use the sole origin return

In the real restored eight-old, twelve-new degree-five three-copy
DIRK14 fold, assume all new labels are off the three old weighted
copies and the only repeated new numerical label is the origin.
If the third proper row is erased, the complete fold cannot have
order fourteen. The assertion does not concern two repeated labels,
more origin copies, or a different old decoder. It does not change
the unrestricted real bound.

## Original flag and the remaining placements

Use the preanchor rank and the two-origin read laws in
[the earlier origin proof](../dirk14-three-copy-diffuse-origin-return-after-two-cap/README.md).
The first proper live row at normalized clock \(1\) gives a
nonzero \(G\)-pool on a singleton. Consequently the degree-seven
marked moment law forces at least nine nonzero numerical pools and
the actual reverse flag is diffuse. In particular the first eleven
physical rows have no joint erasure \((w,G)=(0,0)\), and the two
physical origin rows are not proportional in their \((w,G)\) reads.
The first origin has \(G=0\), so the returning origin has \(G\ne0\)
independently of its scalar weight. The first two proper rows are
live by the original first-two scalar read argument (an origin copy
does not change any nonconstant scalar input).

A return before the third proper row is already excluded by that
earlier two-origin proof. Otherwise the first four physical labels
are \(0,1,r,u\), with the third proper \(u\) erased. The earlier
[third-erased original-read calculation](../dirk14-three-copy-diffuse-erased-third-sixth-cap/README.md)
up to this point is literally the same: it uses only the rows
\(0,1,r,u\), not a prohibition on later repeats. In particular
\(r\ne1/2\) and the actual affine \(d_3\) has
\[
 d_3(u)=1+r,\qquad
 d_3(Y)=\frac32+\frac{(2r-1)(Y-1)}{2(u-1)}.
\]

## Immediate return, and the next distinct row

If the next row is the returning origin, the scalar column
\(w\,Y(Y-1)(Y-r)\) vanishes on every available physical donor.
It also vanishes on the erasure at \(u\) and on the origin self
irrespective of its weight. Its primitive at the returning origin
is zero. The original scalar law and the live returning \(G\)
therefore require \(d_3(0)=1+r\). Since \(u\ne0\) and the
slope displayed above is nonzero, this is impossible.

Otherwise the next row is the fourth proper, at \(v\), still
with the original origin the only origin donor. The exact
third-erased calculation thus applies to its fourth-row
equations, including their actual scalar pole. It gives a live
fourth weight and mark, \(A_r=r^2-4r+1\ne0\),
\(r+1\ne0\), one separated \(v=-r(r+1)/A_r\), and all the other
denominator guards of the cited next-row determinant.

If the sixth physical row is proper, its numerical label must
be fresh. The third-erased determinant already excludes it.
If it is the returning origin, use the same two scalar/marked
comparisons, **without deleting either physical origin row**:
\[
 w_zJ_1(z)+G_zT_1(z)=0,\qquad
 w_zJ_2(z)-G_zL(z)=0.
\]
Here \(F=Y(Y-1)(Y-r)(Y-v)\) and \(p_*\) interpolates
\((Y-u)G/w\) on the four earlier live labels \(0,1,r,v\);
in particular \(F(0)=p_*(0)=0\). The first input
\(w(Y-z)F\) is zero on the actual available donors. The second
input \(w(Y-z)p_*\) equals the actual
\((Y-z)(Y-u)G\), including the erased \(u\) and the second
origin self. This last equality uses the zero factor \(Y-z\),
not any matching of origin heights.

Both \(J_i(z)=J((Y-z)q_i)(z)\), with \(q_i=F,p_*\), are
divisible by \(z^3\), since \(q_i(0)=0\). At an actual
return \(z=0\), the two original laws and \(G_z\ne0\) force
\(T_1(0)=L(0)=0\). This would make \(J_1L+J_2T_1\) divisible
by \(z^4\). But its exact coefficient at degree three is
\[
 \frac{-u r^4(r+1)^3}{60(2r-1)(r-2)A_r K_r}\ne0,\qquad
 K_r=5r^2-14r+5 .
\]
This is the coefficient from the original third-erased determinant
and every factor is already guarded. The sixth row is impossible
in either placement. If a return is postponed beyond that row, the
same impossible fresh sixth must have preceded it.

## Exact replay

The original third-erased algebra is pinned to public
`3a7b881c860270b75497655e4525d91405d9a48c`;
the original two-origin flag and early timing proof are pinned
to `4f7c2e509011de35c6db513428e198f5995c5334`.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -

The transfer only uses original physical inputs and the exact
first nonzero coefficient. It makes no claim about transporting
all rooted trees through a same-clock change of basis.
