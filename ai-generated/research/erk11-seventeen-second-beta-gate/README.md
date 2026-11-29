# The six positive third-Beta prefixes cannot be followed by even one arbitrary second-Beta stage

Keep any of the [six certified fourteen-stage prefixes](../erk11-seventeen-third-beta-gate/README.md). No arbitrary strictly explicit fifteenth row, with completely arbitrary output weights on *all* fifteen physical stages, provides the second Beta functional $\ell_2$ through size nine. Thus none of these literal positive intermediate branches can be the first fourteen rows of an ordinary 17-stage order-eleven method: its genuine $bA^2$ would supply precisely such a row. The argument does not exclude changing an earlier row, and does not assume that the new stage is locally accurate or that a prescribed output relation $r_2A=r_3$ holds. It is an exact obstruction, not a failed fit.

Let $x$ be the new clock. For $n=2,3,4,5$ use the actual formal-zero derivative vector $d_n=nA c^{n-1}-c^n$ (one unary extension of a bush, minus a bush), with pointwise powers. Multiplication by $c^k$ adds $k$ root leaves. Thus a second-Beta row $r_2$ through size nine annihilates $c^k d_n$ for $k\le8-n$. On the fourteen known coordinates the nonzero supports of $d_2,d_3,d_4$ are respectively $\{2\},\{2,3\},\{2,3,4,5,6\}$, with individual entries nonzero on every sextic branch.

It follows that any old stage $j=2,\ldots,6$ with $c_j\ne x$ must have $r_{2,j}=0$. At $n=2$ the constant and first moment separate the second stage and the new site if their labels differ. At $n=3$ the old uneliminated non-$x$ support consists at most of stage three, so it is separated in the same way. At $n=4$ the remaining non-$x$ support comprises at most three distinct labels at stages four through six; interpolate among them and $x$ using the available degrees zero to four. The five dirty old labels are distinct. This argument permits any coincident old weight at the new label to remain nonzero.

The other old stages group into eight scalar sites
\[
 C_*=(c_1,c_7,c_8,c_9=c_{10},c_{11},c_{12},c_{13},c_{14}=1).
\]
All eight sites are distinct on each branch. Let $W_j^3$ be the third-Beta net weight from the certified precursor at this old label; it gives an exact degree-seven scalar rule, and that precursor has zero weights on stages two through six. Define $q_j=\ell_2(l_j)$ with $l_j$ the degree-seven Lagrange cardinal for the eight fixed sites (these are not proposed weights for size nine). Apply scalar second-Beta exactness to $(X-x)l_j(X)$, of degree eight, and use $\ell_2((X-x)l_j)=(1-x)q_j-3\ell_3(l_j)$. Then
\[
   W_j^2(c_j-x)=(1-x)q_j-3W_j^3 .
\]
This needs no division by $x-c_j$: the new row and every residual coincident dirty weight disappear automatically. It still holds when $x$ is any fixed site, including a repeated label. In particular $x=1$ is impossible by the equation at $j=14$, where $W^3_{14}\ne0$.

Now $d_5$ is zero on the new precursor rows 12,13,14, and at the origin. From $r_2(c-x)c^k d_5=0$ for $k=0,1,2$ only four distinct old groups $c_7,c_8,c_9=c_{10},c_{11}$ remain. The new and coincident dirty labels drop out as above. The known $r_3 c^k d_5=0$ for the same three powers gives a second vector in the one-dimensional kernel of that same $3\times4$ Vandermonde matrix. This third-Beta vector has nonzero entries at singleton groups 7 and 8 since both $r_{3,j}$ and $d_{5,j}$ are nonzero there. Comparing the two kernel vectors, with no division by a possibly zero unknown mass, forces
\[
       W_7^2(c_7-x) W_8^3=W_8^2(c_8-x) W_7^3 .
\]
Substitute the scalar-cardinal identity and cancel $1-x\ne0$. It demands $q_7 W_8^3-q_8 W_7^3=0$. The companion checks that this element is **a unit modulo the whole sextic**. Hence none of the six genuine real branches, nor any of the clock collision alternatives, can satisfy the second-Beta extension.

Run `python3 -B obstruction.py` (optionally with the repository's research-directory path first) and `sha256sum -c manifest.sha256`. The exact check uses the recorded physical literal, its sextic algebra, and exact extended Euclidean arithmetic. It is not a Lean theorem.
