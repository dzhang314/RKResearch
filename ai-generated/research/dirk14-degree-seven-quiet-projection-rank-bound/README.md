# Five literal quiet copies force a projected high rank of at least dim F7−3

This is a purely causal rank bound on the old block, with **no prescribed arrangement of the dirty rows**. In the real degree-seven eleven-old setup with five distinct literal quiet copies it rules out projected rank one at through-seven deviation rank five. Combined with the [true clock saturation obstruction](../dirk14-degree-seven-dirty-clock-saturation-cap/README.md), it closes the saturated five-mark frame independently of any inherited two-read rank hypothesis. No width-twenty nonexistence theorem outside the fold is claimed.

## Hypotheses and actual vector spaces

Let $A_o$ be the lower triangular real old matrix on eleven chronological rows. Let $D$ be the actual degree-seven decoder which reproduces all scalar polynomials through degree seven and whose kernel is the three-dimensional true deviation space $F_6$. Let $F_7\supset F_6$ be the through-seven deviation space of dimension $d$ (not fixed in the proof).

At the five quiet copies, require the same complete literal evaluation and corrected action identities as in the degree-seven fold. In particular every $u\in F_7$ vanishes on these quiet coordinates, and every $v=\operatorname{ev}P+n$, $P\in P_5,n\in F_6$, has
\[
           v_i=P(c_i),\qquad (A_o v)_i=J_cP(c_i)
\]
at every quiet copy. These follow from the actual decoder reproducing $P$, killing $F_6$, and its two genuine top correction functionals vanishing on $P_5$. The theorem does not replace literal evaluation by a weighted mean at a repeated site. The five clocks are distinct and refer to their **physical chronological** rows.

Write
\[
 \rho_6=A_o c^6-c^7/7,\qquad S=F_7+\mathbb R\rho_6+A_oF_7,
 \qquad r=\dim\operatorname{pr}_{\rm quiet}S.
\]
Let $L=\operatorname{ev}P_5+F_6$ (dimension nine) and
\[
 U_0=\{u=e+\gamma c^6:e\in F_7,\
            (A_o u)_i=\gamma c_i^7/7\text{ at every quiet }i\}.
\]
The coefficient $\gamma$ is unique since at least one of the distinct quiet clocks is nonzero and $F_7$ vanishes there. The map on $F_7+\mathbb R c^6$ sending $u$ to these projected output discrepancies has image exactly $\operatorname{pr}_{\rm quiet}S$. Hence $\dim U_0=d+1-r$. Also $F_6\subseteq U_0$ by the literal zero action on pure nuisance inputs.

## The intersection is exactly F6

Take a common vector $v=P+n=e+\gamma c^6$ from $L\cap U_0$, writing polynomials for their evaluations. At each quiet coordinate the same actual input equals both $P(c_i)$ and $\gamma c_i^6$. Its same actual output equals both $J_cP(c_i)$ and $\gamma c_i^7/7$. Therefore
\[
                     F(c)=J_cP(c)-\gamma c^7/7
\]
has value and derivative zero at four distinct quiet clocks. It has degree at most seven and so is identically zero. Its leading degree-seven coefficient gives $\gamma=0$, and differentiation then gives $P=0$. Thus the common vector lies in $F_6$, proving the intersection equality. This did not assume any low feature pivot on a chronological prefix.

## The last literal quiet coordinate is missing

Let $e_*$ be the physical unit vector at the fifth quiet copy in chronological order. Suppose $e_*=P+n+u$ with $P+n\in L$ and $u=e+\gamma c^6\in U_0$. At the earlier four quiet rows, the actual $e_*$ input and the actual $(A_o e_*)$ output are both zero, the latter by lower triangularity. The two literal identities therefore make $J_cP+\gamma c^7/7$ and its derivative vanish there. The same degree-seven argument gives $\gamma=0,P=0$. Then $e_*\in F_7$, impossible because $F_7$ vanishes at the fifth literal quiet coordinate. This argument uses the last *physical* coordinate, not any comparison of the numerical clock values.

Thus $\dim(L+U_0)\le10$. The exact dimension formula yields
\[
                  9+(d+1-r)-3\le10,\qquad r\ge d-3 .
\]
In particular neither one nor two earlier dirty replacements can drop true $r$ below two if $d=5$. A local rank-one read prefix with fewer than five final measured copies would not contradict this theorem.

## Consequence for the saturated five-mark fold

When $d=5$ and $F_7+cF_7=V_d$ (all six old dirty coordinate directions), the actual clock-pad proof gives the full $B P_2$ inside $Z_8$. The combined old density rank from the intrinsic action and those clock tests is
\[
                  \dim(S+V_d)-3=3+r\ge5 .
\]
Indeed $V_d$ has dimension six, its projection to the quiet coordinates is zero, and $\ker D=F_6$ lies in $V_d$. All decoded polynomials vanish at the literal old zero row, so taking derivatives does not lower the rank. Any real five-dimensional $W_8$ on the nine distinct live new coordinates would instead require rank at most four from its at least three independent old scalar input relations. Thus the saturated case cannot complete.

The bound makes $d=4$ materially different: it requires only $r\ge1$. In the narrower monogenic case $F_7=hP_3$, the first clock growth $F_7+cF_7=hP_4$ can add at most one raw direction. Also $A_oF_6\subseteq F_7$ by the original unary difference of a low tree and its same-grade scalar bush. Consequently $S$ has dimension at most six and $S+(F_7+cF_7)$ dimension at most seven, so the same old projected-rank test need not exceed four. This is only a rank budget, not a claim of actual $d=4$ realizability.

## Replay

With Python and SymPy:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

The short exact check instantiates the degree and dimension arguments. The general result is the literal arbitrary-vector proof above; it does not rely on numerical stage sampling.
