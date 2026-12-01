# The ninth quiet row already fixes the forbidden degree-seven rank

This is a causal obstruction for the five-copy degree-seven 11+9 lane when the **first newly added** old stage is a separated fourth quiet evaluation copy. It does not assume the additional dirty row is at any particular later clock, and changing only that later row cannot help. It does not rule out placing a genuine dirty row before the fourth quiet copy, a smaller grade-eight mark space, or arbitrary real width-twenty DIRK14.

## Intrinsic degree-seven rank formula

Use the true folded setup of the [degree-seven gate](../dirk14-degree-seven-old-five-functional-gate/README.md), now with five old evaluation copies and an actual old deviation space $F_7$ of dimension five; let $F_6$ be its through-six subspace of dimension three. Suppose $D$ has kernel $F_6$, reproduces $P_7$, and is exact on the original through-six profiles. Then the old span of actual through-six inputs is $D^{-1}(P_5)=\operatorname{ev}(P_5)+F_6$: the scalar monomials are actual bushes and the deviations are differences of these and actual stage profiles. Write $\mathcal E=D(F_7)$ in reflected coordinates, the two-dimensional polynomial version of the true size-seven residual space. No common sixth root is assumed.

Define the canonical **actual** old correction references
\[
 \rho_6=A_o c^6-c^7/7,\quad K_6=D(\rho_6),\qquad
 K_7=D(A_o c^7)-J_c c^7 .
\]
In the last expression the primitive is read in reflected coordinates like the decoder. The degrees are $\deg K_6\le7$, $\deg K_7\le8$ with $[X^8]K_7=-1/8$. Both match the original correction values on all five literal old copies.

For any $v$ in $D^{-1}(P_5)$, $D(A_o v)-J_cD(v)\in\mathcal E$, because it is an actual linear combination of true through-seven unary deviations. For an arbitrary old vector, subtract its true $f_6(v)c^6+f_7(v)c^7$ to enter that subspace. Thus the literal unary remainder is
\[
 Z(Av)-N Z(v)\in \mathcal E+(k_6-K_6)f_6(v)+(k_7-K_7)f_7(v).
\]
This replaces the particular six-copy interpolants in the earlier gate. Its true weighted $D_6$, $\Delta_{6,7}$ and degree-fourteen slack calculation is unchanged: $K_7$ is the actual marker on old sites with the same leading coefficient $-1/8$, while $\deg(p K_6)\le13$ for $p\in P_6$. The exact same cancellation gives five necessary old functionals on any $p\in P_6$ weighted in $W_8$:
\[
 \int p e=0,\quad \int (Jp)e-[X^7]e\int p K_7=0\quad(e\in\mathcal E),
 \qquad \int p K_6=0 .
\]
The densities are $-e'$, $e+[X^7]e\,K_7'$, and $-K_6'$; the apparent degree-seven term cancels. They have the same rank as these old functionals by the real nondegenerate $P_6$ versus $X P_6$ pairing. All boundary evaluations at one vanish because the actual old origin is a literal zero row.

For $D(v)=e$ with $v\in F_7$, reflection gives $f_7(v)=-[X^7]e$. Differentiating the original old unary identity shows
\[
 e+[X^7]e\,K_7' \equiv -(D(A_o v))'
          \pmod{\mathcal E'+\mathbb R K_6'} .
\]
Both sides have degree at most six. The exact density rank is therefore
\[
              \dim\bigl(F_7+\mathbb R\rho_6+A_oF_7\bigr)-3 .
\]
Indeed the polynomial space before differentiating is the decoder image of the displayed real vector space, its kernel is precisely $F_6$, and differentiation is injective there because all polynomials vanish at reflected $X=1$. With nine distinct live new coordinates, actual $\dim W_8\ge5$ would require this rank to be at most four, by the original scalar-intersection dimension count.

## Literal first-ninth-row obstruction

Suppose the first eight causal old rows already contain three distinct literal quiet copies at $0,1,r$, with the origin the actual zero row. Assume the old $F_6$ nuisance columns have rank three on those eight rows; assume also that two actual vectors $d_1,d_2\in F_7$, vanishing on all literal evaluation copies, are independent modulo $F_6$ even there. These both hold for the original eight-row entrance, where $d_1=c^3h$ and $d_2=h^2$ and the five dirty coordinates carry the five independent size-seven deviations.

Let the ninth physical old row be a fourth literal evaluation copy at a clock $x$ distinct from $0,1,r$. The lower input feature square on the first nine rows, $P_5$ plus $F_6$, must be live even without assuming a particular pivot. If a relation $p+n$ with $p\in P_5,n\in F_6$ vanished on those nine source coordinates, then $p$ would vanish at the four quiet copies. Their true primitive outputs on $p+n$ give $J_c p=0$ there by causality. Thus $J_c p$ has four double roots and degree at most six, so $p=0$; the inherited rank of the nuisance coordinates forces $n=0$.

Now suppose the three actual columns $A_o d_1,A_o d_2,\rho_6$ fail to span the three reads at the old physical copies $1,r,x$. Choose a nonzero triple making $v=a d_1+b d_2+g c^6$ with actual $(A_o v)_i-g c_i^7/7=0$ at those three rows. The same is true at the old zero row. Represent the first nine coordinates of $v$ as $p+n$, $p\in P_5,n\in F_6$, by the live lower feature square. On those four quiet rows causality gives
\[
   F(c_i)=0,\quad F'(c_i)=0,\qquad
             F=J_c p-g c^7/7 .
\]
The derivative equality uses their actual input evaluations $p(c_i)=g c_i^6$ and $d_1=d_2=n=0$ there. Four double roots with $\deg F\le7$ force $F=0$. Its leading coefficient gives $g=0$ and then $p=0$, contradicting independence of $d_1,d_2$ modulo $F_6$ already on the first eight.

So the three reference actions are independent after projecting to these three **actual quiet coordinates**, while $F_7$ vanishes there and already has rank five. It follows that $\dim(F_7+\mathbb R\rho_6+A_o F_7)\ge8$, so the intrinsic rank is five. Neither any later correction nor a dirty stage after this row can repair it.

## Fixed later geometry and exceptional pivots

The replay verifies the original normalized determinant at $r=17/100$ exactly:
\[
 \frac{55152818062123\,x^3(x-1)^3(100x-17)^3}
 {2703282978816000000000000000(300x^2-234x+17)} .
\]
The roots are only the three forbidden old clock collisions. At either quadratic pole, the original primitive of the low feature relation is nonzero by its exact gcd; thus there is no actual singular row. The preceding arbitrary-vector argument covers singularity without division as well.

For a fixed first-ten entrance, variation of the last dirty row leaves the upper ten coordinates of $F_7$, $A_oF_7$ and $\rho_6$ unchanged by causality. Thus the intrinsic space modulo the actual last unit coordinate is invariant; augmenting by that coordinate gives the full preimage of this same fixed projection. This also makes the augmented density rank invariant whenever the decoder still has kernel of dimension three. In the rational fixture the old dirty and last-quiet controls are derivatives of $D$ of their actual unit coordinates. The resulting augmented rank is **seven**, so no such fixed-geometry shifts can reduce the true rank to four.

Concretely, changing just the last dirty numerical read changes decoded polynomials by multiples of the scalar part $U$ of the original one-row feature null. The feature-inverse denominator must remain nonzero. In the fixed rational fixture, the two candidate changing action columns are both along $U+[X^7]U K_7'$. By causality $A_o e_{\rm dirty}$ is a multiple of $e_{\rm dirty}$, hence the exact differentiated action identity puts that vector in $\mathcal E'+\mathbb R K_6'+\mathbb R U'$. Both determinant increments vanish exactly, and clearing only multiplies the live determinant by the changing feature denominator. The displayed replay explicitly checks that its single height root is the singular feature pole, **not** a true rank-one restoration.

## Replay

With Python and SymPy:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

Its rational executable predecessor is the literal [five-copy/dirty fixture](../dirk14-degree-seven-five-copy-dirty-old-bank/README.md). The general continuation obstruction is the actual causal argument above, not a sample over $x$.
