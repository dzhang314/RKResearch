# All exponents at the ten split D360 primes

Let $S=\{331,457,461,523,547,619,787,811,1249,1277\}$. For each
$p\in S$ there is an integral $p$-adic ordinary DIRK tableau with
13 stages and exact order eleven, coming from the **tied-clock**
characteristic-zero construction. Its reduction modulo $p^e$ has
exact order eleven for **every** $e\ge1$, not just through the
previously calculated exponent 256. Every nonzero commutative
unital ring of finite characteristic supported on $S$ therefore
admits such a tableau, even with mixed characteristic factors.
This last phrase means that the ring's **positive characteristic**
has multiple distinct prime divisors; it is not a claim about
every local ring of mixed characteristic $(0,p)$.

## Identifying the exact place, and checking integrality

Use [the characteristic-zero theorem](../dirk11-thirteen-k3-short-flag/REAL-ORDER11.md)
over the degree-4320 candidate field $L$. Its base field is
$K=\mathbb Q[z]/D360$. For each of the ten chosen residues of $z$,
the old [tower reconstruction](../dirk11-thirteen-k3-algebraic-tower/)
supplies simple roots of the triangular clock equations. Simplicity
alone would **not** pick the same branch as the exact proof. Our
[replay](audit_places.py) computes the three consecutive cofactors
in the original two-root projection after setting $z$ to its pinned
residue: all zeroth cofactors are units, and the recovered $a,p_0,r$,
the genuine second quadratic's other root $s$, and the trace root
$\tau$ agree with the five pinned roots **at every one of the ten
places**. The ordinary cubic splits into exactly the three prescribed
distinct old roots and the two Radau roots are distinct. Every
derivative, starting at $D360'$, is tested at its root.

Hensel's lemma embeds $K$ into $\mathbb Q_p$ using the specified
simple root of D360. The unit cofactor denominators identify the
same five rational functions of $z$ in this embedding. The three
distinct lifted roots of the ordinary cubic and the two lifted
Radau roots give a splitting in $\mathbb Q_p$; choose the permutation
and orientation in the pinned data. Since $L/K$ is the compositum
of these splitting fields with group $S_3\times C_2$, this gives
an embedding of $L$ realizing those choices.

It is essential that the **constructed matrix and weights**, not
merely the defining clocks, be $p$-integral. The replay invokes the
original square-solves tableau builder afresh **modulo $p$** for
each pinned choice, forcing the tied clock $\eta=1$. It checks and
records every explicit modular scalar inverse in that builder and
its nonzero product; the small polynomial inverses and pivots
are verified internally as well. This covers the cardinal weights,
interpolation gaps, ghost masses and Radau guards involved in
constructing the entries. The output agrees entrywise in all
169 matrix entries, 13 weights and 13 clocks with the reduced
published tied $p^{256}$ literal. Hence the exact reconstruction
formulas have unit denominators and give all entries in
$\mathbb Z_p$. The old integral equations and unit derivatives
identify their reductions with the corresponding scalar Newton
lifts at every exponent.

All rooted equalities now hold by base change from the *exact*
characteristic-zero tableau, not by extrapolating congruences.
The normalized order-twelve tall defect
$12!\,\mathbf b^{\mathsf T}A^{11}\mathbf1-1$
has residues, in the increasing order of primes above,
$$
    308,\ 100,\ 221,\ 350,\ 525,\ 119,\ 328,\ 611,\ 350,\ 93 .
$$
All are units; so is the second diagonal entry at every place.
The normalized order-twelve bush is zero modulo 1277, which is
why the common **tall** witness is used.

For a nonzero ring of characteristic $m=\prod_{p\in S}p^{e_p}$,
omit primes with $e_p=0$. Reduce the chosen $p$-adic tableau
entrywise modulo $p^{e_p}$, combine the entries in $\mathbb Z/m$
by the Chinese remainder theorem, and then use the canonical map
to the target ring. Lower triangularity and all order-eleven
identities are polynomial. The same tall defect is a unit in
each CRT factor and remains a unit after base change, so exactness
does not get lost. This result concerns the tied path at 331;
it does not assert that the distinct previously tabulated
**separated** 331 branch has passed the all-exponent proof.

## Independent local replay

Use SymPy and python-flint 0.9.0:

    python3 -B audit_places.py

[places.txt](places.txt) records each $z$, the five marked roots,
three cofactor pivots, number and product of the builder's checked
scalar denominators, and the three final residues (second diagonal,
tall defect, bush defect).
