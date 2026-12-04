# Eight-row Cash–Karp inlet with six Gaussian outputs: an exact clock obstruction

This concerns an eight-row inlet, five suffix helpers with zero output weights, then six active rows. It is not an exclusion of general 19-stage explicit Runge–Kutta methods.

## Fixed inlet, arbitrary suffix

Take the rational six-stage Cash–Karp order-five tableau. Append its output row at \(1\) and then a row at \(1/2\). Construct the degree-three polynomial decoder \(D_3\) on the first seven rows: its evaluations at \(0,1\) are the corresponding stage selectors, and its integrals against \(1,X\) over \([0,1]\) are the Cash–Karp rows \(\mathbf b^\top,\mathbf b^\top\!C\), padded with zero. The midpoint row is the integral of \(D_3\) from \(0\) to \(1/2\). The degree-four decoder \(D_4\) preserves those four data and takes the midpoint stage selector at \(1/2\). Multiply the old rows by a real \(s\ne0\) and change variables in \(D_4\) to obtain \(D(X)=D_4(X/s)\). Each suffix row at \(x_i\) has suffix taps \(B_{ij}\) and old-bank taps
\[
\int_0^{x_i}D(X)\,dX-\sum_{j<i}B_{ij}D(x_j).
\]
The suffix taps \(B\) are arbitrary subject to strict lower triangularity. The exact checker verifies that the decoder reproduces the true profiles through size four and that its integrals at \(0,s/2,s\) are the corresponding old tableau rows.

For a rooted tree \(t\) of size \(d\), let its normalized weight vector be
\[
\mathbf F_t\coloneqq (t!/d)\boldsymbol\Phi_t(A).
\tag{1}
\]
Then \(\mathbf F_\bullet=\mathbf 1\), \(\mathbf F_{[t]}=dA\mathbf F_t\), and \(\mathbf F_{t\#u}=\mathbf F_t\odot\mathbf F_u\). The order condition is \(\mathbf b^\top\!\mathbf F_t=1/d\). The bush of size \(d\) has vector \(\mathbf c^{\odot(d-1)}\). Taking a rooted sum with \(j\) additional root leaves multiplies a profile by \(C^j\) and increases its size by \(j\).

## Six outputs force exact branches

The bush conditions through order twelve integrate every polynomial of degree at most eleven exactly on the six active nodes. If the nodes were not distinct, the square of their distinct-node polynomial would have degree at most ten and strictly positive integral, but zero quadrature. The monic degree-six polynomial of the six distinct nodes is orthogonal on \([0,1]\) to every polynomial of degree at most five; its roots are the six shifted Legendre zeros, all in \((0,1)\).

For a tree \(t\) of size \(d\le6\), subtract the relevant bush equations from the six equations for \([t]\) with \(j=0,\ldots,5\) additional root leaves. They give
\[
\sum_i b_i c_i^j\bigl[d(A\mathbf F_t)_i-c_i^d\bigr]=0.
\]
Vandermonde forces \(d(A\mathbf F_t)_i=c_i^d\) at every active stage, since all six weights are nonzero. Consequently every tree all of whose root children have size at most six has its scalar profile on the active nodes.

## The terminal clock must be repeated

Consider
\[
\boldsymbol\ell^\top\coloneqq\mathbf b^\top\!A-\mathbf b^\top(I-C).
\tag{2}
\]
For every tree \(t\) of size \(d\le11\), the extension and one-leaf rooted-sum equations give \(\boldsymbol\ell^\top\mathbf F_t=1/[d(d+1)]-[1/d-1/(d+1)]=0\). This row annihilates the first eleven clock powers, every difference between a tree profile and its corresponding bush, and the marked differences still of size at most eleven.

1. **Old nonorigin Cash–Karp coordinates.** The three- and four-vertex chain differences are supported on the five nonorigin Cash–Karp coordinates; the degree-four decoder suffices to show this. Those five clocks are distinct. Four marks show that the five coefficients of \(\boldsymbol\ell^\top\) there vanish. The unscaled nonzero differences are \(-1/25\) for the first coordinate and \(-27/1000,27/250,-3/10,-21/512\) for the other four.
2. **Old midpoint and first helper.** After discarding the five coordinates just killed, the size-six chain difference is supported on the midpoint and five helpers. The old endpoint is exact for size-five children. At the midpoint the difference is \(-5s^5/64\). At the first helper with clock \(X\), it is \(-5sX^2(X-s)^2/4\): the size-five chain decoder error is \(sX(X-s/2)(X-s)\), and the first suffix row has no suffix taps. If this helper is at \(0,s/2,s\), its entire row duplicates that old anchor and one stage can be deleted, without using any order condition. Otherwise both distinguished values are nonzero. Five marks separate all pools of this six-coordinate difference. The midpoint or first-helper coefficient thus vanishes if it is the only coordinate of its clock in the support under consideration.
3. **Old endpoint.** The difference for the extension of the size-six bush is supported on the midpoint, endpoint and five helpers, after the old nonorigin Cash–Karp coordinates are discarded. Its endpoint value is \(-s^6/160\), from the Cash–Karp moment \(53/320\) of the fifth clock power. Four marks separate its remaining pools when at most five relevant clocks remain. They kill the endpoint coefficient if it is the only remaining coordinate of that clock in this support.

Count distinct clocks among the fourteen retained positions (origin, midpoint, endpoint, five helpers and six active outputs), and call the count \(M\). If \(M\le11\), the eleven scalar moments already kill every pooled coefficient. For \(M=14\), steps 2–3 kill three singleton pools. For \(M=13\), there is one repeated pair. If neither the midpoint nor the first helper is paired, step 2 kills both singleton pools. Otherwise the coinciding member is either in the size-seven difference, reducing its distinct-clock count, or outside it, in which case step 2 kills the corresponding defect coordinate. After discarding the other singleton, at most five clocks remain in the size-seven difference, and its singleton endpoint is killed. For \(M=12\), only one more zero pool is needed. If the midpoint or the first helper is a singleton, step 2 kills it. Otherwise the collision budget consists of two disjoint pairs involving those two positions. Neither pair can involve the endpoint. Each pair either reduces the distinct-clock count in step 3 by one directly or allows step 2 to eliminate the corresponding coordinate. At most five relevant clocks then remain in step 3 and the singleton endpoint is killed. The checker independently enumerates all these count cases. Thus all pooled coefficients vanish in every geometry.

The terminal coefficient is \(-b_i(1-c_i)\ne0\), by strict lower triangularity and the interior Gaussian clock. Its clock must therefore occur at another retained position.

## One coincidence gives a removable stage

If \(M=13\), the sole coinciding pair involves the terminal. Its partner cannot be the origin, one of the two old anchors or the first helper. The origin is not Gaussian; the other three coordinates are killed by steps 2–3 when paired with that active terminal. The match is one of the four later helpers.

The pooled equation makes \(\boldsymbol\ell^\top\) a nonzero multiple of the difference of those two coordinate functionals. Their weight vectors therefore agree at those coordinates for every tree of size at most eleven. The difference of their physical tableau rows, \(\mathbf v^\top\), annihilates \(\mathbf F_t\) for every tree of size at most ten by extension, including clock powers zero through nine.

The three- and four-vertex chain differences again kill the five old nonorigin Cash–Karp coordinates of \(\mathbf v^\top\). The size-six chain difference now vanishes at the matched helper, since it agrees with the active stage. There are at most five remaining defect clocks, so four marks kill the midpoint and first helper. The size-seven extended bush difference vanishes at the matched helper as well; among the remaining possible nonzero coordinates it has at most four clocks, so three marks kill the endpoint. At most ten positions remain: origin, four helpers, and the five active positions before the terminal. Their clocks are distinct because the terminal column itself is zero in both rows. The ten scalar moments imply \(\mathbf v=\mathbf0\). The terminal and the matching helper have identical physical tableau rows, not just identical order-eleven profiles. Transferring terminal mass to the helper and deleting the terminal preserves all original tree conditions by direct recursion.

Thus an order-twelve tableau in this architecture either reduces to eighteen stages or has at least two independent coincidences among the fourteen retained clocks, with the terminal clock repeated there. The real stage lower bound nineteen rules out the reducible alternative. The multiple-coincidence cells are not excluded by this result. The earlier variant with one of the six outputs at the old endpoint is ruled out separately: the size-six bush would have to give an exact branch there, contrary to its residual \(-s^6/160\).
