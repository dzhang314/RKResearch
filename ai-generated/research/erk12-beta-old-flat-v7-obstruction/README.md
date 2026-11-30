# A pure-child V7 old-axis trap, and a necessary dead row for a new bank

This strengthens the old-axis premise in the endpoint-corrected rank-15 V7 obstruction for the **fixed** seven-row old bank. It also gives a separate necessary condition for a replacement old seven-row bank with all distinct nonzero nonorigin clocks. Neither statement is a general real ERK12 stage lower bound.

## An original pure-child old defect

At unit old scale let \(\bar B\) be the literal truthful B6 output row. The original size-seven root with three leaves and a three-bush reads \(13/90\), whereas its degree-six bush clock read is \(31/216\). The exact difference is \(1/1080\). At any nonzero scale the normalized old functional difference scales by the sixth power of the scale. The packet evaluates all 37 old rooted size-at-most-six conditions over the rationals and all actual size-seven original trees with root children of size at most four; fifteen of those old contrasts are nonzero.

In the endpoint-corrected construction, both of these original profiles have identical effective scalar values, because all physical scalar stage states through four are the pure clock powers. Their difference is therefore supported only on the six old axes. Its old B6 read is nonzero, which adds a sixth old direction already in V7 to the five B6-null axes from the true first-twelve V6 rank. This does not require independence of the original size-five leakage vector from the old E1 vector, and uses no assumption on the order-six correction: it is a pair of original pure-child size-seven profiles. With the other hypotheses of the movable V7 lock, it yields rank 15 also when the grade-five alignment itself is singular.

Independently, `x_fibre.py` exactly computes the old `E1` alignment locus. The matrix of the 17 original through-five receiver equations with the added E1 column is rank eight. All left compatibility polynomials have gcd proportional to \(X^2(X-1)(18X^2-17X+3)\). The two live roots do provide truthful-through-four old x taps with nonzero actual size-five leakage parallel to E1. This is an **alignment** result, not a V7 rank loss: the separate pure-child witness defeats both candidate roots. No two-dimensional high continuation based only on this alignment is valid for the literal bank.

## A restriction on distinct-clock replacement banks

Suppose instead a real explicit seven-stage ordinary-order-six old bank with the six nonorigin abscissae distinct and nonzero. Ask that every normalized original size-seven shape with root child sizes at most four reads the same as the six-leaf bush. Write \(C\) for its physical clock vector and \(\delta=U_2-C^2\) for the actual order-two stage defect; \(U_2=2AC\). Then \(\delta_1=0\) and strictness gives \(\delta_2=-c_2^2\ne0\). Original order six and the claimed size-seven flat identities imply
\[
 b C^j\delta=0\quad(0\le j\le4),\qquad b C^j\delta^2=0\quad(0\le j\le2).
\]
These are, literally, the shapes with one or two size-two children and the remaining needed leaves, after expanding against ordinary bushes. No simplifying assumption is imposed.

If the signed vector \(b_i\delta_i\) is supported on at most five distinct sites, the first five equalities force it to be zero at every site. Otherwise all six nonorigin entries are live, and the five equalities force \(b_i\delta_i=\lambda/J_6'(c_i)\) with nonzero \(\lambda\), where \(J_6\) is the monic nodal on the six sites. Let G interpolate \(\delta\) at them with degree at most five. The next three equalities imply the barycentric reads of \(G,XG,X^2G\) vanish. In succession they remove degrees five, four and three, so \(\deg G\le2\). For \(j=1,2,3\), the first group now reads \(\int_0^1 X^jG(X)\,dX=0\): degree is at most five, and the defect value at zero is irrelevant owing to the X factor. The linear combination with the coefficients of G says \(\int_0^1 XG(X)^2\,dX=0\), impossible for nonzero real G. Thus only the zero signed vector is possible, so the second weight must vanish and every live row has truthful order-two stage state.

If all weights are nonnegative and the third stage has nonzero clock and nonzero mass, even this is impossible: flat size seven includes the square of the actual size-three chain defect, forcing that defect to vanish at every live stage. Yet its state at the third stage is zero before the clock subtraction, since \(U_2\) is zero at the two earlier stages. Hence a nonnegative-weight replacement with these distinctness conditions would also need a dead third mass. Repeated sites and more general signed dead-row cases remain open under this particular argument.

~~~sh
SYMPY_GROUND_TYPES=flint python3 -B flat7.py
SYMPY_GROUND_TYPES=flint python3 -B x_fibre.py
sha256sum -c MANIFEST.sha256
~~~
