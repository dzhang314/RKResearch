# Exact integer resultants for the exceptional characteristics

This is an arithmetic refinement of the
[finite-characteristic midpoint transfer](../erk-written-even-literal-finite-characteristic/README.md).
For orders \(2q=12,14,16,18,20\), the only exceptional
characteristics above \(2q\) that this proof must exclude
divide a single explicitly computed matrix resultant.
The terminal primitive condition contributes no additional
prime, and the interior mass condition contributes none
above \(2q\). A prime excluded by these certificates is not
asserted to admit a tableau or to prevent the theorem by
some other proof.

Use the integer polynomial \(d=L_q'\), and take
\(s=\operatorname{lcm}(1,\ldots,2q)\).
Let \(O_Y(X)=(d(X)-d(Y))/(X-Y)\), and set
\[
 V=sJ_X(XO_Y),\qquad W=s\,[J_X(X(1-X)O_Y^2)](1).
\]
Both have integer coefficients. The three exact certificates are
\[
 \begin{split}
 A_q&=\operatorname{Res}_Y(d(Y),\operatorname{Res}_X(d(X),V(X,Y))),\\
 T_q&=\operatorname{Res}_Y(d(Y),V(1,Y)),\\
 M_q&=\operatorname{Res}_Y(d(Y),W(Y)).
 \end{split}
\]
At any characteristic \(p>2q\), the leading coefficient of
\(d\), the scaling \(s\), and every scalar normalization removed
in the earlier norm proof are units. Therefore the displayed
resultants have exactly the same vanishing tests as the
three products in that proof, by the product formula in
the splitting field. This remains true if the degree of the
second polynomial in a resultant drops after reduction:
the leading coefficient of \(d\) in its resultant variable
stays nonzero, and the fixed-degree product formula has
only that leading scalar as an extra factor.

The replay verifies the exact prime support assertion with
no heuristic factoring. First strip all primes at most \(2q\);
the mass remainder is exactly 1 for all five q. Then strip
those same primes from the terminal resultant and repeatedly
divide its remainder by the gcd with the stripped matrix
resultant. Again the final remainder is exactly 1. Thus for
\(p>2q\), not dividing \(A_q\) is the complete scalar guard
of the frozen finite-characteristic proof.

The replay gives the exact stripped matrix integer in decimal
and all its prime divisors below 2,000. The remaining matrix
cofactor is not assumed prime or absent. The displayed witness
primes independently verify nonvanishing of the resultants.
Use Python and SymPy's exact integer polynomial resultants;
no numerical root approximations enter. This is an exact
arithmetic replay of a written field transfer, not a Lean
check of that transfer.
