# Coefficient domains for the order-14 DIRK bounds

The [real 19-stage exclusion](../dirk14-width-nineteen-original-complete-audit/README.md) gives a lower bound of **20 stages over every ordered field**. The [real-algebraic 21-stage tableau](../dirk14-twenty-one-restored/README.md) gives an upper bound of **21 stages over every real closed field**, and also over every algebraically closed field of characteristic zero. None of these transfers decides the existence of an ordinary real 20-stage tableau.

## Lower bound

At fixed width and order, ordinary DIRK existence is a first-order sentence over fields with integer constants: existentially quantify the entries of the lower triangular matrix and the output weights, and require the polynomial equations for the finitely many rooted trees through order 14. The order equation for a tree is its factorial times its elementary weight equal to one. There are no sign constraints, no restrictions on the diagonal, and no additional constants from the real proof.

The negation of existence at width 19 holds over the real numbers. By completeness of the theory of real closed fields, it holds over every real closed field. A tableau over an ordered field would remain such a tableau after embedding into its real closure, so width 19 is impossible there as well. Padding with a zero block and zero output weights rules out every smaller width. The finite formulation—not the individual intermediate lemmas of the real proof—is what transfers.

## Upper bound

The same first-order argument applied to the 21-stage witness, with an inequation for the order-15 bush, gives exact order 14 over every real closed field. The real-algebraic coefficients generate a finite extension of the rationals. An embedding of that field into any algebraically closed characteristic-zero field preserves the order identities and the nonzero residual, giving the upper bound there too.

The ordered lower bound says nothing about whether an unordered field admits a 19-stage method; the uniform lower bound in that setting remains 19. Likewise, the upper transfer does not supply a tableau over every ordered field or over the rationals. These are mathematical transfers, not end-to-end Lean theorems.
