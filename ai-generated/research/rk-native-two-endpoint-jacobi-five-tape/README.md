# Exact integer interval tape for the two-endpoint Jacobi affine determinant

The five ordered brackets of the degree-five polynomial \(132X^5-330X^4+300X^3-120X^2+20X-1\) have opposite exact integer-cleared endpoint signs. For all 125 ordered triples of brackets, including repeated choices, the normalized affine two-root primitive determinant is bounded away from zero as an integer interval. The middle bracket straddles \(1/2\) strictly.

This is an exact portable arithmetic check. No statement about real root completeness or a Runge–Kutta tableau is made at this layer. Lean 4.36.0 source and fresh import passed (2.556 s and 0.223 s); each of the five checks depends only on propext.
