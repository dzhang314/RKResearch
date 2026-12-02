# Two weight-X forward marks for a cubic divisor

Over any characteristic-zero field, suppose a monic cubic \(P\) and \(X-x\) together divide a monic degree-six hull with five zero weight-\(X\) unit moments, and \(x\ne0\). The first two weighted forward primitives of \(P\) cannot both vanish at \(x\).

The five moments give the existing adjacent Jacobi pencil. The actual factor \(X-x\) permits cancellation from the pencil's divided difference, showing that \(P\) divides that polynomial. It must then divide its exact degree-at-most-two remainder, which is zero. The earlier checked coefficient identities and integer Bézout exclude all three zero remainder rows. This replaces a distinct-split-root premise by polynomial divisibility, without an assumption on the roots of \(P\). The second endpoint applies the gate to a four-node hull containing zero, normalizing only nonzero leading coefficients.

Source/fresh passed Lean 4.36.0 (4.325 s and 1.242 s), standard axioms only on both endpoints.
