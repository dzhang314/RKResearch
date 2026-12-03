# Endpoint one is also an impossible latest quintic stop

Under the exact fixed-grid hypotheses of the
[147 interior-stop certificate](../erk16-width25-fixed-grid-three-contrast-one-right/README.md),
let the three distinct numerical contrast labels include
\(1\). They are \(\{1,u,v\}\) with two different internal
Jacobi nodes. For the quintic \(Q\) given by the five missing
grid factors, the additional endpoint test is
\[
                               I_{0,1}(YQ)\ne0.
\]
Thus the one-right-stop obstruction also works when a late
physical contrast has numerical label \(1\). It does not
require physical label uniqueness or identify that stage
with the original origin. It is a scalar supplement.

The saturation cases with internal latest stop are in
the earlier certificate. For the case here, the exact
replay checks all \(\binom72=21\) unordered choices of
the two included internal nodes directly in
\(\mathbf F_{103^4}\). At every choice the formal primitive
is explicitly different from the field zero. As in the
earlier proof, the fixed grid and all denominators have
good reduction at \(103\), and the reduction has no
collisions and avoids both endpoints. Therefore a zero
in characteristic zero would reduce to a tested zero.
These tests establish the assertion in characteristic
zero and \(103\), not in every positive characteristic.

Run with Python and python-flint:

    PYTHONDONTWRITEBYTECODE=1 python -B replay.py
