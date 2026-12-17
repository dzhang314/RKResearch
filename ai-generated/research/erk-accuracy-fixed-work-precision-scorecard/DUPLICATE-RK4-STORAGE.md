# A coefficient-storage control with the same exact RK4 step

An eight-stage tableau can represent exactly the classical RK4 step for any nonlinear or time-dependent right-hand side and still be very sensitive to independently storing its entries. In this control, rounding only the matrix to binary64 changes the scalar one-step amplification at `z = −1/128` by about `±1/6`. The output weights and all subsequent arithmetic are exact, isolating coefficient storage rather than stage arithmetic.

Take classical RK4 with two extra literal copies of each midpoint stage. The copies of stage 2 read stage 1 at weight 1/2; copies of stage 3 read the original stage 2 at weight 1/2. Keep classical output weights on the original stages only. In the final row put the ordinary unit stage-3 tap on its last copy. Add the triplet (r=(m+1/2,-m+1/2,-1)) to the three stage-3 slots and its negative to the stage-2 slots, or reverse all added signs. With binary significand precision (q), take (U=2^k) and (m=2^{q-1}U+U/2), (kge1). Both added triplets sum to zero, so their exact quotient is the classical tableau.

Nearest-even rounding separates the two large entries across a midpoint: the positive entry rounds to (2^{q-1}U+U), the negative one to (-2^{q-1}U). Each pooled redistribution is therefore (pm(U-1)). The two midpoint abscissae agree, so all stage abscissae and all rooted order conditions through order four except the tall order-four tree remain exact. The stored polynomial is
[
                 R_{mathrm{RK4}}(z) pm (U-1)z^4/24 .
]
For the positive orientation, the first nonzero term of (|R(iy)|^2-1) at zero is (+(U-1)y^4/12); its contiguous imaginary reach is zero. For (k=30) the scalar amplification difference has magnitude ((2^{30}-1)/(24cdot2^{28})).

Merging the duplicate stages **before** conversion gives the dyadic classical matrix and removes the storage defect. Merging them **after** conversion preserves the spurious redistribution. This is an exact diagnostic for single-entry storage in a deliberately redundant tableau, not a universal accuracy score or a recommendation to merge approximately equal stages. The lower-precision tests below use an unbounded exponent model; the binary64 example is within that format’s exponent range.

Run `python -B duplicate-rk4-storage.py`. It checks 24 cases with significand bits 11, 24, 53, or 113, three spacings, and both signs. All checks use integer half-units; the decimal in the final line is only for display.
