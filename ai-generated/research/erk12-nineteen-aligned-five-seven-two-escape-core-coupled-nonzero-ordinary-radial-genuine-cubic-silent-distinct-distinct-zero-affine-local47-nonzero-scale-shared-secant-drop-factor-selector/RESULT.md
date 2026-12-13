# Initial replay stopped at the first extension-field fibre

The immutable selector reconstructed a degree-25 projection and its
factorization, then completed the three nonzero linear fibres.
It stopped with Python-FLINT `TypeError` on the next fibre because
the Horner loop passed an already constructed finite-field element
back to its context constructor. This is an interface error, not an
algebraic contradiction. No extension-field support or branch
exclusion is asserted from this run.
