# Independent quotient debits on genuine clock fibres

To count paid raw directions, supply one honest localized vector
outside an invariant core for every distinct clock that is being
charged. The outer space need not be invariant and the witnesses
need not come from one common head. In particular, the original
origin coordinate is allowed to be one of the witnesses.

The distinct-clock vectors give an injective linear map from their
coefficient space into the quotient by the core. If a combination
lies in the core, masking that combination at one clock keeps it
in the core and retains exactly the corresponding coefficient
times its supplied witness. That coefficient is therefore zero.
Taking the quotient dimension gives

    number of clock witnesses + dimension of core
      <= dimension of outer space.

This is a finite linear-algebra theorem over any field. It assumes
no RK order or sign and does not identify or delete an original row.
Lean 4.36.0 checked the exact source and its fresh audit with only
propext, Classical.choice and Quot.sound.
