# Original paid reverse two-stop chronology

This native module selects the latest physical row of a
nonzero contrast and the latest physical row of a different
contrast clock. It produces their actual strict indices,
both nonzero contrast inputs, and the two strict suffix
conditions. No numerical sorting, distinctness of the whole
clock list, or assumption of strictly positive weights enters.
The distinct-clock supply is a premise here.

The first row pays the unmasked primitive since all physical
contrast rows later than it are zero. At the second row, every
later nonzero contrast row has the first row's clock. Multiplying
by the actual factor \(X-y_{\rm first}\) kills all those rows,
including all repetitions. The native field-paid physical port
then gives the zero primitive read after division by the original
nonzero output weight. The actual nonzero weight and zero quadratic
seed at the two reads are proved from the pointwise trace fits.

The unmasked port costs \(m+\deg Q+\deg R+3\) and
\(m+\deg P+\deg R+4\). The masked port costs one more in each
budget. In particular, the weak-four quartic uses the first
two reads with \(R=1,X\) and the masked second read with \(R=1\);
these are valid in the trace degree budgets from the written
ERK16 proof. This module neither supplies the entire reverse
cover nor closes the physical width on its own.

Replay the source, then the fresh audit, on Lean 4.36.0 with
the pinned paid primitive/physical-port packet already built.
Both reran warning-clean, and the three named chronology
endpoints use only the standard Lean axioms.
