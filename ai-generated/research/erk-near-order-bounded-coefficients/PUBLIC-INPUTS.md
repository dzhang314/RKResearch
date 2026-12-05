The original worker INPUTS.sha256 records historical workspace-relative
paths. The three benchmark manifest digests are preserved unchanged at
the following public sibling locations:
- ../erk-coalescing-stage-realization/SHA256SUMS
- ../erk-near-order-three-fixed-stages/SHA256SUMS
- ../erk-near-order-p-stage-closure/SHA256SUMS

The fourth digest records the original optimizer derivation work packet;
the published optimizer report is at
../erk-four-stage-order-four-principal-error-minimizers/.
The standalone symbolic replay `python -B verify.py` requires no private
workspace input and checks the identities in this report directly.
