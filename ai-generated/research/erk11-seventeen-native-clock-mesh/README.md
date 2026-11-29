# Clock-decoder column sums and literal high-row register links

This is the next finite link toward a native exact ordinary order
eleven proof of the [same real seventeen-stage tableau](../erk11-seventeen-double-real/README.md).
It handles the decoder expressions needed to identify active high
clock row sums. It does not assert that those analytic identities
have already been transported to the real native A.

## Portable algebra

The seven actual positive-power decoder columns in head.json are
rational polynomials in \(w\) of maximum degree five in their
evaluation variable. All 35 raw scalar denominators divide
\[
 D(w)=48w(w-1)(w-2)
\]
in the integer polynomial ring. The stock ClockDecoder.lean proves
each exact clearing, then the five sums of their coefficients
\((1,0,0,0,0)\), over commutative rings with the listed unit witnesses.
Thus the seven values sum to \(x\), and the seven derivatives sum
to \(1\). The genuine last-two-column basis transform
\(B_6\leftarrow B_6-mB_7,\ B_7\leftarrow(1+m)B_7\)
preserves these values and the derivative sums. These are coefficient
identities, not observed equality of two rooted profiles.

The ring theorem high_clock is the exact cancellation for an
arbitrary causal previous-tap list. Each high predecessor donates
\(T_{ij} B'_k(x_j/h)\) in the low block and contributes the actual
\(T_{ij}\) in the high block. Since each proper derivative vector
sums to one, these two terms cancel. The true row's clock is then
\(h(x_i/h)\). ClockLowTail.lean independently checks the two unscaled
row-sum numerators for original physical rows 6 and 7, and checks
their genuine scaled affine mixture, before binding it to the
actual row registers.

## Concrete arithmetic gates

ClockMeshCode.lean checks the complete literal high construction
prefix on the existing 5,993-register program: 35 scalar source
decoder entries; the 42 mixed degree-zero-through-five coefficients;
the 35 derivative coefficients; the seven scaled receiver clocks;
and all 49 low column taps of actual rows 8 through 14, including
the two repeated high receivers. None of these gates uses a
numerical closeness or a presumed same-profile repeated row. For
each receiver the list of strict high-to-high taps is read from the
actual matrix addresses, with no alteration in ordering or in the
location of a true zero tap.

This uses the published source in
[physical-bound](../erk11-seventeen-native-physical-bound/README.md)
and the audited Ref lookup from
[endpoint-links](../erk11-seventeen-native-endpoint-links/README.md).
The remaining work is to transport the decoder/value/reference
lemmas to the actual real coefficients and strict clock row sums,
including matching the last two clone rows. That is a separate
step from this stock packet. The [native real square](../erk11-seventeen-native-square-recovery/README.md)
explicitly retains its physical clock premises until that step.

## Reproduction

make_decoder.py uses exact SymPy integer polynomial division on
the already checked head.json. Every generated scalar clearing is
then checked independently by Lean over the displayed ring.
Regenerate ClockMeshCode.lean with make_clock_code.py in a private
scratch copy of this packet and the two sibling physical/source
packets; the old physical generator writes only into the local
scratch copy. The new finite gates simply inspect the already
published source program through the existing typed lookup.

ClockDecoder.lean passes all four stock Lean versions 4.34.1,
4.35.0, 4.36.0, and 4.37.0-rc1. ClockLowTail.lean and the
concrete gate file were also checked on stock Lean 4.36.0 with
their exact input sources. The printed polynomial/routing theorems
use only propext, Classical.choice, and Quot.sound; the checked
physical instruction gates are axiom-free. No pinned Mathlib
slot is used. The next real arithmetic transport has its own
proof and is not included in this claim.

