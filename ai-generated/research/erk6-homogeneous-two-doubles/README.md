# Two doubled clocks in six-stage scalar homogeneous order six

These proofs concern explicit six-stage tableaux over **ordered
fields** satisfying the scalar time-dependent homogeneous order-six
conditions. They do not make additional claims about ordinary RK
order or close the scalar homogeneous stage minimum.

If a candidate has four distinct clocks with two doubles, then:

- Its last clock must be a double. For two nonzero doubles use the
  [earlier proof](../ERK-SCALAR-FIXED-CLOCK-POLE-TEST.md#two-nonzero-doubled-clocks-with-a-terminal-singleton).
  If one double is zero, use the [origin-double proof](origin-double.md).
- It [cannot contain clock 1](clock-one.md).
- Its last two clocks [cannot coincide](consecutive.md), even without
  an assumption that clock 1 occurs.
- Its terminal clock [cannot be zero](terminal-double-stage2.md).
  The proof splits only on whether the preceding stage is a
  [singleton](terminal-origin.md) or the other double, and reuses
  the same exact equations across the chronologies.
- If the terminal clock is nonzero, its penultimate clock
  [cannot be a late copy of the origin](penultimate-origin.md).
- If the last two clocks are the two nonzero doubles, the nonzero
  singleton [must be fourth](early-singleton.md).

The shared calculation is the quadratic path-moment matrix:
polynomial moments determine it up to two scalar directions, which
the two singleton clocks fix. Repeated-pole factorizations then
determine the form of the remaining path factors. The proofs use
exact nonvanishing checks, not numerical root tests.

From this directory, with SymPy installed, run:

~~~sh
python3 clock-one-check.py
python3 consecutive-check.py
python3 terminal-origin-check.py
python3 terminal-origin-double-check.py
python3 penultimate-origin-check.py
python3 early-singleton-check.py
~~~

The replays check the displayed arithmetic and use finite-field
reductions only to certify nonzero expressions in characteristic zero.
The remaining two-double case has no clock 1 and ends at a nonzero
repeat whose first occurrence precedes the penultimate stage. The
remaining penultimate clock is either a singleton or the other
nonzero double with the nonzero singleton fourth. The packet does
not exclude those cases or the single-double case.
