# Verified fixed-role f12 pair check

One approved invocation verified both mathematical endpoint
manifests and their 12 listed entries. It used unchanged
source-only manifest `ab335f4e32c5fbc15996a16f79b98f36ccd4f93ab9125573b6838efa7104518b` and
`fixed12.py` SHA-256 `6c3d671d6833bfc453b96ab82fede7be7e7c7d68fac7f97914f747241f95099c`.
The read-only runner supplied immutable input bytes and executed
the canonical verifier and exact entry point with the same
15-second arithmetic cap as the on-disk wrapper.

Exit status 0 after 0.129932 seconds. Literal stdout
`expected.txt` is 2867 bytes, SHA-256
`de38bb44a49f234e3cffc81400f2416685fb3388e229e64976b29f628f87e1e9`. The literal stderr file is empty,
SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`.
The exact base roots and two irreducible quadratic coefficient
arrays are in stdout; no quadratic root or degree-24 context
was constructed.

The index partition covers 420 individual roles, 12 fixed and
204 moving orbits, with SHA-256 `93b5fdb58ce66592942943f5662040a7e498914cb57e8177d7ddd38d3937e513`.
Eleven fixed roles have rank six. The sole fixed vanishing role
is `[1,0,5,6]`, of rank four and corank two.
Its finite square-free gcd has degree two and both geometric
finite points are in the reduced guard-unit support; there
is no common infinity point or finite guard-zero component.
The exact survivor records hash is
`867ebdb17eb6042e7247cfad5feca0c5988326a3a7da230d5627f72cdf60125b`.

The fixed corank charge is two, leaving an upper budget of four
formal orders. It does not certify nonvanishing in any moving
orbit. All 204 moving orbits remain open to this check (none
evaluated). The earlier S1 split guarantees at least two
individually vanishing roles, so together with this fixed census
it implies some moving orbit vanishes; it does not identify one.
No parameter component is removed. The raw support remains
degree 666 and the separately joined support degree 642;
their respective other-support complements remain degree 594
and 570. No jets, fifth companion, degree-24 field, valuation,
or lift ran.
