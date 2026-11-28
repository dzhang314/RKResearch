# A genuine late-zero-offset rational 17-stage DIRK12 control

This is a new exact width-17 literal over the rationals, not an
improvement of the rational stage bound or a factorial-only
tableau. A zero-offset row placed **after two** live offsets can
carry the actual commutator that a leading zero row cannot.
This complements the separately frozen six-body structural
obstruction and uses none of its prohibited chronological
assumptions.

The nonzero-offset body set is
$\{2/33,2/11,1/3,1/2,2/3,5/6\}$, which exactly satisfies the
two weighted nodal constraints of degree six and seven.
Three physical early heads have offsets zero, and the unmerged
reverse order is $2/33,2/11,h=1/18,5/6$; at $h$ the offset
is again exactly zero. The three reversed copy rows follow.
The actual signed taps at $h$ into its earlier two live rows are
$$
 K_{h,\,2/33}=-6216849306/17051274625,\qquad
 K_{h,\,2/11}=6506884872/17051274625 .
$$
Both individual taps are factorial-paid, although several actual
offsets and the complete tableau are not.

In general, the top equations for
$\mathbf U=(KX-XK)\mathbf D$ are
$\langle f,\mathbf U\rangle=\langle f,Y^2\mathbf D/20\rangle$.
Test with $f_a=XP_6/(X-a)$, where $a$ is the first live body:
its own commutator vanishes, so the isolated late head must
pay $f_a(h)U_h=f_a(a)y_a^2D_a/20$. Two live inputs
permit $U_h=(b-a)K_{hb}D_b$ without violating
its zero-offset low read. The actual literal realizes this
signed equation and all six top tests. It treats $h$ as a
seventh scalar body for interpolation, at offset exactly zero:
$(X-h)P_6$ has zero first weighted nodal moment by the two
conditions on $P_6$. This gives a three-leading-head
moment interface while retaining the later fourth zero offset.

The reverse fit and all three whole causal merges are explicit.
Two independent exact tree enumerations verify **all 7,813** rooted
order equations through twelve on the final physical literal;
its two diagonal checks are $0,1/24$. The three exact next-order
defects and their integer Bézout certificate are in the data.
All defect denominators divide the thirteenth power of the
literal common denominator. In fact the bush and tall numerators
alone have Bézout combination 1.

## Coefficient-ring scope and independent local coverage

The actual new denominator $D$ is listed in
`ring-certificate.json`. Exact order holds over every nonzero
commutative ring inverting $D$. The gcd with the previous rational
width-17 witness has factorial-prime-free part $13\cdot17\cdot23$,
not the old five exceptions. In particular, this new literal
works in any admissible local ring whose residue field has
characteristic 19 or 151: its actual denominator is not in the
maximal ideal. This conclusion needs no Hensel assumption.
It does not cover residue characteristics 13,17,23 by this
literal, and it neither descends over all rings nor gives
one factorial-only tableau.

More generally, the two rational literals together cover every local ring
in which 12! and 13·17·23 are units. Their denominator gcd is
83650923417600 times 13·17·23, with the first factor dividing (12!)³.
In a local ring a unit Bézout combination of the two denominators forces
one denominator to be a unit. The [generic and literal denominator checks](../../lean/RKCert/ReviewedNative/LocalUnitPortfolio.lean)
are checked on pinned Lean 4.36. The [full pinned native proof](NATIVE.md) separately proves the late-zero
rooted order replay and joins both localization witnesses.

Run the following commands from this directory:
~~~sh
python3 -B construct-late-offset-zero.py /tmp/tableau17-late-zero.json
cmp tableau17-late-zero.json /tmp/tableau17-late-zero.json
cmp reverse-late-17.json /tmp/reverse-late-17.json
python3 -B verify-graft.py tableau17-late-zero.json
python3 -B verify-partitions.py tableau17-late-zero.json
python3 -B verify-ring-certificate.py /tmp/late-ring-certificate.json
cmp ring-certificate.json /tmp/late-ring-certificate.json
sha256sum -c SHA256SUMS
~~~
The arithmetic replay above is independent of the [native rooted-order proof](NATIVE.md).
