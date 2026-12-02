# The low four two-node equations only need a doubled-repeat guard

After the two early numerical nodes are measured at nonzero distinct
t and u, the existing two-node recurrence already confines the next
read except potentially at a repeat of u. At that repeat the actual
first, second, and fourth equations give the scalar factor
(u-t) u (2t-u) S = 0 after the approved denominators are cleared.
If u is not double t, this kills the second incoming donor mass S.
If u is double t but both the merged head and its true advance are
zero at this receiver, the first two equations kill S directly.
This recovers the existing two-node step without a shifted adjoint
for those repeats.

The statement is algebraic over every characteristic-zero field.
Chronological transport and the real fixed-grid repeat guard are
separate, not inferred by this source.
Fresh imports confirmed only propext, Classical.choice and Quot.sound.
