# Fixed same-g shadow leaves nine order-seven failures

Fix the width-ten honest e-contact inlet and its beta-4
row \(r_4\). Consider the specific shadow operation:
split the last \(g\)-coefficient of \(r_4\) with a new
stage at the same \(g\), and choose the new row so that
the beta-4 adjoint is the old beta-5 row \(r_5\).

All child primitives through size five agree at the old
and new copies. Indeed, after subtraction of the old copied
row the added correction is proportional to \(r_5-r_4A\),
which annihilates the original rooted profiles through
order five because both prior weighted identities hold.
This means that no nonunary tree through order seven sees
a change in its weighted value. The resulting width-eleven
row retains all 37 order-six identities and exactly pays
the new unaries, but it fails all nine trees consisting
of a root with one leaf and one size-five child.
The checker constructs the actual shadow, checks the
primitive equality, evaluates all 48 order-seven trees
through both recursions, and verifies all nine residuals
are nonzero in the exact real field.

This does not rule out a reweighting at a different
contact or other changes to the width-ten output.

Replay with `python -B verify.py | cmp - replay.txt` with python-flint available.
