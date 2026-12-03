# The two independent one-ended loss conditions at depth eight

Fix an ordinary order-eight strict SDIRK tableau over a characteristic-zero field with at most ten stages and no original nine-edge path to an individually nonzero output. Use the original nine-vertex spine and its single extra row. In any admissible fixed placement the eight-edge spine has one doubled level and all other levels are singletons. For any trial shift t, let U be the ordinary accelerated input and W the genuine signed output covector, using the original b and N=A−gI. These vectors are those in the pinned two-ended word packet. The marked clock on the signed side is the true reflection 1−c; no weight is cancelled, pooled or inverted.

The result here is a necessary condition for either loss. If U vanishes at all active levels smaller than 4, or W vanishes on every level greater than 4, then the same three exact polynomial tests vanish. This holds separately in each orientation for every trial shift, without a singleton-head hypothesis at the other end. In this packet the three tests are not identified with the empty variety; that further arithmetic conclusion is separate.

## Why these are genuine order conditions

Five still-paid slots follow the two-letter input, with the test rooted tree paying the eighth unit. At ordinary levels 4 through 7 replace any strict slot by the shifted clock if that level is singleton, retaining a strict fifth slot. Starting at level at least 4, each such step moves support forward by one; none can reach a live output at level 9. In the reflected calculation the site order is 4,3,2,1. Reverse the full word and each of its shifts, applying the actual output row W to the unreflected original input. The proof uses scalar rooted-word reflection, not an order claim about a transposed tableau. A five-slot true reading vanishes in either event. At most one of the four indexed marks is blocked even when the doubled physical rows have coincident clocks.

For the one-ended scalar model write Tj for its genuine reading after j strict steps. Put a=T1, b=T2, c=T3, d=T4 and e=T5. The no-mark word gives e=0. The remaining two homogeneous cubics are
~~~
S = a d² − 2 b c d + c³,
R = −c d² + 2g c²d + 2g²c³ − 3g²bcd − 4g b d².
~~~
For i<j chosen from 0,1,2,3, the undivided two-mark read after eliminating the two clocks is, modulo e,
~~~
(4−j) [ g² R + (2−i) g⁴ S ].
~~~
Its derivation retains the clock times d in each one-mark equation instead of solving for that clock. Every three allowed sites i<j<k give distinct multipliers 2−i and 2−j. Since g≠0 and the small positive integers are nonzero in characteristic zero, both S and R must vanish. This includes d=0, equal physical clocks, and zero individual output weights.

## Replay

In the canonical checkout let P be this directory and S the directory ai-generated/lean/RKCert/ReviewedNative. With Python 3, SymPy (generation) and python-flint (independent coefficient replay):
~~~
python3 -B "$P/generate.py" --check "$S" | cmp - "$P/generation-exact.txt"
python3 -B "$P/direct.py" | cmp - "$P/direct-exact.txt"
python3 -B "$P/replay.py" plan --repo "$REPO" | cmp - "$P/closure.txt"
python3 -B "$P/replay.py" run --repo "$REPO" --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$EMPTY_DIR" > actual.txt
cmp actual.txt "$P/native-exact.txt"
~~~
Use an empty new project object directory. The only inherited warning and tactic suggestion are recorded in the pinned native transcript. All new modules are warning-free; the fresh importer audits the stated endpoints. The Python scripts verify independent exact polynomial identities, not sampled numerical or residue-field claims.
