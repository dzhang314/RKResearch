# Native width-eighteen ERK12 raw grade-six kernel

These are necessary statements for the literal strict \(18\)-stage tableau
with `HasOrder 12` and actual \(f_6=\dim F_6=7\) over a
characteristic-zero field. In particular they apply over the reals.
There is no order hypothesis on the reflected tableau, no sign
hypothesis on the original output weights, and no restriction on
equal or zero clock values.

Write \(Y_i=1-c_i\), \(G=\ker\operatorname{diag}(b)\) and let
\(h=2(bY)A-bY^2\) be the actual quadratic reflected seed. `reflectedHMark`
is the physical row with entries \(h_iY_i^k\). The already native
sharp reverse band says \(\operatorname{Ann} E_6=\operatorname{span}_{k<4}(hY^k)\).
Taking its exact double annihilator proves
\[
 v\in E_6\quad\Longleftrightarrow\quad (hY^k)v=0\ (0\leq k<4).
\]
For \(v\in G\) the ordinary moment rows all vanish on \(v\). With its
**original physical origin** zero, the six paid ordinary probes
separate its grade-six polynomial model from zero. Hence
\[
 F_6\cap G=\{v\in G:v_1=0,\ (hY^k)v=0\text{ for }0\leq k<4\}.
\]
If the original origin is living, the \(v_1=0\) guard is automatic.
In general it must not be dropped. The proof that an origin-zero raw
\(E_6\) vector is pure does not itself require sharp rank or
characteristic zero, using the earlier paid ordinary separation.

In particular every **nonorigin** raw \(h\)-silent axis, and the exact
ratio-free pair \(h_j e_i-h_i e_j\) on any equal-clock nonorigin raw
pair \(i,j\), are genuine \(F_6\) columns. The formulas include zero
\(h\)-coordinates and do not divide by a weight. For any genuine
\(v\in F_6\), its literal matrix advance \(Av\) lies in \(F_7\);
it is killed by the five ordinary probes \(bC^k\) (\(k<5\)) and by the
three reflected probes \(hY^k\) (\(k<3\)). The ordinary cost is at
most \(7+4+1=12\); the reflected cost is \(7+3+2=12\) via the exact
third reverse flag. These are not statements about compressed rows.

This is an exact ingress to the
[three-pool suffix argument](../erk12-eighteen-f6seven-universal-nospill/README.md#1-the-strengthened-three-pool-bound).
It does not assert two living final successors, quotient stability,
or the full width-eighteen obstruction.

## Replay

Source release order before this module: width-eighteen counts/ranks,
pure ghost ingress, terminal model, lagged annihilator, then sharp
reverse band. See the [sharp reverse band](../erk12-eighteen-native-sharp-reverse-band/README.md)
for the existing public dependencies. With the resulting paths and
the repository's pinned Mathlib packages on LEAN_PATH, from this
directory run:

    lean -j1 -M2200 -o ERK12WidthEighteenRawHKernel.olean ERK12WidthEighteenRawHKernel.lean

Verified with Lean 4.36.0 (compiler
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, in 17.2 seconds.
The five printed theorems use only `propext`, `Classical.choice`,
and `Quot.sound`. This is a pinned Mathlib module, not an Init-only
portable certificate. No generated imports, compiler leaves, or
external arithmetic receipts are added.
