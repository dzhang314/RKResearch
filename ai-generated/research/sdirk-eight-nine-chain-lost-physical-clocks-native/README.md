# Nine original abscissae after either head is lost

The [native theorem](../../lean/RKCert/ReviewedNative/SDIRK8NineOriginalPhysicalSites.lean) now determines all ten original abscissae, up to the already certified four scalar fibers. In either orientation, the first four clocks are \(g,g+t,g+2t,g+3t\). **The fifth clock repeats one of those four, and no other equality occurs.** For \(t=g\) it is the second clock; for \(t=2g\) it is the first. The remaining nine clocks, in their original order, specialize from explicit representatives in the indicated fiber algebra. This is a necessary condition, not an assertion that any fiber contains a tableau.

The hypotheses are an order-eight lower triangular tableau over a characteristic-zero field, at most ten stages, common diagonal \(g\ne0\), and a strict nine-edge path to an individually nonzero output weight. The forward conclusion requires loss of its actual front accelerated head; the other requires loss of its actual rear accelerated head. For the latter, clocks are reflected by \(c\mapsto1-c\) and read in reverse chronological order. Neither conclusion assumes nonzero individual weights, a detected defect, or an exact eighth quadrature moment.

## Recover the middle clock before testing separation

The [previous native result](../sdirk-eight-nine-chain-lost-full-fiber-native/README.md) places \((g,Y)\), with opposite opening \(gY\), on one of four entire triangular systems: \(x=t/g=1,2\), each with degree-three or degree-twelve base. No branch or root is selected within its fiber.

The forward or reflected [ten-clock identity](../../lean/RKCert/ReviewedNative/SDIRK8NineCompleteLostClocks.lean) supplies the literal quantity \(m=c_5\), in zero-based indexing, and \(S=mD\) with \(D\ne0\). Two original integral polynomials give \(161280D=g^6 I\) and \(161280 S=g^6 J\). In each full algebra the stored representative \(v\) satisfies \(vI=J\). Therefore
\[
  m(161280D)=161280S=g^6J=v(g^6I)=v(161280D).
\]
Only the already proved nonzero quantity \(161280D\) is cancelled. This identifies the three middle clocks as \(((3-x)g,\,v,\,2v-(3-x)g)\); the last three are \(1-g-2gY,1-g-gY,1-g\). The [transfer lemma](../../lean/RKCert/ReviewedNative/SDIRK8NinePackedClockRead.lean) uses the original undivided identities. It does not replace an original signed row by a componentwise product.

After removing row 4, denote the ordered nine representatives by \(a_i\). Each of the four arithmetic certificates exhibits \(v_i\) with
\[
 v_i\prod_{j<i}(a_i-a_j)=1\quad(0\le i<9)
\]
in the original finite algebra. These identities specialize to every characteristic-zero point of that algebra, so any equality of two retained abscissae contradicts a literal unit. The argument does not require algebraic closure, positivity, reducedness, or simple scalar roots.

## Replay

Python 3.11+ with python-flint 0.9.0 is sufficient for the generator. The independent comparison uses only the standard library:

~~~sh
python3 -B generate.py | cmp - generator-exact.txt
python3 -B direct.py | cmp - direct-exact.txt
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
~~~

The generator reconstructs the sixteen arithmetic and specialization files and compares their bytes with the checked sources. The separate comparator parses the native representatives, rebuilds the three unreduced middle marks using monomial beta integrals, verifies the true two-hop unit, recomputes the deleted duplicate, and multiplies every prefix inverse and the full 36-gap inverse in both coordinates of each original algebra.

With Lean 4.36.0 and its pinned Mathlib, run the source plan or build into an empty private directory, with no project objects on the Mathlib path:

~~~sh
python3 -B replay.py plan | cmp - closure.txt
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_PATH" --build "$EMPTY_BUILD" | cmp - native-exact.txt
~~~

Source hashes pin the entire project dependency closure; the fresh consumer audits thirteen endpoints for nonstandard axioms. Prior inherited compiler output is retained in the exact transcript. The reflected- and forward-loss conclusions concern original abscissae only: the two equal clocks need not have equal rows, marks, or weights.
