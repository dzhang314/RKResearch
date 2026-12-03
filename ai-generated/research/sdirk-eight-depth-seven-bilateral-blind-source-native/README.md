# If the output misses the quadratic defect, only its original source survives

Consider an order-eight lower-triangular tableau over a characteristic-zero field, of positive width at most ten, with common nonzero diagonal \(g\) and no eight-edge strict path to an individually nonzero output weight. Write \(c=A\mathbf1\), \(d=Ac-c^2/2\), \(B=\operatorname{diag}(b)\); Lean uses the doubled defect \(\mathrm{D2}=2d\).

The native theorem `Delayed.Phases.physical_blind_source` assumes \(Bd=0\) on the **individual original coordinates**. In each surviving depth-seven layout there is a unique original source \(z\), and
\[
d=(g^2/2)e_z,\qquad b_z=0.
\]
At both first ordinary neighbors the shifts \(h=c_i-g\) satisfy \(h^2-2gh-g^2=0\). The coordinate vector \(e_z\) is a paid pure quadratic; every row annihilating the pure quadratic space vanishes at \(z\). The terminal clock \(1-g\) occurs at the sink alone, and the signed opening parameter at either actual upper neighbor is nonzero. The signed construction always starts with the physical weights \(b\), not an invented unit column. The packet also proves two reusable implications:

* For a physical common cover, \(Bd=0\) **if and only if** the ordinary opening has zero scale. The sign or rank of no weight matrix is assumed.
* Even without the hypothesis \(Bd=0\), a zero signed opening forces \(b_z=0\).

This does not exclude either the detected branch or the remaining source-only branch. An eight-edge path is outside the hypothesis; there is no new global stage lower bound.

**Getting the true first levels.** The [physical middle phases](../sdirk-eight-depth-seven-physical-middle-phases-native/README.md) supply a common rising cover. A row's true incoming height is at most its assigned level. At true levels 0, 1, 2 the census is exactly \(1,2,1\). The cover has the same census there and all rows are active, so its first source, pair, and next singleton exhaust these true heights in order. This identifies the actual second row needed for the ordinary cubic, without equating unrelated heights or assuming every vertex lies on a longest path.

**Why the ordinary scale vanishes.** Write \(x=c_2,\ y=c_5\) for the outer singleton clocks. The phase equations place both \(x\) and \(1-y\) on the same explicitly scaled quadratic \(nT^2+aT+b=0\) in \(\mathbf Q(g)[T]\). For \(d_{28}\) one can use the linear clock equation times \(T\); the extra zero root creates no invalid exclusion. An undetected quadratic with nonzero scale would force the true second abscissa to satisfy
\[
(T-g)^3-6g(T-g)^2+3g^2(T-g)+4g^3=0.
\]
This is the earlier true second-height cubic, using the actual live sink at \(1-g\) as a non-Gaussian site. Reduction of \(n^2\) times this cubic modulo the quadratic gives \(u+vT\). A common root, including when \(v=0\), would force the scalar \(nu^2-auv+bv^2=0\). Original integer Bézout identities make this scalar a unit at every root of \(d_7\) or \(d_{28}\). The remaining tests also prove: the sink is non-Gaussian, \(g\ne1-g\), no ordinary zero-scale donor has clock \(1-g\), and none of the four singleton clocks is \(g\) or \(1-g\). All fourteen unit checks are native; none uses a selected prime, irreducibility at a residue, or an assumed pivot.

**Why the stronger conclusions follow.** Zero ordinary scale forces the ordinary defect to vanish at all clocks except \(g\); its two first donor values vanish by the literal first-row reads. The two upper donor weights are individually live, so \(Bd=0\) makes those defects zero as well. Conversely, at zero scale the sink is clean. The actual weighted quadratic lies on the line of the signed quadratic, whose sink value is \(g^2b_{\rm sink}\ne0\) in doubled normalization. Thus its proportionality scalar vanishes and \(Bd=0\) globally. At a zero signed scale, the signed quadratic could live only where the clock is \(1-g\). On the source-only branch this would leave just the sink. Its signed value there is nonzero, contradicting its zero sum, a genuine signed order condition. On any branch, the signed quadratic vanishes at the original source when the signed scale is zero, forcing \(b_z=0\) by the same proportionality and the ordinary nonzero source defect.

**Reproduce.** Run `python3 -B generate.py --repo "$REPO" --emit "$EMPTY"` and compare the two regenerated guard modules and `generator-exact.txt`. Independently, `python3 -B direct.py --repo "$REPO"` builds the literal univariate-in-clock Sylvester determinant at 88 integer diagonal samples. Its diagonal degree is at most \(3\cdot27+2\cdot3=87\). Newton interpolation followed by exact integer division checks all fourteen unit witnesses. Compare `direct-exact.txt`. Both controls use python-flint 0.9.0. The pinned Lean 4.36.0 source graph is obtained with `python3 -B replay.py plan --repo "$REPO"`; invoke `python3 -B replay.py run --repo "$REPO" --build "$EMPTY_BUILD" --lean "$LEAN" --mathlib-path "$MATHLIB_PATH"`, then compare `native-exact.txt`. All twelve endpoints in the separately imported consumer use standard axioms; no new source emits a diagnostic. The two established ancestor messages stay individually recorded.
