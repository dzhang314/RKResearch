# A physical cubic for the undetected first doubleton

Consider an ordinary order-eight tableau of at most ten stages over a characteristic-zero field, lower triangular with common nonzero diagonal \(g\). In the true forward height layout \(\{1,2\}\) (source singleton, two distinct donors at height one, singleton heights three through seven and no output-reaching eight-edge path), put \(N=A-gI,\ h=N\mathbf1,\ \Delta=2Ac-c^2\). The original order equations give a common scale \(B\) satisfying \(g^2 h_i\Delta_i=B(N\Delta)_i\) at every stage. If \(B\ne0\), the source and both height-one vertices have **individually zero output weights**, and at every active height-two vertex \(i\)
\[
\Delta_i=0,\qquad h_i^3-6g h_i^2+3g^2 h_i+4g^3=0 .
\]
This is a necessity, not an exclusion of this scale or of the layout. There is no restriction on individual later output signs, or on repeated later clocks.

**Why the height-two defect vanishes.** It is enough to prove that the ordinary quartic defect space has at most three linearly independent vectors invisible to all individually nonzero output weights. Its total dimension is four. The shifted fourth Legendre polynomial \(G(t)=1-20t+90t^2-140t^3+70t^4\) gives a vector in that space: it is an ordinary grade-four column, its first four scalar probes vanish, and equality in the ordinary Volterra rank bound identifies the common kernel exactly. The sink has nonzero output weight and abscissa \(1-g\). The [five reflected clocks](../sdirk-eight-depth-seven-three-pairs-native/README.md) give the original equation \(d_{42}(g)=0\). A full integer polynomial identity \(U G+V d_{42}=D\ne0\), and the symmetry \(G(1-g)=G(g)\), make this quartic visible at the sink. No positivity or assumption about an embedding is needed.

The [preceding weighted-defect theorem](../sdirk-eight-five-suffix-undetected-native/README.md) says that \(b_i\Delta_i=0\) individually. On the source and two donors the actual ordinary defect is \(g^2,B,B\), and their shifts are \(0,a,b\) with \(a,b\) nonzero and distinct. Thus the three vectors \(\Delta,h\Delta,h(h-a)\Delta\) give three triangular pivots in the invisible quartic space. The quartic \(\Delta\cdot Nh\) is invisible too; because it vanishes at those three pivots, it is zero everywhere. The ordinary two-donor order-three readings force \((Nh)_i\ne0\) at each actual height-two vertex, so \(\Delta_i=0\). This does not require the skips into \(i\) separately nonzero.

**Why the cubic follows.** At that vertex the scale equation now gives \((N\Delta)_i=0\) and the graph gives \((N^2h)_i=0\). Substituting the undivided identities \(\Delta=g^2+2gh+2Nh-h^2\) and \(2N(h^2)=N^2h+h\cdot Nh\) yields the displayed cubic. Only the opening scale is assumed nonzero; the output weight at the vertex is never divided out.

The native theorem `FrontRead.blind_second_cubic` also handles other bounded active depths if an individually live non-Gaussian site and the individually vanishing weighted defect are provided. The final `FiveFortyTwo.first_two_cubic` supplies those hypotheses from the original five singleton suffix slots and the true sink. It makes no claim for other rear layouts.

## Replay

From this directory in the full checkout:
```sh
sha256sum -c SOURCE-SHA256SUMS && sha256sum -c SHA256SUMS
python3 -B replay.py plan | diff -u closure.txt -
python3 -B direct.py | diff -u direct-exact.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```
The direct check (Python standard library) multiplies the exact integer Bézout polynomials, integrates the four Gaussian probes and constructs physical four-row local stencils at several primes. The local stencils are controls, not order-eight tableaux or a proof by modular specialization. Optionally regenerate the identical Bézout source with `python3 -B generate.py ../../lean/RKCert/ReviewedNative "$EMPTY_OUT"` (python-flint 0.9.0; create the output directory first). All new Lean sources are warning-free; only the previously pinned legacy GradedProducts warning is permitted.
