# The entire opposite-opening fibre of a lost head

**Native necessity.** Over a characteristic-zero field, suppose an order-eight lower triangular tableau has at most ten stages, common nonzero diagonal \(g\), and a strict nine-edge path ending at a nonzero weight. If either original accelerated head vanishes on the fourth stage from its own end, the opening on that side is \(gx\), \(x=1\) or \(2\). Write the opening on the other side as \(gY\). The [native original-row theorem](../../lean/RKCert/ReviewedNative/SDIRK8NineOriginalFullFibers.lean) restricts \((g,Y)\) to one of four explicit triangular systems. On the corresponding cubic diagonal factor \(Y\) satisfies its full quadratic, without choosing either root. On the degree-twelve diagonal factor, \(Y\) is an explicit rational polynomial in \(g\), with a positive integer denominator. No real-order assumption, choice of a place, or detection hypothesis is used.

**Exact real scalar count, separate from Lean.** The two restricted cubic equations have exactly **24 phase-labelled real pairs** \((g,Y)\) with \(g\ne0\) across \(x=1,2\). For each \(x\), the cubic diagonal factor has three real roots, each with two real opposite openings, and the degree-twelve factor has six real roots, each with one. These are scalar solutions only. Either physical orientation must obey this restriction if its individual accelerated head is lost, but no tableau or loss is produced by it.

## 1. Relate the representation to the original cubics

The [four-factor cover](../sdirk-eight-nine-chain-short-diagonal-cover-native/README.md) supplies two genuine physical cubics \(M(g,Y)\), \(L(g,Y)\) after setting the losing shift \(t=gx\), and shows that \(f_3(g)f_{12}(g)=0\). The signed version evaluates the reversed genuine pencil, not an assumed transpose of a nonlinear stage product.

For each indicated factor \(f\), the certificate has integral polynomial lists \(U,V,Q,H\) and a strictly positive integer \(C\) with
\[
 U(g,Y)M(g,Y)+V(g,Y)L(g,Y)=f(g)Q(g,Y)+C H(g,Y).
\]
The twelve coefficient rows are equal over \(\mathbb Z[g]\) before reduction. At an original point \(M=L=f=0\), they imply \(H=0\) by cancellation of \(C\) alone. The degree-three cases have \(H=p(g)+s(g)Y-nY^2\) and \(n>0\). The degree-twelve cases have \(H=p(g)-nY\), again with a positive constant denominator. The [generic coefficient transfer](../../lean/RKCert/ReviewedNative/SDIRK8NineCubicRestriction.lean) checks this implication in any characteristic-zero field. Each of the four specializations also supplies the actual opposite value to the two-coordinate arithmetic interface; the extra coordinate in the rational cases is simply zero.

## 2. Confirm the whole scalar fibre, not only its satisfying points

The separate direct replay uses rational and integer arithmetic only. It checks the exact normalization of every coefficient of both cubics against the original restricted tensor: \(M_{\rm native}=-4M_{\rm table}\); \(L_{\rm native}=896g^2L_{\rm table}\) for \(x=1\), and \(g L_{\rm native}=14L_{\rm table}\) for \(x=2\). It verifies the 48 cofactor rows by direct convolution and evaluates the remainder of each original cubic on each entire monic \(Y\)-relation over \(\mathbb Q[g]/(f)\); all remainders are zero. These are identities of full algebras, not tests at selected roots. This recovers exactly the two scalar cubic equations on the finite carriers, not all order conditions.

For the real count, rational Sturm sequences isolate each diagonal root; the two same-phase base factors are coprime. In the quadratic cases the discriminant \(s^2+4np\) has no zero anywhere in the printed isolating interval and is positive at its rational endpoint. Thus the two recovered real roots are genuinely distinct, unlike a count of algebraic multiplicities. The [archived square witness](../sdirk-eight-nine-chain-lost-nine-pooled-squares/README.md) is used to cross-check the normalized clock presentation, not as a Lean assumption.

## Replay

From this packet in the canonical checkout:

~~~sh
python3 -B direct.py | cmp - direct-exact.txt
python3 -B generate.py | cmp - generator-exact.txt
python3 -B replay.py plan --repo ../../../ | cmp - closure.txt
python3 -B replay.py run --repo ../../../ --lean "$LEAN_BIN" \
  --mathlib-path "$MATHLIB_PATH" --build "$EMPTY_BUILD" | cmp - native-exact.txt
~~~

The first command needs only the Python standard library; the second uses python-flint 0.9.0. Native source and independent consumer were checked using Lean 4.36.0, one process per source with a 30-second hard limit; eleven fresh endpoint reports use only standard Lean axioms. The integer identities and the forward physical restriction are native. The scalar converse and real root count are separate exact script replays.
