# Original real DIRK14 M6 (1,1): identical marked pairs in 0+0 double AAR

**Exact scoped theorem.** In an original real ordinary lower triangular width-19 order-14 tableau with full E11 and the M6 double gain, restrict to the node-local constant-forward (1,1) [cleanless three-shared chart](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md), j=3. The two actual retained orientations cannot each begin with two distinct marked heads and then one regular head (AAR) if their observed marked label sets coincide. This excludes this slice at the third actual head and imposes no hypothesis about the two kinds of fourth or any unmeasured amplitude.

## 1. Two genuine pair products, with the missing cubic cancelled

Use the literal chronology and duplicate compensation of the [raw boundaries](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md) and [two-sided low bank](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md). The fifteen retained head representatives are raw rows 3 through 17; the single actual duplicate keeps its earlier-forward representative. The retained triangle agrees with the original advance on E6→E7. The [formal clean cross-primitive](../dirk14-m6-one-one-node-local-constant-three-shared-three-three-exclusion/README.md) gives the common cut: all three first appearances precede all three second appearances in either direction. In particular these first two marks in each bank have distinct labels. The observations at a common label are the two **different actual amplitude classes**, not two reads of one class. The true inverse scalar sources are ordinary class sums, not assumptions on individual raw weights.

Use x for the forward bank and y=1−x for the reflected bank. In x let the common unordered observed set be {a,b}. In y it is {1−a,1−b}, regardless of the order of the two actual marks. The normalized genuine first-three ratios R/β are the values of the primitive φ(t)=I[t(t−a)(t−b)] in x, and of its analogue ψ in y; I integrates from zero. This is the paid low commutator of the [true AAR profile](../dirk14-m6-one-one-node-local-constant-three-shared-four-zero-exclusion/README.md) §§1,4, with actual third regular clock z=−ab(a+b)/(a²+b²−4ab) in x and the reflected-argument analogue in y. The actual normalizations are calibrated at the **third** regular clocks. With W the monic cubic of missing fixed labels in x, write those regular reference ratios as T_x=α W and T_y=α_y W_y where W_y(y)=−W(1−y). Both scalars are nonzero. The six proper fixed roots of D are simple and disjointly split into missing and marked labels; thus W is nonzero at a,b. The measured dimensionless ratios at a are U_a=φ(a)/(α W(a)) and V_a=ψ(1−a)/(α_y W_y(1−a)). The same formulas hold at b.

Let C_s=1/[β_s D′(s)] where β_s is the **fixed** positive Lobatto mass, not the actual bank scalar source. By the genuine signed second-deviation read in 3+3 §3 the two **measured** products must obey

    H = W(a)² U_a V_a / C_a = W(b)² U_b V_b / C_b.

This identity uses the square read in its original paid grade and remains a signed identity; it needs no individual weight positivity. Substitute W_y(1−s)=−W(s) and remove the common nonzero scalar −1/(α α_y). Using φ(a)=a³(2b−a)/12 and ψ(1−a)=(1−a)³(1−2b+a)/12 leaves the necessary equality

    C_b P(a,b) = C_a P(b,a),
    P(a,b) = [a(1−a)]³ (2b−a)(1−2b+a).

The explicit comparison is independent of the missing cubic, both actual orders of the first two marks, and both regular third clocks. It does not assume that the two real banks can be exchanged or that a raw row was permuted.

## 2. Standalone exact check over three split primes

The standard-library replay verifies at each of 1237, 202751 and 202987 that D/429 is monic integral with all six distinct proper roots in the residue field and explicitly reconstructs the factorization. The fixed C_s is computed from the true cardinal weight:

    C_s = s(s−1)/I[t(t−1)D(t)/(t−s)](1).

The denominator is checked nonzero at each root. The replay independently confirms the normalized shifted-Legendre formula C_s D′(s)=56 L₇(s)² there, and independently clears both cardinal-integral denominators when testing the comparison. It verifies all fifteen unordered distinct fixed pairs at each prime. The difference is always nonzero. Every exact fixed root at any place over the chosen prime reduces to one of these six distinct roots; all C_s denominators checked here are units. A characteristic-zero equality of the two actual products would therefore give one of these false residue equalities. No unmeasured clock, coefficient, or projective parameter is reduced. In particular there is no unresolved pure fourth or infinity case in this earlier contradiction.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

No new Lean theorem or unrestricted real stage bound is asserted.
