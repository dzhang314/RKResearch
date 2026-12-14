# Exact explicit order 15 in 37 stages over local rings

The [38-stage construction](order-15-factorial-38/README.md) uses
15 quadrature sites. To save one stage, fix the first 13 sites
and choose a fourteenth so that the rule still integrates every
polynomial of degree at most 14. Work over the rationals and put
\[
 Q(v)\coloneqq\prod_{a\text{ fixed}}(v-a),\qquad
 \mu(f)\coloneqq\tfrac12\int_{-1}^1 f(v)\,dv. \tag{1}
\]
Interpolation already gives exactness through degree 13. The one
additional condition is that the monic nodal polynomial have
zero mean. Thus choose
\[
 x\coloneqq \frac{\mu(vQ)}{\mu(Q)}. \tag{2}
\]
For the fixed sites take \(j/6\), \(-6\le j\le8\), omitting
either \(3,4\) or \(1,5\) from the integer labels. The two choices
give \(x=214423/2568674\) and \(x=317714/17793\), respectively.
This leaves seven live samples for seven unknowns. The forward
and reverse matrices are unchanged.

The [replay](verify_projected_pair.py) pins both generated hashes
and common denominators and checks every rooted order condition by
[exact graded spans](AUGMENTED-SPANS.md). At order 16 the tall tree
has normalized defect \(-491920/3\); a root with six leaves and a
nine-vertex bush has defect \(-3008807/259044065280\). The numerators
are coprime. Both methods therefore have exact order 15 whenever
their coefficients specialize to a nonzero ring.

The denominator gcd is \(1306887671100211200000\), dividing
\((15!)^4\). As in the [other denominator pairs](FACTORIAL-ORDERS-13-14.md),
37 stages suffice in every admissible local ring, including every
field, and in finite characteristic by the Chinese remainder theorem.
This does not establish 37 stages over all rings inverting \(15!\).
The result is an exact arithmetic upper bound, not a Lean certificate
or an improvement to the smaller real bound.

~~~sh
python -B verify_projected_pair.py --order 15
python -B projected_middle.py 15 --grid 1
python -B projected_middle.py 15 --grid 2
~~~
