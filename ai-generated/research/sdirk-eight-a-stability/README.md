# Eleven stages suffice for A-stable strict SDIRK of order eight

**The minimum is 11 over the reals.** Exactly two of the twelve real
conjugates of the established 11-stage tableau are A-stable. Neither
is L-stable, and the ten others are not A-stable. This does not rule out
L-stability of a different 11-stage tableau.

## The two tableaux

Use the [literal coefficient reconstruction](../sdirk-eight-field-density/README.md#recover-the-three-field-generators-from-actual-entries)
with the exact choices below. Write \(\xi\) for the last quadratic root
(called \(c\) in that reconstruction, not the vector of abscissae).
Every table entry is an open isolating interval; the displayed decimals
are exact rational endpoints.

| Parameter | First tableau | Second tableau |
|---|---|---|
| Cubic root \(s\) | (2.294280, 2.294281) | (2.294280, 2.294281) |
| Quadratic root \(t\) | (0.476179, 0.476180) | (0.476179, 0.476180) |
| Last quadratic root \(\xi\) | (1.089116, 1.089117) | (3.627220, 3.627221) |
| Common diagonal \(\gamma=2/(1+3s)\) | (0.253715, 0.253716) | (0.253715, 0.253716) |
| Stability limit at infinity | (−0.945416, −0.945415) | (−0.936421, −0.936420) |

The defining polynomials and rational-function formulas are those of the
[degree-twelve coefficient field](../sdirk-eight-field-density/README.md).
Evaluating the same formulas at an embedding preserves all rooted-tree
order conditions of the [existing literal witness](../../lean/evidence/reviewed-native-sdirk118-witness-20261125/README.md).
The replay independently encloses a nonzero order-nine chain residual
for every branch, so the order is exactly eight. The
[stage lower bound](../sdirk-eight-coefficient-domain-transfer/README.md)
rules out ten or fewer stages without any stability requirement.

## Stability proof

Let \(z\) be the complex stability variable and let
\(U=(A-\gamma I)/\gamma\), which is strictly lower triangular.
Put \(u=\gamma z\). The nilpotent expansion gives
\[
 R(z)=\frac{P(u)}{(1-u)^{11}},\qquad
 P(u)=(1-u)^{11}+\sum_{k=1}^{11}
 \frac{\mathbf b^{\mathsf T}\! U^{k-1}\mathbf 1}{\gamma}
 u^k(1-u)^{11-k}.
\]
For \(y\ge0\), set
\[
 H(y)=(1+y)^{11}-P(i\sqrt y)P(-i\sqrt y).
\]
The product is even as a polynomial in \(i\sqrt y\). The coefficients
of degrees zero through four in \(H\) vanish exactly because
\(R(z)=e^z+O(z^9)\) and \(R(z)R(-z)\) is even. For each selected
tableau the replay proves every coefficient of degrees five through
eleven strictly positive by outward-rounded rational intervals.
Consequently \(|R(ix)|<1\) for every real \(x\ne0\), and \(R(0)=1\).

The only possible pole is the positive real number \(1/\gamma\).
The rational function has a finite limit at infinity; for both selected
tableaux its modulus is less than one by the intervals above. For all
sufficiently large radii the semicircular boundary in the left
half-plane therefore has modulus less than one. Applying the maximum
modulus principle to the corresponding half-discs proves A-stability.
The two limits are nonzero, so neither tableau is L-stable.

The real existence and stage minimum also hold over any real closed
field with A-stability expressed as a squared-modulus inequality for
pairs of field elements on the left half-plane. After clearing
denominators this is a first-order statement over ordered fields,
including nonvanishing of the denominator there, so it transfers by
completeness of real closed fields.

## Exact replay

```sh
sha256sum -c SHA256SUMS
node replay.js | diff -u expected.jsonl -
```

The script isolates the three cubic roots by integer bisection,
uses the exact quadratic formulas at the next two levels, verifies
every reconstruction denominator is nonzero, and computes all
enclosures using outward-rounded BigInt arithmetic. The transcript
lists endpoints multiplied by one million. For each rejected branch
it gives an explicit imaginary-axis argument (`x=4` or `x=8`)
where \(|R(ix)|^2>1\). A separate direct triangular complex solve checks
the stability function evaluation on four imaginary arguments for
each branch. The selected witness in the original order proof is among
the rejected branches; its squared modulus at \(8i\) exceeds 64.

The stability classification is a written proof with exact rational
interval certificates, not an end-to-end Lean result. The original
order-eight existence proof and the lower bound have the distinct
verification status stated in their links.
