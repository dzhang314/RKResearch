# The actual height-two sum and the five affine suffix masses

Continue the true width-at-most-ten, order-eight nonzero-common-diagonal seven-edge chart over a characteristic-zero field. Heights one and two are each doubled with unequal physical clocks within each pair; the source and the five suffix heights are singleton. If the two second-height clocks are \(s,t\), then \(s+t=a_*(g)\), a fixed degree-41 original-diagonal representative. Put
\[
U(X)=(X^2-4gX+2g^2)(X^2-a_*X+st).
\]
In descending height order the five **individual** masses \(b_iU(c_i)\) equal tabulated \(m_{i0}(g)+st\,m_{i1}(g)\). This is a necessary condition, not a total layout exclusion.

Why the four early factors can be used: the first two clocks satisfy \(X^2-4gX+2g^2=0\) and the next two satisfy the second quadratic. At the source both \(b_z\) and \(d'_z\) vanish; the latter follows from the paid source coordinate and the true signed quadratic's grade-five annihilation. Hence the ordinary quartic quadrature tested at powers 0–3 and the signed quartic against powers 0–1 are six equations on those five original suffix masses. No output weight, clock difference depending on \(s,t\), or mass \(b_i U(c_i)\) is divided out.

For the sum, a tabulated cubic \(P\) equals a linear polynomial times the signed-to-ordinary ratio on the five known clocks. Its first three integral moments against the known donor quadratic are exactly \(0,1,a_*(g)\); the two paid signed reads then force \(s+t=a_*(g)\). For the masses, a monic quartic equals a constant times the same ratio on the five sites. Thus four scalar moments and the signed zeroth moment determine each mass, by genuine five-site cardinal interpolation. Twenty-three kernel-checked congruences modulo \(d_{42}\) supply the two fits, the normalized scalar values, and the two affine coefficient vectors.

`RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared.actual_mass_pencil` is the actual endpoint. The direct original-field comparator uses the earlier full reverse-tap interpolation and its differently normalized free parameter; it reconstructs and compares all ten affine coefficients individually.

**Replay.** From this folder compare the outputs of `python3 -B direct.py --repo REPO` and `python3 -B generate.py EMPTY` to `direct-exact.txt` and `generator-exact.txt`, respectively (python-flint 0.9). Compare every generated file to its literal `ai-generated/lean/RKCert/ReviewedNative` source. `python3 -B replay.py plan --repo REPO` gives `closure.txt`; `run --repo REPO --build EMPTY --lean LEAN --mathlib-path MATHLIB` does a full cold Lean 4.36.0 build and emits `native-exact.txt`. The only inherited warning allowed is individually hashed in the runner. Seven fresh native endpoint checks use standard axioms only.
