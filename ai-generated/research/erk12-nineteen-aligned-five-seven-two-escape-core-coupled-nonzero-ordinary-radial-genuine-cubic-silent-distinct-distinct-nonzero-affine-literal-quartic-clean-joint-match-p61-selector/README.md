# Held quartic match gate on the 35 paid clean residue roots

**Held, not executed.** Work only on the four paid factor wires in the [accepted lower and trace receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-quartic-clean-lower-trace-p61-selector/receipt.txt): degrees \(1,7,10,17\), total 35. These are exact reduced coordinates of the original lower polynomials \(H,I,U,\Pi,\Theta\) and nonzero quadratic reverse trace \(\mathcal E\) in the named residue fields. Keep the genuinely nonzero affine quotient, actual double \(X_{15}=X_{16}\), original unlinked lower profile, and the physical zero-newest-tap/Hermite ingress of the [unordered quartic pair theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-unordered-root-pair-projection/README.md). The \(3c01\) lower failure stays OPEN and is not diagnosed here; nor are the initial exceptional, old-square-drop or other scale branches sampled. No old Chart solve, original R projection, partner-line solve or tail recovery is run.

## Coefficient proof, finite trace and collapsed pairs

The [original fixed-pair match identity](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-prefix-match/README.md) gives \(Z_0=\Theta/(X-2)\bmod P\), \(\Pi_8=\Pi(X^2-SX+m)\), and the canonical
\[
 C_6^*=\frac{\Pi_8-H\,\operatorname{rem}_{I}(H^{-1}\Pi_8)}{I}\pmod P.
\]
The two required inverses are unit in the received fields by the genuine lower and fixed-marker guards. Compute the three responses of the linear operator on \(\Pi X^2,-\Pi X,\Pi\), checking exact division and degree \(\le6\). If \(\rho=1-t\xi\) is the actual reverse match, the necessary quintic coefficient rank is at most three on the four columns
\[
           (C_6^*,-H,-XH,B(\rho)),\qquad
 B(\rho)=-Z_0\frac{P(X)-P((1-\rho)/t)}{X-(1-\rho)/t}\pmod P .
\]
This uses the *polynomial* divided difference, not a new inverse at the proposed clock. Thus all five four-row minors give affine expressions in \(S,m\) of degree \(\le4\) in \(\rho\); the last-column expansion sign is \((-1)^{i+3}\) in zero-based row \(i\). Rank loss is included.

Recheck the received lower degree and coprimality properties and recompute the **fixed** marker/trace normalization only: \(D=\operatorname{monic} P(Z/t)=D_5(Z)/132\), \(T_0=t\Theta(Z/t)=(Z-1)\Psi(Z)\), and
\[
 C(Z)=\operatorname{rem}_{D}((1-Z)^3(Z-2t)H(Z/t)/T_0(Z)).
\]
The separate paid fixed inverses and the \(Z-2t\) factor of the lower receipt are preserved; the full literal \(\mathcal E\) coefficient read from \(C(1-y)\) must match the supplied wire. A true quadratic trace with a unit leader at this place has no residue infinity and makes actual \(\rho\) integral. For each of the four factors use the monic squarefree finite part of its exact degree-two trace; this retains every geometric trace root, including an originally repeated one. Any mismatch or degree/leader failure is OPEN, not an exclusion by a different trace.

At the common extending place both actual stage-11/12 roots are integral by their true monic \(U\), and their actual monic quadratic divides \(U\) before specialization. Thus if both actual distinct clocks reduce to the same \(a\), \((X-a)^2\) still divides the reduced monic \(U\). On the companion multiplication operator in the quartic quotient, use the two commuting exterior-square sum and product operators. For distinct reduced values take the left wedge of evaluations; for a collapsed pair use \(\operatorname{ev}_a\wedge\operatorname{ev}'_a\), well defined by this multiplicity. They are nonzero joint eigenforms with actual reduced eigenvalues \(S,m\); in the collapsed case the extra term from differentiation of \(Xf\) wedges with the same evaluation and vanishes. Tensor with evaluation at the actual trace root. The resulting nonzero **left** functional over the common residue extension must kill the image of each of the five minor operators. Full horizontal row rank (maximum 12, or 6 if the trace radical is linear) therefore contradicts an actual match. A non-full rank is only necessary remaining support. This is the same [independently checked typed rank engine](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-literal-midpoint-nonzero-trace-joint-match-selector-typed-coefficients/README.md) as the midpoint, but the midpoint cancellation and coefficient rebuild are **not** used.

## Fixed input and caps

Authenticate the exact lower receipt, four field presentations and its explicit \(3c01\) OPEN line. Reuse only the pinned fixed-field algebra types and typed compound/rank helpers, without calling another selector. The supplied coefficient wires are in ascending order in their original field generator; also compare the fixed \(P,\Theta\), check actual old-cut shape and recheck the reverse normalization. Exactly four tested fields, degree at most 17, rank target at most 12, and no factor/pair/scale scan. CPU 20 seconds soft/22 hard, 768 MiB, 30 seconds wall. On failure the affected factor remains OPEN.

    sha256sum --strict -c SHA256SUMS
    sha256sum --strict -c JOIN_INPUTS.sha256
    timeout -k 2s 30s python -B replay.py
