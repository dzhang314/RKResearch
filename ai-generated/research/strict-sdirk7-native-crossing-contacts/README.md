# Native strict SDIRK7: actual grade-six crossing contacts

This packet connects the genuine two-ended phase words to the exact un-deflated \(Q,P\) scalar inputs. It then excludes the raw Z/Z subchart natively and proves the actual clock aliases on both mixed special-spacing contacts. All stage indices are zero-based. No module assumes ordinary order of a reflected tableau.

## 1. The support proof and genuinely paid words

Write \(z=\gamma^{-1}\), \(B=zA\), \(N=B-I\), \(C=\operatorname{diag}(B\mathbf{1})\), and \(Y=zI-C\). At the forward end use the degree-two word
\[
 W_F=p_F N^2+q_F(C-I)(C-(1+u)I).
\]
At the rear use the right action of
\[
 W_R=p_R N^2+q_R(Y-I)(Y-(1+v)I)
\]
on the original row \(b\). The rear action is implemented by transposing each literal operator and reversing composition order. It never divides by a weight. In Z take \((p,q)=(1,0)\), and in A take \((p,q)=(-d(s),3s-2)\). The A proof uses the previously earned actual arithmetic spacing and \(d(s)r=2s(3s-2)\), not a nominal or substituted clock.

The zero-phase forward guard is the raw \(A_{21}=0\); the zero-phase rear guard is the raw \(A_{65}=0\). The latter remains valid regardless of the value of \(b_5\) and cannot be replaced by a formally weighted zero when \(b_5=0\). The A-phase rear guard is the genuine near tap nonzero with \(b_5\ne0\), as in the [native rear phases](../strict-sdirk7-native-rear-phases/README.md). Other off-suffix weights may vanish.

The front word applied to \(\mathbf{1}\) vanishes on rows \(0,1,2\); the rear word applied on the right of \(b\) vanishes at \(5,6,7\). Strict advancement by \(N\) clears one more physical row at the corresponding end. The alternative clock advancements \(C-aI,C-cI\), with \(a\) the literal normalized clock at row 3 and \(c\) that at row 4, clear those same two slots. Thus each of the four row-column pairings vanishes by disjoint support. The paired word has operator degree \(2+1+1+2=6\), so `SDIRKSix.Op.expectation_eq` pays it directly from the original ordinary order seven. The generic lemma `actual_four_supported_expectations` applies to any two supported degree-at-most-two words; `actual_crossing_expectations` binds the actual A/Z choices.

## 2. Coefficient-level arithmetic interface

The scalar model of either degree-two word has coefficients
\[
 (p+q(1+s),\ -2p-(2+s)q,\ p/2+q)
\]
in its own origin variable. In Z this is \(Z(X)=1-2X+X^2/2\), and in A it is exactly the already used \(H_s(X)\). Write \(H,K\) for the two profiles and \(F=(J-I)H,\ G=(J-I)K\) for their own-origin primitive advances. The coefficient beta formula is
\[
 \langle H,K\rangle_j
 =\sum_{i,k} H_i K_k z^{i+k}\frac{(i+j)!\,k!}{(i+j+k+1)!}.
\]
This is precisely the normalized arithmetic interface \(\mathcal I_z[(X/z)^jH(X)K(z-X)]\); the displayed formula has no division by \(z\). The native lemma `crossing_word_beta` verifies the four expectations once for symbolic \(p_F,q_F,p_R,q_R\); no table of phase-specific residues is imported.

Let \(T=\langle H,G\rangle_0=\langle F,K\rangle_0\), \(L=\langle H,G\rangle_1\), \(M=\langle F,K\rangle_1\), and \(S_j=\langle H,K\rangle_j\). The four kernel-checked scalar contacts are
\[
 \langle F,G\rangle_0=0,\quad zL=aT,\quad zM=cT,\quad
 z^2S_2-(a+c)z S_1+acS_0=0 .
\]
The native primitive-transfer lemma proves the displayed equality defining \(T\). Multiplying the last equation by \(T^2\), substituting the two center relations, and cancelling only \(z^2\ne0\) gives
\[
 P=S_2T^2-(L+M)S_1T+LMS_0=0 .
\]
Thus `actual_causal_QP` proves both \(Q=\langle F,G\rangle_0=0\) and \(P=0\), before any content removal or Hermite deflation. The scalar proofs are stated in characteristic zero. They assume neither \(T\ne0\) nor distinct center or border clocks.

## 3. Native finite contacts and correct orientation

The literal Z/Z specialization has \(5040Q=Q_6(z)\) and
\[
 6096384000P=S(z)Q_6(z)-112896R_5(z).
\]
The two small exact identities and an integral Bézout combination of \(Q_6,R_5\) equal to \(245635200\) are verified by Lean. Hence `no_actual_ZZ` excludes the original raw \(A_{21}=A_{65}=0\) characteristic-zero case with no individual weight guard.

Reflection at the scalar level sends \((H,K,a,c)\) to \((K,H,z-c,z-a)\), leaves \(Q,T,P\) unchanged, sends \((L,M)\) to \((T-M,T-L)\), and sends \((S_0,S_1,S_2)\) to \((S_0,S_0-S_1,S_0-2S_1+S_2)\). Therefore `actual_ZA_scalar_contact` and `actual_AZ_scalar_contact` use the same arithmetic \(Q(Z,H_s)=P(Z,H_s)=0\) convention without asserting ordinary order of any reverse method. The complete scalar contacts also transport.

At mixed arithmetic spacing \(s=1\), Lean proves the quartic \(z^4-24z^3+180z^2-480z+360=0\) and earns \(T\ne0\) with a small Bézout identity; the marked center on the A side is \(z-2\) in the Z/A orientation. At \(s=2\) the corresponding quartic is \(z^4-20z^3+120z^2-240z+120=0\), and the center is \(z-1\). The two actual Z/A aliases are \(x_4=x_6,x_4=x_7\) respectively. The A/Z statements reflect just the scalar contacts to obtain the actual \(x_3=x_1,x_3=x_0\) respectively. These are exact necessary geometry, not complete exclusions of the repeated-clock fibers.

## 4. Independent exact companion: the mixed center cannot be zero

`check-mixed-center-nonzero.py` proves the following exact finite arithmetic step, not yet a Lean theorem. If the true mixed \(T=0\), then \(z\ne0\) and the actual contacts force \(L=M=0\). For an arbitrary rear quadratic \(K\), the coefficient rows for \(T,L,M\) have determinant
\[
 -\frac{z^4}{108864000}
 \bigl(z^6-30z^5+390z^4-2760z^3+11160z^2-25200z+25200\bigr).
\]
The actual \(H_s\) cannot be the zero polynomial: if its constant coefficient vanishes then \(s=0\) or \(1\), and respectively its quadratic or linear coefficient is nonzero. Thus the displayed sextic must vanish. But the full \(s\)-Sylvester resultant of the specialized \(T,L\) has \(z\)-degree 26 and is coprime to that sextic over \(\mathbb Q\), with an exact Bézout check. A common finite value of \(s\) makes the full determinant vanish even when a leading \(s\)-coefficient drops. This excludes \(T=0\) on **all true mixed contacts** in characteristic zero, without requiring a previously reconstructed middle clock. Scalar reflection gives the same conclusion in the other orientation.

The remaining mixed spectral fibers, the repeated-clock exits on the exceptional quartics, and the complete A/A arithmetic instantiation are not native here. The previously completed mathematical result and the [one-zero-tap proof](../strict-sdirk7-eight-real-one-zero-tap/README.md) remain separate.

## Replay

Use the pinned caches for the [front/two-ended phases](../strict-sdirk7-native-front-phases/README.md), [rear phases](../strict-sdirk7-native-rear-phases/README.md), and their dependencies. Also build the reviewed `RKCert.ReviewedNative.SDIRKSixWords` module, which imports `RKCert.SDIRK6Elimination`. With these objects and the target object directory on LEAN_PATH, run sequentially:

```sh
for module in SDIRKSevenWordSupport SDIRKSevenLiteralCrossCuts \
              SDIRKSevenScalarCrossContacts SDIRKSevenExactCrossContacts \
              SDIRKSevenMixedSpacingContacts; do
  lean -j1 -M3500 -o "$OBJ/$module.olean" "$module.lean" || exit
done
python3 -B check-mixed-center-nonzero.py
sha256sum -c manifest.sha256
```

The native checks passed cleanly with Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, in one direct thread. The heavier symbolic beta and contact leaves took roughly 28 to 32 seconds each; no large finite receipts are needed. The separate exact SymPy companion took about half a second. The reported Lean theorems use only the standard axioms.
