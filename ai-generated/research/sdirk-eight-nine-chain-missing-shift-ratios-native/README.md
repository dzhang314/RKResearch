# A missing fourth-stage head forces its own opening ratio to be one or two

**Native theorem.** Suppose \(A,b\), over a characteristic-zero field, have order at least eight and at most ten stages. The matrix is lower triangular with common diagonal \(g\ne0\). Suppose a nine-edge path of nonzero strict coefficients ends at an individually nonzero output weight. It exhausts the ten physical rows in chronological order \(p_0,\ldots,p_9\). Set \(t=c_{p_1}-g,\ u=1-g-c_{p_8}\). With the genuine forward and signed heads \(H,R\) in this frame,
\[
 H_{p_3}=0\quad\Longrightarrow\quad t=g\ \text{or}\ t=2g,\qquad
 R_{p_6}=0\quad\Longrightarrow\quad u=g\ \text{or}\ u=2g .
\]
The first implication assumes nothing about \(R_{p_6}\); the second assumes nothing about \(H_{p_3}\). Both hold in the same frame. Separately, the respective loss implies \(c_{p_3}-g=3t\) or \(1-g-c_{p_6}=3u\), before splitting the ratios. Neither head is a trial polynomial.

The final public declaration is **DepthNine.original_missing_shifts** under **RKResearch.Certified.Graded**. Its signature, with implicit field, tableau and diagonal parameters, is
~~~lean
(o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
(ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
  ∃ F : Frame A b g,F.Ends ∧
    (F.frontHead (F.spine.node 3)=0 → F.t=g ∨ F.t=2*g) ∧
    (F.rearHead (F.spine.node 6)=0 → F.u=g ∨ F.u=2*g)
~~~

This is the local part of the [separate original proof of individual head visibility](../sdirk-eight-depth-nine-both-heads-live/README.md). The earlier native [joint-delay obstruction](../sdirk-eight-nine-chain-joint-delay-impossible-native/README.md) already prevents simultaneous losses. Neither implication here asserts the head is actually lost or actually live. The [entire-algebra separators](../sdirk-eight-depth-nine-delayed-head-rational-certificates/README.md), and any later exclusion of a nine-edge path, are not invoked by this native result. No exact-depth-eight placement or stage minimum is settled here.

## Why a missed coordinate fixes the fourth clock

Orient the first four sites toward the interior. Write \(M\) for the actual strict operator, \(h\) for the clock minus \(g\), and \(z\) for the starting vector. Forward these are \(N=A-gI,\ c-g,\mathbf1\); in reverse they are \(N^\top,\ 1-c-g,\ b\) in reversed physical order. There is no normalized reverse tableau or assumption that all weights are nonzero.

The missed head starts at the fifth oriented site and is nonzero there by the previously checked five-site obstruction. The true forward or signed Volterra operator \(Q\) has triangular diagonal \(-g^2\). The three vectors \(Qz, QMz, QM^2z\) have consecutive pivots at sites \(0,1,2\), using only \(z_0\ne0\) and the true consecutive taps. The image of the missed head is nonzero and invisible at the first four sites. These four vectors and the grade-four commutator
\[
 f=2M(hM^2z)-M^2(hMz)-hM^3z
\]
belong to the same signed or ordinary space of dimension at most four. The first three components of \(f\) vanish. A nonzero fourth would produce four coordinate pivots detecting every vector in the space, in contradiction to the invisible vector. Keeping all six possible strict taps gives \(f_3=(2h_2-h_1-h_3)M_{32}M_{21}M_{10}z_0\). Hence \(h_3=2h_2-h_1=3t\), with \(t\) now the shift at the chosen end. The two true spaces and their membership proofs are separate. A pointwise signed product law was not inferred from an ordinary order condition.

## Original cubic and local elimination

The original cubic identities give \(Mz=hz,\ 2M(h^2z)=M^3z+hM^2z,\ g^2hD=BMD\), where \(D=g^2z+2ghz+2M^2z-h^2z\) and \(B=g^2+2gt-t^2\). Forward, \(p_1\) is the actual first departure: \(c_{p_0}=g\) and \(c_{p_1}\ne g\). In reverse, use the signed law for the original \(b\) at the true sink and its neighbor. Both local head expressions are proved equal to the original \(H,R\).

For readability take \(n=M/g,\ x=t/g,\ \beta=1+2x-x^2,\ s=3x-2,\ K=4x-\beta(2-x)\). Put \(k=n_{32},\,Y=n^2z,\ a=kz_2,\ y=Y_3,\ Z=z_3,\ e=kY_2\). Two physical head zeros and two cubic rows give
\[
 Ke=2sx^2a,\quad Ky=6sx^2Z,\quad xy=4x^2a-e,\quad
 24x^2(2x-1)Z=[3x(4+\beta)-4\beta]y-3\beta e .
\]
An exact polynomial combination leaves \(2x^3(x-2)(x-1)^2 e=0\). Here \(e=n_{32}n_{21}n_{10}z_0\ne0\) and \(x\ne0\). The native transfer also reads the raw dimensionful window directly and relates it to this calculation using only \(g\ne0\). It does not divide by \(K,s,\beta,z_2,z_3\), an interior weight, or a skipped tap.

## Replay

The independent standard-library comparator checks the entire four-residual identity by coefficient convolution, then evaluates original strict matrices. Its 360 rational controls impose the physical seed but not order eight; there are 75 zero second and 120 zero third interior entries. It tests the commutator separately at arbitrary clocks. Eighteen further local examples at the two surviving ratios satisfy the original four-site equations; none is a whole-tableau witness.

~~~sh
python3 -B direct.py | cmp - direct-exact.txt
python3 -B replay.py plan --repo /path/to/RKResearch | cmp - closure.txt
python3 -B replay.py run --repo /path/to/RKResearch --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output > native-actual.txt
cmp native-actual.txt native-exact.txt
~~~

The separate consumer imports the actual physical result and the normalized scalar route. Its 13 public endpoints use only the three standard axioms. The cold replay covers 1,032 source files, uses no project objects from the supplied Mathlib path, and allows only 30 seconds per source and one Lean process. No newly introduced source has any diagnostics.
