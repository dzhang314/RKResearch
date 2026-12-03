# A missing nine-edge head fixes all six taps on its own four-row block

Let \(K\) be a field of characteristic zero. Suppose the actual tableau \(A,b\) has order at least eight, at most ten stages, a lower triangular matrix with common nonzero diagonal \(g\), and a nine-edge strict path ending at a nonzero weight. Write \(p_0,\ldots,p_9\) for its original rows, \(t=c_{p_1}-g\), \(u=1-g-c_{p_8}\). The two heads below are the actual accelerated forward and signed heads, not test shifts.

**Forward.** If \(H_{p_3}=0\), every one of the six entries \(A_{p_i p_j}\), \(0\le j<i\le3\), equals \(t\).

**Reverse.** If \(R_{p_6}=0\), the four individual weights \(b_{p_6},\ldots,b_{p_9}\) are all nonzero, and
\[
 b_{p_i} A_{p_i p_j}=u b_{p_j}\qquad(6\le j<i\le9).
\]
No other output weight is required to be nonzero. These are independent conditional statements in the same physical frame; neither assumes a loss at the opposite end. They apply also to the three nonconsecutive taps of each block.

The formal endpoint is **RKResearch.Certified.Graded.DepthNine.original_missing_blocks**:
~~~lean
(o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
(ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
  ∃ F : Frame A b g,F.Ends ∧
    (F.frontHead (F.spine.node 3)=0 → F.CompleteFront) ∧
    (F.rearHead (F.spine.node 6)=0 → F.CompleteRear)
~~~
The two conclusions do not by themselves exclude either missing head, a nine-edge path or a width-ten tableau.

## Calculation on the original four sites

Use \(M=N=A-gI,\ h=c-g,\ z=\mathbf1\) forward and \(M=N^\top,\ h=1-g-c,\ z=b\) in reverse order. Write \(x\) for the oriented opening shift (respectively \(t,u\)). By the [preceding native missing-shift theorem](../sdirk-eight-nine-chain-missing-shift-ratios-native/README.md), \(x=g\) or \(2g\), and the four oriented clock shifts are \(0,x,2x,3x\). The seed is \(Mz=hz\). We work with the actual six oriented scalars \(a_{ij}\), so in reverse \(a_{ij}=N_{p_{9-j}p_{9-i}}\); no signed tableau or inverse weight is introduced.

Put \(Y=M^2z,\ L=M(h^2z),\ S=g^2(3x-2g)\), and \(K=4xg^2-(g^2+2gx-x^2)(2g-x)\). At either permissible shift, \(S\ne0\), \(K=2S\). The two computed head zeros at oriented rows 2 and 3 now give \(Y_2=x^2 z_2,\ Y_3=3x^2 z_3\). Row 1 of the seed gives \(a_{10}z_0=xz_1\). From \(Y_2=x a_{21}z_1\) and the seed at row 2 one gets both \(a_{21}z_1=a_{20}z_0=xz_2\).

At row 3,
\[
 Y_3=x a_{31}z_1+2x a_{32}z_2,\qquad
 L_3=x^2 a_{31}z_1+4x^2 a_{32}z_2 .
\]
The original cubic is \(2L_3=a_{32}Y_2+3xY_3\). Combining the three identities gives \(3x^2(a_{32}z_2-xz_3)=0\). Since \(x\ne0\), this yields the last consecutive product, then \(a_{31}z_1=xz_3\) by the \(Y_3\) equation, and \(a_{30}z_0=xz_3\) by the seed. Forward \(z=\mathbf1\); in reverse the consecutive taps and terminal \(z_0=b_{p_9}\) are nonzero, so the three consecutive product equations successively prove \(z_1,z_2,z_3\ne0\). At no step do we divide by an interior weight, a skipped tap or an unrelated weight.

## Replay

The independent exact control evaluates literal strict matrices with rational entries. Of its 400 oriented windows, 144 include a zero interior seed; 104 satisfy all original local equations and all six conclusions. A second family checks both orientations on 72 literal ten-row arrays, including all six unrelated weights zero. The fixtures have specified local equations and are not asserted to have full order eight.

~~~sh
python3 -B direct.py | cmp - direct-exact.txt
python3 -B replay.py plan --repo /path/to/RKResearch | cmp - closure.txt
python3 -B replay.py run --repo /path/to/RKResearch --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output > native-actual.txt
cmp native-actual.txt native-exact.txt
~~~

The separate consumer audits seven declarations on Lean 4.36.0 with only the three standard axioms. The cold replay uses one compiler, a 30-second cap per module, and no project objects in the Mathlib search path. Both new proof files and the consumer passed without diagnostics. The one inherited warning is accepted only for its already-pinned ancestor source and exact output.
