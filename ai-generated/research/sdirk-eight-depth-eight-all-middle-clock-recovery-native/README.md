# Two recovered stage clocks at every attained middle placement

Let \(A\) be lower triangular on at most ten original stages over a characteristic-zero field, with common nonzero diagonal \(g\). Suppose \((A,b)\) has rooted-tree order at least eight and has no nine-edge strict path ending at a nonzero component of \(b\). The [original height theorem](../sdirk-eight-depth-eight-physical-five-flags-native/README.md) supplies an eight-edge spine and its two actual opening shifts. Keep that same spine and shifts throughout.

**Native theorem.** In every height-eight cover allowed by the two true heights of the extra stage, if its doubled level is 3, 4, or 5, the same scalar denominator \(D=RN^2H\) is nonzero. Here \(N=A-gI\), \(H\) is the accelerated ordinary input and \(R\) is the accelerated signed row built from the literal \(b\). Both designated original stage clocks equal their respective uncentered numerator divided by \(D\). For doubles 3, 4, 5 the recovered singleton levels are respectively \((4,5),(3,5),(3,4)\). The two clocks need not be distinct. The corresponding cleared mixed-clock identity holds simultaneously. No individual weight is divided out. This does not assert that a middle placement is attained, exclude a placement, or treat a nine-edge path.

## Why a strict hop of the accelerated head must be visible

First forget the stage count, spine and common diagonal. Take **any width**, order-eight data, \(g\ne0\), and a valid strict-height profile for \((A-gI,b)\) with maximum level \(h\). For every trial shift \(t\), \(NH(t)\) cannot be supported on the last three levels (more precisely, it cannot start at level \(k\) when \(h<k+3\)). Dually, \(R(t)N\) cannot end at level 2. These are separate public native endpoints.

Write the scalar letters in *input-to-output* order. On admissible word readings, \(N\) acts as \(J-gI\), \(Jf(x)=\int_0^x f(s)\,ds\), and an uncentered clock \(C\) multiplies by \(x\). For a one-ended accelerated trial let \(T(w)\) denote the scalar reading. Sliding across three strict letters gives
\[
 T(NNNNC)-T(NCNNN)=3\bigl(T(N^5)+2gT(N^4)+g^2T(N^3)\bigr).
\]
If \(NH(t)\) were confined to the last three levels, three more strict hops carry it beyond all levels. Thus both marked readings and \(T(N^4),T(N^5)\) vanish, and the displayed identity forces \(T(N^3)=0\). For a putatively confined \(R(t)N\), start from the actual unit input, reverse the words and reflect the marked clock; an uncentered mark becomes the factor \(1-C\) with its signed convention. The same four scalar zeros follow. The last three tall readings cannot all vanish: their vanishing would satisfy all three homogeneous equations of the [existing original one-ended obstruction](../sdirk-eight-depth-eight-one-ended-loss-impossible-native/README.md). A second exact polynomial check using just the three tall readings is given below.

## Why this prevents either off-centre cancellation

Write \(W(w)\) for the two-ended scalar reading. The identities used below are identities of *paid scalar readings*, **not** commutator identities of arbitrary matrices \(A,C\).

* **Double 3.** Both 4 and 5 are singleton. The signed row is zero past 5 and its entry at 5 is nonzero by the existing one-ended obstruction. Therefore \((RN)_4=R_5N_{54}\ne0\). Since \(D=(RN)_4(NH)_4\), its vanishing would make \(NH\) start at 5. Against a row ending at 5 this gives \(W(N^2)=W(N^3)=W(NCN)=W(NNC)=0\). Sliding the final clock,
  \[
  W(NNC)-W(NCN)=W(N^3)+2gW(N^2)+g^2W(N),
  \]
  gives \(W(N)=0\). But now \(W(N)=R_5(NH)_5\), so \(NH\) would start at 6, on the last three levels. This is impossible by the width-independent theorem.
* **Double 5.** Both 3 and 4 are singleton. \(H\) starts at 3 with \(H_3\ne0\), hence \((NH)_4=N_{43}H_3\ne0\). If \(D=0\), then \(RN\) ends at 3. The other scalar slide, \(W(NCN)-W(CNN)=W(N^3)+2gW(N^2)+g^2W(N)\), gives \(W(N)=0\). Now \((RN)_3H_3=0\) would confine \(RN\) to levels through 2, again impossible.

The [central noncancellation proof](../sdirk-eight-depth-eight-central-original-noncancellation-native/README.md) is invoked separately only at double 4. The three denominator-free clock identities were already paid for the actual two singleton stages; the new conclusion permits division in all three attained placements. This native proof replaces the [longer original off-centre resultant argument](../sdirk-eight-depth-eight-offcentre-original-noncancellation/README.md) without using that argument as a kernel premise.

## Replays

The independent standard-library check integrates the actual accelerated polynomial and computes the three **fixed, padded** \(6\times6\) Sylvester determinants for the third, fourth and fifth tall readings. Set \(x=t/g\). The normalized head \(H(g,gx)/g^3\) has \(g\)-degree at most two and \(x\)-degree at most three: its two multipliers are \(3x-2\) and \(4x-(1+2x-x^2)(2-x)\). Each further \(J-gI\) adds at most one to the \(g\)-degree. Thus a determinant for readings \(j,k\) has degree at most \(3(j+2)+3(k+2)\le39\); 41 full integer evaluations reconstruct it, even if specialized degree drops. The three primitive resultants have degrees \(25,28,31\) and exact common gcd \(g^4\), so they give another characteristic-zero proof that the three tall readings cannot all vanish for \(g\ne0\). No interpolation point is assumed to be a physical diagonal.

The direct test also checks both clock readings and the mixed identity on 480 literal matrix fixtures, including retimed extras, zero weights and collided clocks. Independent perturbed heads enforce the two successive losses in each orientation: these give genuine support-only counterexamples to using the scalar slide as an identity of arbitrary matrices. The fixtures are not assumed to satisfy order eight.

~~~
python3 -B direct.py | cmp - direct-exact.txt
python3 -B replay.py plan --repo /path/to/RKResearch | cmp - closure.txt
python3 -B replay.py run --repo /path/to/RKResearch --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output > native-actual.txt
cmp native-actual.txt native-exact.txt
~~~

The 4.36.0 consumer checks twelve public endpoints, with only the three standard axioms. The existing warning and tactic hint of original ancestors are retained verbatim in the cold transcript; no new source or consumer has any diagnostic.
