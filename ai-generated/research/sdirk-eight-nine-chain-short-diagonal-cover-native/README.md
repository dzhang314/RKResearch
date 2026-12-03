# Four diagonal factors contain every possible delayed head on the nine-edge chain

**Actual-tableau theorem.** Let a lower-triangular tableau \(A,b\) over any characteristic-zero field have order at least eight, at most ten stages and common diagonal \(g\ne0\). Suppose a nine-edge path of nonzero strict coefficients ends at an individually nonzero weight. Write \(p_0,\ldots,p_9\) for the ten stages on the path, \(t=c_{p_1}-g\) and \(u=1-g-c_{p_8}\) for its actual end shifts, and \(H,R\) for its original accelerated column and row. Then
\[
 \begin{aligned}
 H_{p_3}=0&\implies(t=g\ \land\ f_{1,3}(g)f_{1,12}(g)=0)
               \ \lor\ (t=2g\ \land\ f_{2,3}(g)f_{2,12}(g)=0),\\
 R_{p_6}=0&\implies(u=g\ \land\ f_{1,3}(g)f_{1,12}(g)=0)
               \ \lor\ (u=2g\ \land\ f_{2,3}(g)f_{2,12}(g)=0).
 \end{aligned}
\]
The independent implications use the **same original frame**. Outside the four factors both heads and their three-hop coupling are nonzero. The two physical native endpoints are **RKResearch.Certified.Graded.DepthNine.Frame.original_missing_cover** and **both_live_outside**. This is a restriction on head loss, not an exclusion of a nine-edge path, or evidence that any candidate diagonal is realized. No hypothesis about the other stages' weights, the signs of the coefficients, or distinct clocks is needed.

The two cubics are \(105g^3-105g^2+21g-1\) and \(48g^3-72g^2+18g-1\) in shift order \(1,2\). The full ascending integer coefficients of the two degree-twelve polynomials are **pencilTwelve1** and **pencilTwelve2** in the correspondingly numbered **SDIRK8ShortPencilData** files.

## From a physical loss to an unlocalized scalar certificate

The [native shift theorem](../sdirk-eight-nine-chain-missing-shift-ratios-native/README.md) supplies the lost shift \(gx\) with \(x=1\) or \(2\). The [native short pencil](../sdirk-eight-nine-chain-scalar-short-pencil-native/README.md) gives \(M_{\rm raw}(g,gx,gY)=L_{\rm short}(g,gx,gY)=0\), in the lost-first orientation; \(Y\) is the actual other shift divided by \(g\). In the signed case the opposite reading is transposed with the proven signs, not identified with an ordinary nonlinear stage product.

At \(x=1\) the one-sided accelerated scalar read on any continuation word is \(g^4\operatorname{model}(w,2)\); at \(x=2\) it is \(4g^5\operatorname{model}(w,1)\). Factoring these **known nonzero** scalars down the three columns gives the affine matrix with entries \(8!\,\epsilon(w_i)\operatorname{model}(q_j+w_i^*,3-x)\). Its row signatures, tails, mirrors and signed factor \(\epsilon\) are the original ones from the short pencil. Each of the 18 entries across the two matrices and each full \(3\times3\) determinant \(\ell_x\) is proved as a polynomial identity. The four-coefficient sequence \(m_x\) is the already certified integer normalization of \(M_{\rm raw}\) from the [short-face mass modules](../sdirk-eight-depth-eight-short-faces-native/README.md). Only those reusable scalar identities, not a depth-eight geometric assumption, are imported. Thus both \(m_x(g,Y)=0\) and \(\ell_x(g,Y)=0\) hold.

The generator lays out the six coefficient columns of \(m_x,Ym_x,Y^2m_x,\ell_x,Y\ell_x,Y^2\ell_x\). It divides the five-row cofactors by their common polynomial **in** \(\mathbb Z[g]\) to obtain six small coefficients for multipliers \(U_x,V_x\). The proof does not specialize this division: all coefficients in the original, undivided identity
\[
 m_x(g,Y)U_x(g,Y)+\ell_x(g,Y)V_x(g,Y)
    =k_x g^7 f_{x,3}(g) f_{x,12}(g)
\]
are verified by integer convolution. Here \(k_1=14{,}450{,}688\) and \(k_2=22{,}759{,}833{,}600\). Consequently a degree drop in \(Y\), vanishing matrix minor, or specialization of the discarded common cofactor to zero does not create an exception. The inference uses only the field hypotheses, \(g\ne0\), and the two original equations. It does not claim a matrix identity after normalization.

## Separate exact real count

The independent standard-library replay proves the four polynomials are squarefree and pairwise coprime by rational Euclid. For each cubic the Sturm variations at \((-\infty,0,+\infty)\) are \((3,3,0)\); for each degree-twelve polynomial they are \((9,9,3)\). The union therefore contains **18 distinct positive real numbers**, nine per loss shift, with no negative or zero real root. This is a count of the conditional algebraic cover, not of tableaux or of genuine losses; the Sturm calculation is separate from the native characteristic-zero theorem.

## Cold replay

Use the repository layout, Python, python-flint 0.9.0 for deterministic generation, and the repository's Lean 4.36.0 / Mathlib pins for the native audit. The generator checks every generated source against the checkout; to emit instead, run it with **--out /fresh/empty/source**. The separate standard-library comparator reads the integer tables and recomputes all original coefficient contractions, plus 1,080 literal signed elementary integrals over independent abscissa/shift inputs and all four Sturm chains.

~~~sh
python3 -B generate.py | cmp - generator-exact.txt
python3 -B direct.py | cmp - direct-exact.txt
python3 -B replay.py plan --repo /path/to/RKResearch | cmp - closure.txt
python3 -B replay.py run --repo /path/to/RKResearch --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output > native-actual.txt
cmp native-actual.txt native-exact.txt
~~~

The fresh importer audits twelve endpoints with the standard axioms only. Per-source timings and exact compiler logs are pinned in **first-check.tsv** and **native-exact.txt**. No new source emits a diagnostic; the usual exactly pinned public ancestor warning is retained.
