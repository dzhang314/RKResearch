# The small scalar pencil is paid at either missing end of the nine-edge chain

**Native statement.** Let \(A,b\) over a characteristic-zero field have order at least eight and at most ten stages. Suppose \(A\) is lower triangular with common \(g\ne0\), and a nine-edge path of nonzero strict coefficients ends at an individually nonzero weight. Order its ten original stages as \(p_0,\ldots,p_9\), with actual opening shifts \(t=c_{p_1}-g,\ u=1-g-c_{p_8}\). There is one physical frame for which
\[
 H_{p_3}=0\ \Longrightarrow\ M_{\rm raw}(g,t,u)=L_{\rm short}(g,t,u)=0,
 \qquad
 R_{p_6}=0\ \Longrightarrow\ M_{\rm raw}(g,u,t)=L_{\rm short}(g,u,t)=0 .
\]
Here the lost shift is first in both applications. Each implication is independent of the other head. This transfers the [original physical two-site determinant](../sdirk-eight-nine-chain-delayed-pencils-native/README.md) to two specified scalar word models. There is no assertion of an actual missing head, of a common-root factorization in Lean, or of a nine-edge-path exclusion.

The final native declaration is **RKResearch.Certified.Graded.DepthNine.Frame.original_missing_scalar_pencils**, with the assumptions above and a genuine nine-edge **Steps** hypothesis. The two theorems **front_pencil_eval** and **rear_pencil_eval** identify the physical determinant with the scalar one even before assuming a head loss. No normalization of an output weight or head coordinate is used.

## Original signatures and adjoint signs

Write \(N=A-gI\). On an ordinary column the two primitive actions are \(N\) and \(C-eI\); on an original covector they are \(N^\top\) and \((I-C)-eI\). If \(w\) is an input-first word, let \(w^*\) reverse its letters and send each mark \(e\) to \(1-e\); let \(\epsilon(w)=(-1)^{\#\text{marks}}\). Moving the original signed action across a dot product gives \(\epsilon(w)\) times the ordinary action of \(w^*\). The minus sign is present even on a nonsymmetric tableau. This is proved for linear words, not claimed for pointwise products of arbitrary signed stages.

With \(e=g+u,\ f=g+2u\), the three opposite input-first signatures are \((N,N,N),(N,C-e,N),(N,C-e,C-f)\), denoted \(w_i\). The three head tails \(q_j\) are \((N),(N,N),(N,C)\). Define
\[
 L_{\rm short}(g,t,u)=\det_{i,j}
 \left(\epsilon(w_i)\,\operatorname{oneRead}(g,t,q_j\mathbin{+\!\!+}w_i^*)\right).
\]
The one-sided read starts with the actual two-letter accelerated head, so every added word here has affordable length at most five. Forward these entries are the three actual opposite signatures paired against the three ordinary head tails. Backward the same entries are obtained in transposed order with \(t,u\) exchanged; the determinant is unchanged. The use of \(g+2u\) or \(g+2t\) is justified by the actual second clock in that frame. The separate three-hop two-head scalar \(M_{\rm raw}\) is symmetric by the paid reflected-word identity.

## Exact identification with the integer tables

The native endpoint above uses the scalar word models, not precomputed integer coefficients. There is a separate full rational-polynomial proof in **coefficients.py**: for the dimensionless shifts \(x=t/g,\ y=u/g\), the primitive integer \(M,L\) of the [original three-variable table](../sdirk-eight-depth-eight-adjacent-singleton-rank-pencils/README.md) obey
\[
 8!\,M_{\rm raw}(g,gx,gy)=-g^6 M(g,x,y),\qquad
 (8!)^3 L_{\rm short}(g,gx,gy)=896g^{14}L(g,x,y).
\]
The program evaluates the kernel's actual scalar word recursion over \(\mathbb Q[g,x,y]\) and compares **all** 104 and 298 nonzero original coefficients, respectively, with no interpolation, prime, numerical tolerance or degree assumption. Together with \(g\ne0\) this makes both ordinary primitive cubics necessary for a true missing head. The subsequent split into diagonal factors is not asserted to have been formalized by this packet.

The independent standard-library **direct.py** instead checks 270 literal signed-matrix entries/transposes, and compares the one-ended word recursion against 243 ordinary integrals with the reflected monomial beta weights. Its larger arrays are controls, not claimed to have order eight.

## Replay

From this folder in repository layout, for the full symbolic comparison use python-flint 0.9.0; the direct comparator uses only Python's standard library.
~~~sh
python3 -B direct.py | cmp - direct-exact.txt
python3 -B coefficients.py | cmp - coefficients-exact.txt
python3 -B replay.py plan --repo /path/to/RKResearch | cmp - closure.txt
python3 -B replay.py run --repo /path/to/RKResearch --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build /fresh/empty/output > native-actual.txt
cmp native-actual.txt native-exact.txt
~~~

The independent importer audits eleven public statements. All use only standard axioms on Lean 4.36.0. The source closure has 1,113 modules including this importer. No new source gives a diagnostic. The established, exactly pinned upstream warning is the only one exempted by the cold runner.
