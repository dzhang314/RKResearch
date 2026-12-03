# Noncancellation at the actual middle doubleton

Over any characteristic-zero field, suppose a strict common-diagonal lower-triangular tableau has order at least eight, at most ten original rows, and no increasing nine-edge dependency path ending at a nonzero output weight. In **any attained cover with the extra row placed at level 4**, each of the following is nonzero:

* the **whole** two-hop entry (N²)ₖⱼ between the singleton original levels 3 and 5;
* the two-ended sandwich WN²U at the physical opening on each side;
* the actual mass bᵀN⁸1, with the original b and N=A−gI.

The first is the sum of both path contributions, not just a nonzero edge product. This proves noncancellation, not nonexistence of a central placement. It makes no assertion about a doubleton at a different level, a nine-edge path, or the equality of the two middle clocks. Individual output weights may vanish.

The [preceding native result](../sdirk-eight-depth-eight-central-cancelled-four-reads-native/README.md) supplies exactly the four equations of CentralPower.System if the two-hop entry cancels. They are the two third-degree head equations L(g,x)=L(g,y)=0 and the two true symmetric forms phi2(g,s,p)=phi3(g,s,p)=0, with s=x+y, p=xy and g nonzero. Neither opening is an arbitrary polynomial-fit parameter. The current theorem rules out these four *original* scalar equations jointly. No physical parameter is specialized modulo a prime.

## Finite affine calculation

Write L(g,z)=h+az+bz²+cz³. The letters h,a,b,c in this section are univariate integer polynomials in g, not the stage weights. Each phi is a polynomial of total degree at most three in s,p. The native kernel and Python source contain its coefficients in lexicographic order.

* **Distinct x,y and c≠0.** Dividing the three ordinary cubic differences by the proved nonzero x−y gives cs²=cp−bs−a, csp=h−bp and cp²=hs+ap. These relations turn multiplication by cs and cp into explicit operations on affine rows in (1,s,p). Reduce c² phi3 and c² phi2 to affine rows, dividing only the genuine factors −8g²c and 16g² respectively. Let r,t denote the resulting rows. The three-row minors formed with (r,t,cs·r) and (r,t,cp·r) must vanish, because the common evaluation vector starts with 1, independently of the row rank. Over Z[g] the gcd of their rationally primitive forms is g²c² up to sign; after removing that factor the degrees are 23 and 22.
* **Repeated x=y and c≠0.** In (1,x,x²) reduce c⁴ phi3(g,2x,x²) and c⁴ phi2(g,2x,x²) with the true cubic. Remove the same two earned factors. Here the two minors use cx·r and cx·t. Their only common primitive factor is g²c⁷, and the strict cofactor degrees are 30 and 36. No x−y or discriminant is divided out on this branch.
* **Distinct x,y and c=0.** The original differences now give bs=−a and bp=h. In b³ phi2, substitute these two equalities homogeneously; the resulting univariate degree-23 polynomial is Bézout-coprime to c. The native substitution does not divide by b.
* **Repeated x=y and c=0.** Reduce b⁵ phi2(g,2x,x²) by the true quadratic h+ax+bx² to a linear row z+t x. This row and its bx multiple have a vanishing two-by-two determinant. Its degree-81 univariate polynomial is Bézout-coprime to c. Again no division by b or by either row component is needed.

For the two regular cases the kernel verifies unlocalized integer combinations of the actual minors with targets M g²c² and M g²c⁷, where M is a nonzero positive integer. For the two leading-zero cases the combination of c and the computed scalar is a positive integer itself. Their scale bit lengths in the order above are 103, 197, 20 and 78. These identities, and each coefficient of every reduced row, are checked inside Lean by injective signed integer polynomial packing. No modular gcd, degree-preserving reduction, numerical embedding or positive-weight hypothesis is needed.

## Replay

With S the canonical ai-generated/lean/RKCert/ReviewedNative directory:
~~~
python3 -B arithmetic.py | cmp - arithmetic-exact.txt
python3 -B generate.py --check "$S" | cmp - generation-exact.txt
python3 -B direct.py --sources "$S" | cmp - direct-exact.txt
python3 -B replay.py plan --repo "$REPO" | cmp - closure.txt
python3 -B replay.py run --repo "$REPO" --lean "$LEAN436" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" --build "$NEW_EMPTY_DIR" > actual.txt
cmp actual.txt native-exact.txt
~~~
The arithmetic and generator use python-flint; the independent direct comparison additionally uses SymPy. Rather than replaying the three-coordinate reductions in a different order, the direct route reconstructs the literal rooted words and eliminates both independent ratios using full characteristic-zero resultants. Its two primitive polynomials have degrees 138 and 150 and exact common divisor g²⁴. It also independently tests the frozen regular affine rows using the third root and Vieta. The known inherited warning and tactic hint live in earlier pinned sources; all new files are warning-free. The native endpoint connects the scalar obstruction to actual stage coordinates.
