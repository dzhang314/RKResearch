# Original real DIRK14 M6 (1,1), two shared roots: both banks cannot start with two marks

**Exact scope.** In the original real ordinary lower triangular width-19 order-14 tableau, full E11 and M6 double gain E7→E8, take the node-local constant-forward (1,1) **cleanless two-shared** case j=2 of the [exact menu](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md). True P is cubic, the two common proper fixed roots each genuinely double, true P₀ is affine, and the reverse factor L is constant. In at least one of the actual retained orientations a regular head occurs among its first two heads. This rules out the two-shared double-AAR start even if the affine pole is one of the two marked labels. Other two-shared chronologies and the unrestricted real stage bound are not settled.

## 1. A genuine signed product relation with no pole division

Use the notation of the menu: J is the monic quadratic of the two common labels a,b, D=J D₀ with D₀ quartic, P=J P₀ with P₀ genuinely affine, K is the simple numerical head hull, and q is the true lower adjoint, with nonzero constant numerator factor κ from the menu after factoring P₀. L≠0 is the true constant reverse factor. At each actual headed amplitude class let B be its ordinary **class mass**, obtained by summing the raw ordinary weights on that actual class. The only actual duplicate has equal w on its two raw rows. The true local identity bw=qL modulo the reverse d axis therefore gives B w=L q_class; the opposite entries of d cancel in the class sum. On clean classes and the mask the actual q and/or w terms give no contribution. At each marked numeric label s let u_s,v_s be its two genuinely different **unnormalized** physical values of w, with the two actual class masses. Distinguish these signed values from the fixed Lobatto mass β_s>0. Write

    B_m(s) = sum over those two classes of B w^m, m=0,1,2,3.

The three actual moments computed in the menu §4 give, with H_s=κL/K′(s),

    B₀(s)=β_s−H_s P₀(s)²/D₀(s),
    B₁(s)=H_s P₀(s),       B₂(s)=−H_s D₀(s).

D₀(s) and K′(s) are nonzero at these two labels, by coprimality and the simple numerical hull. **P₀(s) need not be nonzero.** The true two-class identities imply

    B₂=(u_s+v_s)B₁−u_s v_s B₀,
    B₃=(u_s+v_s)B₂−u_s v_s B₁.

Thus at either marked s, even if P₀(s)=0,

    P₀ B₃+D₀ B₂
      =(u_s+v_s)(P₀ B₂+D₀ B₁)−u_s v_s (P₀ B₁+D₀ B₀)
      =−u_s v_s D₀(s) β_s.

The genuinely paid scalar read is

    sum_i q_i [P₀(c_i) w_i²+D₀(c_i) w_i]=0.

For the first term P₀ is affine and q·P₀ belongs to actual M5, while w² belongs to actual E8 by genuine F4 membership of w. The product pairs total grade 13, through order 14; no extra M or E axis is refunded. For the second term use the independently paid qw moments through degree 7 and deg D₀=4. Pool by actual classes only **after** making these original reads; multiplication by nonzero L converts each summand into the ordinary mass read above. At every regular head P₀(c)w+D₀(c)=0, so only the two marked labels remain. This proves

    β_a D₀(a) u_a v_a + β_b D₀(b) u_b v_b = 0.

Since D′(a)=(a−b)D₀(a) and D′(b)=(b−a)D₀(b), writing C_s=1/[β_s D′(s)] gives

    u_a v_a/C_a = u_b v_b/C_b.

The departure from the regular formula was never evaluated as −D₀/P₀ at a pole. In particular the original P₀=0 term at a shared clock simply becomes D₀ B₂ in the two-atom identity; nothing is divided by a normalization of an undefined regular amplitude.

## 2. Literal early reads violate that relation

The [actual raw boundary](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md) and [two-sided primitive chronology](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md) apply to this cleanless chart as well. The earlier-forward representative of the one actual duplicate is retained, and E6→E7 agrees with the original triangle on the tested data. The menu's two formal-clean support intervals overlap, since otherwise the actual E6→E7 cross-primitive would vanish on the earlier support. The first three retained head rows in either orientation are the first three distinct nonzero weighted head debuts. Therefore, if both banks begin with two marked heads, each has the unordered pair of distinct labels {a,b} in forward coordinates, followed by a regular. The two measured rows at a label are literally its two different amplitude classes (the early weighted representatives at the two ends are disjoint). No zero-class pivot is inserted. These assertions concern actual chronology, not a sorted numerical listing of clocks.

Use x in the forward bank and y=1−x in the actual inverse bank. The true primitive ratios R/β_source on the first three actual rows can be normalized in each bank to φ(x)=I[x(x−a)(x−b)] and ψ(y)=I[y(y−(1−a))(y−(1−b))] respectively. This only uses the actual early primitive and zero third-diagonal gate, not a cubic regular model at either mark. On a weighted actual head, R/β_source before this common normalization equals one nonzero scalar times its actual w in that bank. The inverse β_source there is the signed ordinary class sum, not the fixed β_s of the Lobatto formula. A same-clock shear does not change the first weighted representative of a label. Thus the product of the two actual w amplitudes at s equals one constant nonzero factor times φ(s)ψ(1−s), for s=a,b, including at an active pole of P₀. This comparison needs no normalization by regular amplitude at that label.

Substitute in the just-proved product relation. The resulting fixed equation is exactly

    C_b [a(1−a)]³(2b−a)(1−2b+a)
      = C_a [b(1−b)]³(2a−b)(1−2a+b).

The independent [fixed two-label integer replay](../dirk14-m6-one-one-node-local-constant-three-shared-zero-zero-aar-aar-double-shared-exclusion/README.md) checks this is false at all fifteen proper fixed pairs, with exact cardinal denominators and all three complete split primes. Only that fixed arithmetic gate is used from the three-shared packet; none of its missing cubic, grade assumptions or chronology conclusions is imported. This proves the stated necessary chronology in the two-shared chart with no merging of the two signed heads.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

No new native Lean theorem or endpoint claim beyond this slice.
