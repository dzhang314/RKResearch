# The (13,14) rank window has a three-dimensional forward core cap and a Gaussian reverse edge

**Necessary conditions.** For every actual real ordinary 20-stage lower triangular order-14 tableau with \((e_6,e_7)=(13,14)\), let \(z\) be the dimension of the maximal physical clock-invariant pure subspace of \(F_6\), and \(k\) the corresponding dimension for the reversed signed annihilator \(M_6=\operatorname{Ann}E_7\). Then \(z\le3,k\le4\). The actual ordinary multiplication by \(b\) induces either a zero map, or an injection, between the respective noninvariant polynomial bands. If \(k>z\), it is zero, and the literal numerical pools of the ordinary weights are exactly the fixed seven-node Gaussian rule. In particular this holds at \(k=4\), with signed cancellations still allowed on physical rows at non-Gaussian clocks.

If also \(e_{11}=19,k=4\), the only actual double gain from grade seven to eleven is \(E_7\to E_8\); in that case \(M_5=\operatorname{Ann}E_8\) is precisely the four-dimensional invariant adjoint core. The unrestricted stage lower bound is unchanged. Grade again means rooted tree size minus one.

## 1. The forward invariant cap improves from four to three

In these ranks the true pure values are \(f_6=6,f_7=7\), \(L_7(c)\in F_7\), and the unit outgoing gain gives \(F_7=F_6+CF_6\). The actual tableau is non-\(C(2)\) and has \(f_3=2\) by the paid pure rank bound, hence \(f_5=4\) or 5 and \(f_4=3\) if \(f_5=4\).

The ordinary outgoing three-detector cap is four for any invariant pure subspace \(U\subset F_6\). Suppose some \(U\) has dimension four. Work mod \(U\) as an actual clock quotient, of grade-six dimension two.
* If \(f_5=5\), the grade-five image has dimension one or two. If two, it already equals the grade-six image, and its clock multiple stays there, making \(F_6\) invariant. Thus its rank is one and \(F_5=U+w\). The actual unit steps give \(F_6=U+w\mathcal P_1\), \(F_7=U+w\mathcal P_2\), impossible by the [invariant-core weighted refunded theorem](../dirk14-weighted-fifth-debut-invariant-core/README.md).
* If \(f_5=4\), a zero grade-five image would mean \(F_5=U\) invariant despite its unit incoming gain. The rank-two image is impossible as above. The remaining image line cannot itself be clock invariant, or \(U+F_5\) would be a five-dimensional invariant pure subspace of \(F_6\). Thus \(CF_4\subset F_5\) implies its grade-four image is zero. This forces \(F_4=F_5\cap U\) invariant, forbidden by its outgoing unit gain.

This proves \(z\le3\). It also means at least sixteen physical rows occur in the union of supports of \(M_7\): every complementary axis is in \(E_6\), at most one can be weighted by the [same 42-role Gauss primitive check](../dirk14-width-twenty-terminal-one-unmarked-e12-full/README.md#3-a-nonlocal-generator-forces-too-many-joint-ghosts), and all the zero-weight axes there contribute invariant pure directions. The cap on \(k\) follows from three signed detectors below \(M_7\), whose dimension is seven.

## 2. Weighted multiplication is either pure core or injective on the head

Let \(U_f,U_r\) be the two actual invariant cores. Their genuine single-exit bands have the form
\[
\begin{aligned}
   F_6&=U_f\oplus w\mathcal P_{5-z}(c),
       & F_7&=U_f\oplus w\mathcal P_{6-z}(c),\\
   M_6&=U_r\oplus \eta\mathcal P_{5-k}(c),
       & M_7&=U_r\oplus \eta\mathcal P_{6-k}(c).
\end{aligned}
\]
Indeed split off the invariant cores in the ordinary Euclidean pairing, which keeps their orthogonal complements invariant for the symmetric diagonal clock. On each remaining grade-six part the exit is one-dimensional and there is no invariant part. Impose successive clock-membership constraints: each costs at most one dimension, giving a nonzero generator whose powers through one less than the dimension are independent (an earlier dependence would yield an invariant piece). The next power pays the single exit. Both grade-six and grade-seven spaces in each pair are noninvariant. For \(F_7\) this follows from its actual incoming grade-seven Hermite bound at a single gain. For \(M_7\), invariance would make \(E_6\) invariant, hence \(F_6\) invariant by the paid ordinary scalar tests against \(b\mathcal P_6\), contradiction. Thus the two head supports have at least \(8-z\) and \(8-k\) distinct numerical labels respectively. The generators may be chosen perpendicular to their cores at each clock fibre.

Ordinary coordinatewise multiplication \(B=\operatorname{diag}(b)\) commutes with the clock and sends \(F_6\) into \(M_6\), \(F_7\) into \(M_7\), by the actual grade-thirteen pairings. It sends \(U_f\) into \(U_r\) because the image is invariant. Write its head quotient as
\[
                   Bw\equiv\eta p(c)\pmod{U_r},qquad\deg p\le5-k .
\]
The true powers of \(w\) through degree \(5-z\) are in \(F_6\), so multiplying the head quotient by those powers cannot push its numerator past degree \(5-k\). Indeed at the first excess it would be degree \(6-k\), and comparison on the at least \(8-k\) distinct effective quotient labels forbids reduction to a smaller polynomial. Thus if \(p\ne0\), \(\deg p\le z-k\). On the entire quotient band the map is multiplication by this fixed polynomial; the degree cap and the same label test show it is injective.

In particular if \(k>z\), or if the intermediate head coefficient is zero, \(bF_7\subset U_r\) (use \(F_7=F_6+CF_6\)). For a clock \(a\), every local component of \(U_r\) kills summation since it belongs to \(M_6\); hence
\[
                 L_7(a)\sum_{c_i=a}b_i=0
]
as an actual pooled identity. The scalar moments and the seven roots of \(L_7\) uniquely identify these pools as the ordinary seven-node Gauss weights, each positive. This says nothing about individual signs at the same clock; at an off-Gauss clock the full local raw \(b\)-covector belongs to \(U_r\) because \(L_7(a)\ne0\).

For later use, if all numerical \(\eta\)-pools are zero in this Gaussian regime and \(t\) is the number of its physical support labels, there is the exact count \(z=13-k-t\). Indeed at each clock the local zero-profile directions of \(F_6\) are the orthogonal complement of the local spans of \(U_r,\eta,b\): the first two are exactly the restrictions required for actual \(E_6\), and at one clock the third is precisely the scalar-weight criterion for purity. The first spans cost \(k+t\) in total, by the local head-core orthogonality. Outside the Gauss nodes the \(b\) condition is already in the core. At each of the seven Gauss nodes \(b\) adds one condition because its pool is nonzero whereas the other pools are zero. Sum of these actual local dimensions is exactly the whole invariant pure core. This conditional count does not discard the zero-head-pool case. If instead an \(\eta\)-pool is nonzero, its scalar moments through degree \(12-k\) by \(M_7\) force at least \(14-k\) nonzero pools.

## 3. The k=4, e11=19 edge has its double gain at the first forward step

Here \(M_2\) has rank one, \(M_6\) rank six, and their four strict gains spend one double. Let \(j_0\in\{3,4,5,6\}\) be the first adjoint grade reached by that double gain. On the paid bands of §2,
\[
              M_j\subset U_r+\eta\mathcal P_{j-1-k}(c),\qquad 2\le j\le6 .
\]
To verify the caps, apply the actual clock advances through \(M_6\) to the numerator. The first time a numerator would exceed degree \(5-k\), evaluation at the effective labels contradicts its actual grade-six membership. Thus \(M_4\subset U_r\).

If \(j_0=3,4\), then \(M_4=U_r\) invariant and its next gain is one, contradicting the signed two-detector bound. If \(j_0=5\), then \(M_5=U_r+\mathbb R\eta\). Apply the causal same-clock projection of the [weighted refunded theorem](../dirk14-weighted-fifth-debut-invariant-core/README.md) to the **actual reversed scalar base** \(v=b\), not to a proposed physical method. The true reflected scalar primitive error on \(vP\) at degree \(m=5,6\) is in \(M_{m+1}\) by the original defects. A marked \(\eta q\), \(\deg q\le m-5\), has the same primitive budget since \(\eta\in M_5\). The scalar commutator for degree five has genuine error in \(M_7\). Projection through \(U_r\subset M_5\) adds only \(\pi N U_r\subset\pi M_6=\eta'\mathcal P_1\), and for the commutator at most \(\pi(N U_r+Y N U_r+N^2U_r)\subset\pi M_7=\eta'\mathcal P_2\). The induced summation functional still has the exact scalar moments because \(U_r\) kills sums. This is precisely the general scalar-base five-knot obstruction, so \(j_0=5\) fails.

Thus \(j_0=6\), i.e. the first forward step \(E_7\to E_8\) is the double. Here \(\dim M_4=3,\dim M_5=4\). If \(M_5\ne U_r\) then \(M_5\cap U_r=M_4\) and \(YM_4\subset M_5\cap U_r\), again violating the signed two-detector bound at that unit gain. Therefore \(M_5=U_r\). In particular all actual original scalar defects through \(D_5\) are in the clock-local invariant core and have zero pooled sums separately at each clock. The later double slot remains open; this is not an exclusion of \(k=4\) in that slot.

## Replay

Both exact modes check the degree/null budget, the pure rank cases and the four double-gain placements, while pinning the genuine weighted, Gaussian and chronological inputs. There is no new whole-tableau Lean theorem or new unrestricted stage bound.
