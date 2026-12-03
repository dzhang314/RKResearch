# Two first-seed labels force uniform seventh-grade traces at eighth rank nine

Let a real strictly explicit 25-stage Runge–Kutta tableau have rooted order sixteen, with \(f_8=9\), and suppose its actual first reverse seed
\[
          \mathbf s\coloneqq A^{\mathsf T}\mathbf b
                                      -(\mathbf1-A\mathbf1)\odot\mathbf b
\]
is nonzero with exactly two numerical labels. Then original \(E_7\) is uniform on each full physical first-seed fibre. In particular the genuinely nonuniform two-triple case is impossible.

This is an argument on the **original** tableau: it does not delete a row or use a weighted-product transport on a nonuniform fibre. It does not concern \(s=0\), another value of \(f_8\), or other first-seed label counts.

## 1. Determine the actual ranks before measuring a clock-invariant space

Use rooted grade equal to size minus one, \(F_j,E_j\) for the original pure and full spaces, \(f_j=\dim F_j\), and \(C=\operatorname{diag}(A\mathbf1)\). Let \(S_a,S_z\) be the two actual physical supports of the separate first-seed rows. Put \(S=S_a\cup S_z\), and let \(T\subseteq\mathbb R^S\) be the two-dimensional space of columns constant separately on \(S_a\) and \(S_z\). Constant and linear clock columns span \(T\) after restriction. Write \(\tau\) for restriction to \(S\) followed by passage to \(\mathbb R^S/T\). Clock multiplication on this quotient is well-defined.

The [physical first-seed census](../erk16-width25-eighth-nine-two-first-seed-labels-physical-census/README.md) gives \(E_{13}^\perp=\operatorname{span}(\mathbf s_a,\mathbf s_z)\), and the numerical advances \(E_{j+1}=E_j+CE_j\) for \(8\le j\le12\). Therefore the \(E_{13}\)-trace on \(S\) is the clock hull of the \(E_8\)-trace, of rank exactly \(|S|-2\): every relation on this trace extends by zero to an original annihilator. Each signed row has zero sum separately, and both physical first-seed fibres have at least two sites.

The grade-five pure space is uniform on each of these fibres. Indeed \(\mathbf s\odot F_5\subseteq E_9^\perp=L_5\) by the true grade \(5+9=14\) product. The same census gives \(L_5=\operatorname{span}(\mathbf s_a,\mathbf s_z)+\mathbf h\,\mathbb R[Y]_{\le3}(\mathbf y)\), with at least four distinct nonzero quotient clocks outside the two first-seed labels. Outside these labels the first-seed product is identically zero, so its degree-three \(\mathbf h\)-coefficient is zero by interpolation. Thus \(\mathbf s\odot F_5\subseteq\operatorname{span}(\mathbf s_a,\mathbf s_z)\), which is equivalent to the asserted uniformity because every coordinate in each actual \(S_m\) has \(s_i\ne0\).

Use the [paid grade-five floor and strict pure growth](../erk-written-even-minimum-width-paid-census/README.md) and the [paid Hermite advances](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean). In the grades at issue \(f_5\ge5,\ f_6\le7,\ f_7\le8,\ f_8=9\); each \(F_j+CF_j\) for \(j=5,6,7\) gains at least one rank, since invariance would cost at least three new ranks, more than the at most two ranks available. The genuine inclusion \(CF_j\subseteq F_{j+1}\) is the clock-mark law. The scalar separation needed by these paid comparisons holds on this original tableau: a scalar \(p(\mathbf c)\in F_j\) with \(j\le8,\ \deg p\le j\) gives \(p(0)=0\) at the strict origin, and its pure moments against powers through degree seven vanish by the original rooted budget. Using the polynomial \(p/X\) among these tests gives \(\int_0^1 X(p/X)^2=0\) and hence \(p=0\). The required small natural units are available over \(\mathbb R\).

Suppose original \(E_7\) is not uniform. If \(F_6\) were already nonuniform, \(F_5+CF_5\) would be uniform and have rank at least six, giving \(f_6\ge7\). Then \(f_6=7,\ f_7=8,\ f_8=9\), both subsequent advances are exactly clock marks, and on the two labels the clock satisfies its quadratic hull. Consequently the \(E_7\)-trace on \(S\) is already the entire clock hull of the \(E_6\)-trace; it equals the \(E_8\)- and \(E_{13}\)-traces. But the \(E_7\)-trace is totally isotropic for the nondegenerate diagonal form with entries \(s_i\) on \(S\): the entrywise product of two grade-seven vectors lies in \(E_{14}\), killed by the original \(\mathbf s\). Hence its rank \(|S|-2\) is at most \(\lfloor |S|/2\rfloor\), forcing \(|S|=4\). The two fibres would then both have size two. On either such fibre the separately zero-sum signed row annihilates \(E_{13}\), forcing uniformity of all \(E_{13}\) reads there. This contradicts the nonuniformity of \(E_7\).

Thus \(F_6\) is uniform. The uniform \(F_6+CF_6\) has rank at least seven and the nonuniform \(F_7\) has room for at most eight, so the now-earned ranks and subspaces are
\[
 \begin{gathered}
 (f_5,f_6,f_7,f_8)=(5,6,8,9),\\
 U\coloneqq F_6+CF_6,\qquad \dim U=7,\qquad
 F_7=U+\mathbb R\mathbf v,\qquad F_8=F_7+CF_7                 \tag{1}
 \end{gathered}
\]
for one genuine nonuniform \(\mathbf v\in F_7\). Here \(U\) is uniform on the two physical fibres; its clock invariance on the ambient stage space has not yet been assumed.

Since the \(E_7\)-trace contains \(T\) plus this varying line, its rank is three; its total isotropy forces \(|S|\ge6\). The \(E_8\)-trace is spanned by \(T\), \(\mathbf v|_S\), and \((C\mathbf v)|_S\); it is already stable on \(S\) because the clock satisfies its quadratic hull there. Its rank therefore equals \(|S|-2\), at most four. We obtain \(|S|=6\) and rank four. In particular \(\tau(\mathbf v)\) and \(\tau(C\mathbf v)\) are independent, so \(\mathbf v\) is nonconstant on **both** fibres (on a single fibre clock multiplication is scalar). Neither fibre can contain only two physical sites, since its separately zero-sum signed row annihilates \(E_{13}\). They therefore have exactly three sites each.

## 2. The seven-dimensional uniform kernel is invariant on the entire stage space

The nonuniform quotient of \(F_8\) has rank two by (1) and the just-proved independence of \(\tau(\mathbf v),\tau(C\mathbf v)\). Thus \(\ker(\tau|_{F_8})\) has dimension \(9-2=7\) and equals \(U\). For \(\mathbf u\in U\) we have \(C\mathbf u\in F_8\) by its actual inclusion \(\mathbf u\in F_7\) and the genuine clock-mark law. Also \(C\mathbf u\) is still uniform on both physical fibres because \(C\) is constant on each fibre. Consequently \(C\mathbf u\in\ker(\tau|_{F_8})=U\). This is invariance of \(U\) as a subspace of the **original** 25-dimensional stage space, not merely of its restriction.

Apply the [paid outgoing Hermite theorem](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean), specifically clock_invariant_outgoing_of_paid_order, at \(j=7\). Its hypothesis is an invariant subspace \(U\subseteq F_7\), not invariance of all of \(F_7\). Here \(A\) is strictly explicit, grade-seven scalar separation was paid above, \(U\subset F_7\), and the needed primitive denominators through eight are units. It gives
\[
                            f_8\ge\dim U+\left\lfloor\frac{7+1}{2}\right\rfloor
                                 =7+4=11 ,
\]
contradicting \(f_8=9\). This proves uniformity.

The proof uses no scalar search or new Lean theorem. A separately optional covariance audit gives the exact product correction that would apply in the nonuniform two-triple reconstruction before this invariant-rank contradiction.
