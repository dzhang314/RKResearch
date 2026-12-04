# The actual rank-nineteen missing adjoint has at most four clocks

**Necessary condition.** In an ordinary real lower triangular 20-stage order-14 tableau with original ranks \((e_6,e_7,e_{11})=(13,14,19)\), the true line \(M_2=\operatorname{Ann}E_{11}\) lies in the actual maximal clock-invariant subspace of \(M_6=\operatorname{Ann}E_7\). That invariant core has dimension at most four. Thus the line is supported on at most four numerical clock values. In particular at an original nonterminal-one clock it is the actual nonzero quadratic defect \(D_2\), since \(D_1=0\) was earned and its literal last coefficient is \(b_s(1-c_s)^2/2\). No restriction on signs, repeated physical clocks, or diagonal entries is added. This is not a new overall stage floor.

The [cyclic-final exclusion](../dirk14-width-twenty-unmarked-rank-nineteen-cyclic-exclusion/README.md) already paid original \(D_1=0\), noninvariance of \(M_6,M_7\), and the existence of a nonzero invariant part. Its pure ingresses are \(f_6=6,f_7=7,L_7(c)\in F_7\), \(F_7=F_6+CF_6\), \(f_5=4\) or 5, and \(f_4=3\) when \(f_5=4\).

## 1. Actual adjoint core and earlier grade caps

Let \(U_r\) be the maximal clock-invariant subspace of \(M_6\), of dimension \(k\). The [three-detector outgoing bound](../dirk14-width-nineteen-full-eleven-dispatch/README.md#2-the-shared-actual-strips-not-just-rank-counts) gives \(\dim (M_7/U_r)\ge3\): true scalar and primitive profiles with three distinct proper weighted detected clocks use degree six at input and seven at output. This outgoing use concerns an invariant subspace of \(M_6\) with genuine adjoint advance and scalar exactness, not the mark or the dimensions of that width-19 chart. Thus \(1\le k\le4\).

Split orthogonally off \(U_r\) in the real Euclidean dot product, so its complement is preserved by the diagonal clock. The remaining part of \(M_6\) has one exit (since \(M_6+CM_6=M_7\)) and no invariant part. The same one-exit power argument as in the preceding packet gives
\[
  M_6=U_r\oplus\eta\mathcal P_{5-k}(c),\qquad
  M_7=U_r\oplus\eta\mathcal P_{6-k}(c).
\]
The head has at least \(8-k\) numerical labels: otherwise \(M_7\) would itself be invariant. It is chosen orthogonal to \(U_r\), independently on each clock. If an element of \(M_2\) is written \(u+\eta L(c)\), its first four clock multiples belong to \(M_6\). Multiplying until the numerator would first reach degree \(6-k\), and comparing on the true support labels, proves \(\deg L\le1-k\) if \(L\ne0\). Thus for \(k\ge2\) there is no moving part in \(M_2\). The only remaining possibility to exclude is \(k=1\) with
\[
       U_r=\mathbb R q,quad q\text{ supported at one clock }\rho,qquad
       M_2=\mathbb R(\alpha q+\beta\eta),\quad \beta\ne0 .
\]

## 2. The exact projection off that pole

For this possible branch, the true final bands are \(q+\eta\mathcal P_4\) and \(q+\eta\mathcal P_5\) (the line \(\mathbb Rq\) is understood in both). Put \(R\) for their actual physical support, \(R_o\) for the live rows off clock \(\rho\), \(n_o=|R_o|\), and \(p=|R\setminus R_o|\). Also put \(r=1\) if \(\eta\) vanishes at the pole and \(r=2\) if it has nonzero entries there. In the latter case its pole restriction is orthogonal to \(q\), so the actual pole conditions really have rank two. By \((\alpha q+\beta\eta)E_5\subset M_7\), the \(E_5\) restriction on \(R_o\) is precisely scalar \(\mathcal P_5\). At least six distinct labels survive there.

The actual numerical grade-six restriction rank on \(R_o\) is
\[
                             n_o+r-7 .
\]
If \(r=1\), all six independent polynomial \(\eta\) constraints are on the off-pole rows only. If \(r=2\), the pole can supply an arbitrary pooled \(\eta\) coordinate while imposing zero \(q\) pairing there. The remaining constraints off the pole are the five independent tests \(\eta(x-\rho)\mathcal P_4\). This proves the claimed rank without identifying any physical columns.

All clean axes off \(R\) lie in \(E_6\). As in the [fixed Gauss argument](../dirk14-width-twenty-unmarked-rank-nineteen-cyclic-exclusion/README.md#1-the-cyclic-branch-gives-one-affine-denominator-and-genuine-clean-axes), at most one of them can be weighted; the others are genuinely pure invariant coordinate axes. On the actual pole rows the pure supported kernel is the joint kernel of the true \(q,\eta,b\) restrictions, of dimension at least \(p-r-1\). The former two are exactly the numerical \(E_6\) constraints there; the third suffices for purity by the ordinary Gram since all those rows have one clock. The sum of these invariant pole directions and the zero-weight clean axes is precisely the pure kernel \(U_f^o\) for restriction of \(F_6\) off the pole: any clean weighted pure evaluation is zero, and then remove the remaining clean axes. Thus
\[
                          18-n_o-r\le\dim U_f^o\le4 .
\]
Here the upper bound is the original outgoing pure Hermite cap.

No nonzero member of \(M_7\) can be supported on one numerical clock away from the pole. Indeed a multiplier of \(\eta\) of degree at most five would have to vanish on all other \(\eta\) labels, at least six. At the pole cancellation with \(q\) cannot bypass that zero because the pole \(\eta\) restriction is orthogonal to \(q\). This gives physical label-multiplicity bounds below, not a generic distinctness assumption.

## 3. The pure gain rules out the moving component when f5=5 or on seven or more off-pole labels

If \(f_5=5\), then \(E_6=E_5+CE_5\) by the true unit pure gain. Thus on \(R_o\) its values are scalar degree at most six. Every off-pole \(\eta\)-live clock has only one actual live row: otherwise there would be a forbidden local relation in \(M_7\). The true \(\eta\)-moments through degree eleven vanish by \(\eta\mathcal P_5\subset M_7\) and scalar \(\mathcal P_6\). There is at least one nonzero numerical pool (every off-pole singleton contributes such a pool), so there are at least thirteen nonzero numerical pools by Vandermonde. In particular there are at least twelve off-pole singleton labels, and the scalar grade-six trace there has rank seven. Hence \(n_o+r=14\), giving \(\dim U_f^o=4\) and pure grade-six trace dimension two. The pure grade-five trace grows by a clock step whenever nonzero, since its degree is at most five and there are more than six labels. Thus it has dimension one and \(U_f^o\subset F_5\). The true invariant-core single-head bands from grades five through seven contradict the [weighted refunded theorem](../dirk14-weighted-fifth-debut-invariant-core/README.md).

Suppose \(f_5=4\) and there are at least seven distinct off-pole labels. As in the preceding case the scalar \(E_5\) trace is \(\mathcal P_5\), and the incoming Hermite test at the unit gain from \(F_4\) says there is at most one extra pure direction after the clock step to \(E_6\). Thus \(n_o+r=14\) or fifteen. Let \(T_5\) be the actual off-pole pure grade-five trace. Multiplication increases any nonzero trace of degree at most five (evaluation is injective through degree six).
* If \(n_o+r=14\), the invariant pure kernel has dimension four and the pure grade-six trace dimension two. Thus \(T_5\) has dimension at most one. If zero then \(F_5=U_f^o\) is invariant, excluded by its incoming unit gain. If a line, \(CF_4\subset F_5\) forces \(F_4\) to have zero trace (a nonzero trace would make that line invariant). Then \(F_4=F_5\cap U_f^o\) is invariant, forbidden by its outgoing unit gain.
* If \(n_o+r=15\), there is an extra actual grade-six pure trace beyond scalar \(\mathcal P_6\). If \(\dim U_f^o=4\) it forces \(T_5=0\), since any nonzero \(T_5\) plus its clock exit and that extra direction would give three trace dimensions rather than two. If \(\dim U_f^o=3\), it forces \(T_5\) to be a line (dimension at most one from the two required additional directions, and nonzero since \(f_5=4\)). The same invariant-kernel contradiction follows from \(F_4=F_5\cap U_f^o\).

## 4. The six-label off-pole boundary

It remains possible that \(f_5=4\) and there are exactly six off-pole labels. The head then also has its pole label (at least seven labels in total), \(r=2\), and all its numerical pools vanish by the eleven exact scalar moments. Each off-pole label has at least two actual live rows. On these labels the scalar clock step has trace rank six and at most one additional grade-six pure trace, so \(n_o-5\le7\). Thus \(n_o=12\) and there is an independent trace outside the scalar clock step, while \(\dim U_f^o=4\) and pure grade-six trace rank is two. As a result the grade-five trace is either zero or an invariant line: it and its clock enlargement have at most one available dimension before the extra pure direction. The zero case gives invariant \(F_5=U_f^o\). In the line case the genuine space \(U_f^o+F_5\subset F_6\) is invariant (the clock multiple of each \(F_5\) vector has the same projected trace as some member of \(F_5\), with difference in \(U_f^o\)). Its dimension is five, beyond the cap. This discharges the entire borderline without assuming multiplication grows on a six-label polynomial bank.

Consequently \(\beta\ne0\) is impossible. The true missing line is in the invariant core in every case and can have no more numerical labels than that core's dimension. The argument does not assert that the line itself is invariant if the core has dimension greater than one.

## Replay

Both exact modes check the dimension/label census, including the six-label boundary. They pin the separate refunded and Gauss-supported inputs. The real mathematical argument above, not a finite census, pays the true graded pairings and analytic caps. No whole-tableau Lean theorem is claimed, and the unrestricted interval remains 20–21.
