# Fourth pure rank four excludes the three-dimensional fourth adjoint

**Theorem (real, scoped).** In the original real ordinary lower triangular 20-stage Runge–Kutta order-fourteen window \((e_6,e_7,e_{11})=(13,14,19)\), assume the invariant reverse core has dimension three and the actual fourth pure rank is \(f_4=4\). Then the actual fourth adjoint \(M_4=\operatorname{Ann}E_9\) cannot have dimension three. Both values of the weighted moving coupling are covered. No hypothesis on raw defect classes, signs, repeated numerical clocks, or the terminal value is added. This is not an unrestricted stage bound or an exclusion of \(f_4=3\).

Grade is rooted tree size minus one. Let \(E_j,F_j\) be the original numerical and pure spaces, \(C\) the physical diagonal clock, \(B=\operatorname{diag}(\mathbf b)\), and \(U_f,U_r\) the invariant cores in \(F_6,M_6\), respectively. Use reflected physical chronology for the adjoint operators \(Y=I-C\) and \(N=A^{\mathsf T}\) with reversed indices.

## 1. The true third adjoint is the local kernel of the fourth

The [rank-nineteen third-rank theorem](../dirk14-width-twenty-rank-nineteen-local-terminal-singleton-split/README.md#1-the-genuine-third-adjoint-rank) gives \(\dim M_3=2\) and \(M_3\subset U_r\). The [invariant-fourth exclusion](../dirk14-width-twenty-rank-nineteen-invariant-fourth-exclusion/README.md) rules out \(M_4=U_r\). Thus if \(\dim M_4=3\), then \(K=M_4\cap U_r=M_3\): the intersection contains the genuine rank-two \(M_3\) and cannot have rank three, since that would make \(M_4=U_r\). In particular \(M_4/K\) is a genuine moving line for either value of the coupling, regardless of whether it contains an ordinary weighted forward head. The space \(K\) is clock-invariant: \(YK\subset M_4\) by the genuine clock advance from \(M_3\), and \(YK\subset U_r\) by invariance of \(U_r\), so \(YK\subset K\).

Causally project this actual \(K\) by earliest same-clock pivots. Let \(\pi\) be reduction, \(E\) zero reinsertion, \(Q_0=I-E\pi\) onto \(K\), \(X\) the retained reflected clock, \(N'=\pi NE\) the still lower triangular projected operator, and \(\mathbf v'=\pi\mathbf b\) in reflected indexing. This is a linear test, not a smaller tableau. If \(JP(x)=\int_0^xP(t)\,dt\), then for \(\deg P\le3\) the original primitive discrepancy belongs to \(M_4\). The projected correction \(-\pi NQ_0(\mathbf b\odot P(Y))\) also belongs to \(\pi M_4\), since \(NK=NM_3\subset M_4\). Thus the projected error map has range in the single line \(\pi M_4\) for the whole scalar degree-three space. The projected ordinary moments are exact because each local component of \(K\) kills summation.

## 2. A genuine fourth-grade vector calibrates every projected origin

Let \(z_f=\dim U_f\le3\). The [true forward bands](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) give \(F_6=U_f+\mathbf w\mathcal P_{5-z_f}(C)\) and \(F_7=U_f+\mathbf w\mathcal P_{6-z_f}(C)\), with at least \(8-z_f\) effective head labels. Any genuine \(F_4\) head numerator has degree at most \(3-z_f\): otherwise at most two true clock advances give degree \(6-z_f\) while still in \(F_6\), contradicting its band on those effective labels. The cap has dimension four, so the hypothesis \(f_4=4\) gives the equality \(F_4=U_f+\mathbf w\mathcal P_{3-z_f}(C)\), including \(U_f\) and the genuine stage vector \(\mathbf w\).

Write \(L_7(\mathbf c)=\mathbf u+\mathbf w S(\mathbf c)\) in the true grade-seven space, where \(\mathbf u\in U_f\). The actual fourth-grade vector \(\mathbf f=\mathbf u+\mathbf w S(1)\) has \(f_i=1\) at every original clock-one row, since \(L_7(1)=1\). Thus the ordinary weight block at that exact numerical fibre is the corresponding block of \(B\mathbf f\). This is an identity of raw vectors, not a signed mass assumption.

* **Zero moving coupling.** The original coupling theorem gives \(BF_7\subset U_r\). In particular \(B\mathbf f\in M_4\cap U_r=K\). Since \(K\) is clock-invariant, the full raw origin block of \(\mathbf b\) is in \(K\). No retained reflected origin can have nonzero scalar weight.
* **Nonzero moving coupling.** The degree bound on the genuine nonzero weighted multiplier is \(z_f-\dim U_r=z_f-3\), so \(z_f\ge3\). Together with the paid cap this gives \(z_f=3\), and \(B\mathbf w\) has nonzero moving class with constant numerator. Since \(B\mathbf u\in M_4\cap U_r=K\), the projected \(\mathbf h=\pi B\mathbf w\ne0\) spans \(\pi M_4\). Taking the actual clock-one block of \(B\mathbf f=B\mathbf u+S(1)B\mathbf w\) and applying the clock-commuting \(\pi\) gives \(v'_o=S(1)h_o\) at **each** retained reflected origin row \(o\). In particular any weighted origin has nonzero head, even if the same-clock pivots combine arbitrary signs and several physical rows there.

## 3. Two scalar primitive comparisons rule out the remaining ranks

Let \(a,b\) be the first two distinct nonzero retained weighted numerical labels in actual chronology. There are at least two by the positive square moment, as in the [two-pivot proof](../dirk14-width-twenty-rank-nineteen-reverse-core-four-exclusion/README.md#1-a-rank-one-projected-scalar-error-cannot-pass-two-physical-pivots). If no origin with nonzero projected scalar weight precedes the witness at \(b\), the unanchored two-pivot determinant gives a contradiction: on \((x-a)(x-b)\mathcal P_1\) the common degree-three error map of §1 has rank at most one, so one nonzero kernel polynomial would have both primitive values zero, contrary to the determinant \(a^2b^2(a-b)^3/24\).

Otherwise take an earlier actual weighted origin \(o\). It has nonzero head by §2. For the single genuine scalar input \(P=x(x-a)(x-b)\), all numerical weighted inputs through the second proper witness vanish, including every origin. The projected primitive error is a **constant** multiple of \(\mathbf h\) by §1. At \(o\), both numerical output and scalar primitive vanish, so \(h_o\ne0\) makes that constant zero. Consequently \(JP(a)=JP(b)=0\), whereas
\[
                 JP(a)=\frac{a^3(2b-a)}{12},\qquad
                 JP(b)=\frac{b^3(2a-b)}{12}.
\]
These cannot both vanish at distinct nonzero real \(a,b\); no orientation or sign assumption is needed. This closes the third-rank fourth adjoint at \(f_4=4\).

This proof is independent of the number or shape of quadratic masks. In particular it joins the [three-mask rank-sixteen exclusion](../dirk14-width-twenty-rank-nineteen-three-masks-rank-sixteen-exclusion/README.md) once fourth pure rank four is earned for a nonzero-coupling three-mask case. The \(f_4=3\) cases are not deduced here.

## Replay

Both modes check the exact cubic primitive pair, and check a same-clock origin calibration with arbitrary raw signs and mixed physical pivots. The original rank statements and projection argument are mathematical; no whole-tableau Lean theorem is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
