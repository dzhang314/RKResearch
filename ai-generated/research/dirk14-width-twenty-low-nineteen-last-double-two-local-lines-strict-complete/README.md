# Complete strict-support two-line last double at low rank nineteen

**Theorem.** In the original real ordinary width-twenty order-fourteen tableau with ranks
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})=(12,14,15,16,17,19,20),
\]
suppose \(M_3=L+\mathbb R\xi\) with a two-dimensional local invariant core \(L\), and the actual support of \(M_7\) strictly exceeds \(R=\operatorname{supp}L\cup\operatorname{supp}\xi\). This is impossible. This does not cover equal support.

The [previous two-line result](../dirk14-width-twenty-low-nineteen-last-double-two-local-lines-strict/README.md) leaves only \(f_5=4\) and exactly one outside direction when restricting \(M_8\) off \(R\). We keep its genuine \(M_j=L+\xi\mathcal P_{j-3}\) for \(3\le j\le6\), \(B_7=L+\xi\mathcal P_4\), true clock steps through \(E_{10}\), and \(\xi\) moments through degree ten. The genuine \(E_5\) trace at any one clock is the same as \(E_{10}\) there. Its local annihilator is the local part of \(L\), and the grade-five product pairing makes it a subalgebra of the entrywise algebra. Therefore \(L\) consists of actual sum-zero relations on duplicate blocks. This subalgebra argument was verified in §4 of that proof without using two outside directions. In particular the \(\xi\)-entries are constant on a local duplicate block by orthogonality to \(L\), and such a block is either fully active or disjoint.

## 1. The extraordinary fifth trace and its rank-nine alternative

The \(R\)-supported part of \(M_8\) has rank nine. It contains \(L+\xi\mathcal P_5\) of rank eight. Every \(\xi\odot E_5\) input is in the supported part since \(\xi\in M_3\) kills \(E_{10}\); its \(L\)-component can be cleared by orthogonality, since genuine entries are constant on each actual local block. If none escapes, the true \(E_5\) trace on \(\xi\) is \(\mathcal P_5\) and we have exactly the already closed scalar profile configuration of the preceding two-line proof. Otherwise
\[
 E_5|_\xi=\mathcal P_5+\mathbb Rw,\qquad
 E_6|_\xi=\mathcal P_6+\operatorname{span}(w,Cw)
\]
with \(w\) an actual fifth trace and not in \(\mathcal P_5\). The supported \(M_7\) rank on the active rows is \(5+k_S\), with \(k_S\) the rank of the duplicate blocks entirely shared with \(\xi\). With sixth trace rank nine this gives precisely \(14+k_S\) active physical raws. Adding disjoint core blocks as effective single classes gives **four** classes outside the dirty support: each disjoint rank costs one physical row but no extra class, and \(k_S+k_D=2\).

Every weighted class has a genuine \(E_7\) indicator on which \(F_6,F_7\) vanish (pointwise on its actual constant block). Every ghost indicator except the literal first class is genuinely in \(F_6\), by its zero scalar model and invariance; let \(K_0\) span them, of rank at most three. On the whole dirty support \(F_4\) has a scalar trace of degree at most four, as paid in the strict-support ingress. Its actual ordinary mark is \(\xi T+u\), \(\deg T\le1,\ u\in L\). Thus the usual clean amplitude formula for a degree-at-most-four profile holds through degree nine: signed degree \(1+9=10\) and ordinary degree \(4+9=13\). The clean cardinal reciprocity and the literal-origin anchor are as in the [local class proof](../dirk14-width-twenty-full-twelfth-low-eighteen-local-fifth-four/README.md#2-the-full-profile-families-and-the-low-clean-exit).

Let \(m\) count weighted classes. With at most two, the masked square (ordinary degree at most twelve, signed at most nine) makes all \(F_4\) traces vanish, hence \(F_4\subset K_0\). The subspace of \(F_5\) having a degree-at-most-five scalar trace on the dirty support has rank at least three (the escape is at most one-dimensional). Its true scalar mark degree is at most two, so its clean amplitudes annihilate \(L_6,L_7,L_8\) under the degree-eight profile test. With \(m\le1\) or two non-Gauss labels these constraints force zero profile; with two Gauss labels and no first ghost the independent literal-origin anchor and \(L_6\) do the same. The only possible exception, two Gauss labels with first ghost, has \(K_0\) rank one and already contradicts \(F_4\subset K_0\). Hence the rank-three kernel is precisely \(K_0\), and \(F_5=K_0+\mathbb Rh\) with the genuine next two pure clock bands. The refunded five-knot theorem applies to its actual grade-five disjoint class indicators (at least five proper active labels exist), giving a contradiction.

For \(m=3\) with no first ghost the quartic hull times its trace is orthogonal to \(\mathcal P_6\) and anchored at zero, hence zero. Then \(F_4\subset K_0\) of rank one is impossible. With a first ghost there are no available \(K_0\) axes; the space of fourth traces is at most one-dimensional, since for Gauss it is the complementary quartic, and for non-Gauss the two amplitude rows \(L_7,xL_7\) are independent. Again impossible. For \(m=4\) there are no ghosts. Gauss fourth profiles are \((L_7/B)\mathcal P_1\), with \(B\) the clean hull; the literal origin \(P(0)=0\) cuts this to one dimension. In non-Gauss they lie in the usual \((M/B)\mathcal P_2\), \(M=L_6-(\lambda x-1)L_7\). If \(\lambda\ne0\), \(M/B\) has degree four and the fourth cap leaves only its line. If \(\lambda=0\), the higher amplitude constraint \(L_9\) still applies (degree-nine test was paid): \(L_6/L_7=-1\), \(L_8/L_7\) is affine with nonzero slope, and \(L_9/L_7\) has nonzero quadratic term by the shifted Legendre recurrence. Thus the independent \(L_7,xL_7,x^2L_7\) rows on four distinct cleans leave rank at most one. Both contradict \(f_4\ge2\) with zero kernel. This closes the entire rank-nine alternative, with either sign and without a restriction on the numerical pool pattern.

## 2. Rank eight: scalar and active-root alternatives

The fifth trace escaped \(\mathcal P_5\), so the sixth trace has rank at least eight (if it were scalar \(\mathcal P_6\), the actual clock step would prevent an escape on at least eight labels; with fewer labels all pools would be zero and scalar agreement would require more than two local relations). It remains rank eight.

If \(w\) is scalar of degree six, \(E_5|_\xi=\mathcal P_6\) and \(E_6|_\xi=\mathcal P_7\). All active equal clocks agree, with just their genuine duplicate core relations. The physical rank formula gives \(13+k_S\) active raws on exactly thirteen labels. Pairing \(\xi\mathcal P_4\subset M_7\) against the sixth trace gives signed moments through eleven. Take a genuine fifth trace \(x^6\). Its square tested by \(\xi\in M_3\) makes moment twelve zero as well. Vandermonde contradicts live pools. The pools must be live here: all-zero pools would require a repeat at every label and only two stationary core dimensions exist.

Otherwise \(w\notin\mathcal P_6\), so the rank-eight relation gives \((C-\rho I)w=B(C)\) on the actual \(\xi\)-rows, with \(\deg B\le6\). If \(\rho\) is active then \(B(\rho)=0\). Subtracting the genuine scalar degree-at-most-five quotient gives a nonzero localized fifth trace. At this sole candidate moving label the local sixth trace is full after merging actual equal duplicate blocks (all individual \(\xi\) entries in a shared block are equal, so the pooled block coefficient is nonzero). This fullness is exactly the absence of a local \(M_3\) relation other than the already merged \(L\) relations. The local fifth and sixth trace is a constant plus the localized fifth direction. That direction kills the local \(\xi\) sum by \(B_7\subset M_7\), so fullness forces a live total pool and the entire nonconstant space is its \(\xi\)-zero hyperplane. The square of each genuine fifth lift is annihilated by \(\xi\in M_3\); hence the diagonal \(\xi\)-form vanishes on that hyperplane by polarization. It is nondegenerate there because the constant has nonzero norm. Contradiction.

## 3. Rank eight at an off-support rational pole

Now \(\rho\) is not active; \(B(\rho)\ne0\) or else \(w\) would be a degree-at-most-five polynomial. Write \(w=Q+a/(x-\rho)\) on the active rows, \(\deg Q\le5,\ a\ne0\). All actual active labels are single-valued through \(E_6\), so the same stationary-duplicate rank count gives thirteen numerical labels, all live by the degree-ten signed moment bound and the impossibility of all-zero stationary pools.

Let \(V\) be the monic hull of the thirteen distinct numerical labels, and write their signed actual pools as \(\bar\xi_i=D(c_i)/V'(c_i)\) with \(\deg D\le1\). This is exactly the degree-ten moment nullspace, by Vandermonde and the elementary barycentric moments. Since \(w\) is a genuine fifth trace, its \(\xi\)-pairing is zero; the polynomial part already integrates to zero in the signed moments. Hence \(\sum_i\bar\xi_i/(c_i-\rho)=0\). The partial fraction identity for \(D/V\) gives \(D(\rho)=0\), since \(V(\rho)\ne0\), and \(D\ne0\) implies \(D'(\rho)\ne0\).

The square of the actual fifth lift has grade ten and pairs to zero with \(\xi\). Expand the square of \(Q+a/(x-\rho)\): the polynomial term has degree at most ten, and the cross term is a degree-at-most-four polynomial plus a multiple of the same first pole moment. Both vanish. Thus \(\sum_i\bar\xi_i/(c_i-\rho)^2=0\) as well. Differentiate the finite partial fraction identity with respect to the evaluation point \(\rho\). At the already-paid root \(D(\rho)=0\) it gives \(-D'(\rho)/V(\rho)\ne0\) for that second pole moment, a contradiction. This does not differentiate any tableau parameter or posit a family of candidates.

The scalar, local, rational, and rank-nine alternatives exhaust all strict-support \(f_5=4\) cases, and the earlier result closed \(f_5=3\). Equal support at \(M_7\) remains separate.

## Replay

Both modes check the polynomial and effective-class ranks and the exact signed simple/double-pole control. All inputs are mathematical proof and exact arithmetic, not native Lean or an unrestricted bound change.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
