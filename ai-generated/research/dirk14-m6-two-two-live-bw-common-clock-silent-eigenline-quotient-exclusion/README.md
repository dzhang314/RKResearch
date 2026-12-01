# Original real DIRK14 M6 (2,2): the grade-eight line gives a true 18-stage quotient

**Result and exact scope.** An original real ordinary lower triangular width-19 order-14 RK, full \(E_{11}\), actual \(M_6\) double gain \(E_7\to E_8\), \((k,z)=(2,2)\), live numerical pools of \(q,bw\), saturated \(f_5=4,\ F_4=U_f\), exactly thirteen head labels. The actual \(d,e\) share the second nonzero forward core clock \(\theta\), with four distinct actual \(u\)-amplitudes, \(h=0\) there and varying \(u\). We give a **real ordinary 18-stage construction from any such actual \(A,C\)-invariant line \(Z=u^2-u_3u\)** on the four raw rows \(3,i,j,18\) (\(3<i<j<18\)). The known unconditional width-19 floor rules this out. Thus the two actual \(i=12,13,\ j=14\) late-return placements after three inverse exterior reads are impossible. So is the separate double earlier shared return \((i,j)=(15,16)\). Earlier placements with no proved eigenline and the full width-19 problem are not claimed.

## 1. The original line and the actual forward trace

Use the [original common cubic-support classification](../dirk14-m6-two-two-live-bw-invariant-common-reverse-clock-d-support/README.md) and the [full \(E_{11}\) dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md). The four shared raw stages are precisely \(3,i,j,18\), with mutually distinct \(u_\ell\), \(u_3\ne0\), and \(u=0\) off this block. The actual \(u\in F_4\) and \(d\in M_3=\operatorname{Ann}E_{10}\). The actual \(d\) is supported just on the four rows, nonzero at each, and kills \(1,u,u^2\). The pointwise \(bu=\kappa d\) gives
\[
       \sum_{\theta} b_\ell u_\ell^t=0 \quad (t=1,2,3).
\]
The local mass \(M=\sum_\theta b_\ell\) is nonzero by the true local rank-one form. The original inverse pivot raw18 has \(b_{18},d_{18}\ne0\). No positive individual weight or \(\kappa\ne0\) is assumed. If \(\kappa=0\), the only raw \(b\)-live shared row is raw18, with \(u_{18}=0\); if \(\kappa\ne0\), all four \(u_\ell\) are nonzero. In either case \(Z_i=u_i(u_i-u_3)\ne0\). Assume the actual \(AZ=\delta Z\), where chronologically \(\delta=A_{ii}\). Its true \(CZ=\theta Z\) is automatic from support.

Here genuine grade means tree size minus one. At the four shared raws the restrictions of actual low-grade stage vectors are represented by a polynomial in the actual variable \(u\):
\[
\begin{array}{c|c|l}
\text{grade cap range }n & \text{local degree}\le &\text{original reason}\\ \hline
0\le n\le3&0 & E_3=\mathcal P_3(c)+F_3,\quad F_3=\mathbb R h,\quad h|_\theta=0\\
4\le n\le7&1 & E_7=\mathcal P_7(c)+F_7,\quad F_7=U_f+w\mathcal P_3(c),\
                   U_f|_\theta=\mathbb R u,\quad w|_\theta=W(\theta)+\nu u\\
8\le n\le10&2& d\in\operatorname{Ann}E_{10},\quad
                    \ker d|_\theta=\operatorname{span}(1,u,u^2)|_\theta\\
11\le n\le13&3& \text{unique cubic interpolation at the four distinct actual amplitudes.}
\end{array}
\]
Here the kernel in the third row is the kernel of the nonzero functional on that four-dimensional local raw space. Its three shown vectors are independent and actually killed by \(d\). All statements concern original restrictions, not profiles assumed of the target array.

## 2. A literal chronological quotient, not a guessed coordinate algebra

Put \(\tau=b_{18}/d_{18}\). Define \(\pi:\mathbb R^{19}\to\mathbb R^{18}\) with rows indexed in the original forward order except for omitted row \(i\). Outside the two rows below it is literal coordinate selection (including raw3). At raw \(j\) use the functional \((b|_\theta-\tau d)/M\), and at raw18 use \(b|_\theta/M\); both are extended by zero off the shared block. These rows are normalized on the unit since \(\sum_\theta d=0\). They use no future raw inputs: the coefficient at raw18 in the \(j\)-row is zero by its definition, and the retained raw18 \(b\) row is supported inside the four already seen rows. Its own raw18 coefficient is \(b_{18}/M\ne0\). The \(j\)-row's own coefficient is nonzero too. If \(b_j=\tau d_j\) then \(b_j\ne0\) and \(bu=\kappa d\) at \(j,18\) would give \(u_j=u_{18}\), a contradiction. Thus the square submatrix on retained original columns is lower triangular with nonzero diagonal, with no swap or unknown pivot. Choose its lower triangular inverse with the omitted row inserted as zero to make a right inverse \(E\) of \(\pi\).

The map satisfies \(\pi Z=0\): its first shared selector is zero on \(Z\), and both \(b\) and \(d\) kill \(Z\). It has full row rank as just checked, so \(\ker\pi=\mathbb R Z\). Consequently
\[
      \bar A=\pi A E,\qquad \bar A\pi=\pi A,\qquad
      \bar C\pi=\pi C,\qquad \bar A\mathbf 1=\bar c=\pi c .
\]
The first intertwining follows from \(A Z=\delta Z\); for the clock, each row of \(\pi\) uses a single actual clock. The matrix \(\bar A\) is physically lower triangular: at a retained output indexed by original raw \(\ell\), \(\pi A\) uses original input columns at most \(\ell\); the nonzero rows of \(E\) use only retained coordinates at most their own original raw (and its omitted row is zero). This proof preserves the actual retained chronology and does not assume a column containing a virtual evaluation can be moved past another physical row.

Use \(\bar b_\ell=b_\ell\) on actual outside rows, and on the three retained shared rows set \((\bar b_3,\bar b_j,\bar b_{18})=(0,0,M)\). Then \(\bar b\pi=b\) as row covectors on the **whole** original stage space. The true \(D_1\) is \(bA=b(I-C)\) in forward indices; it descends exactly:
\[
 \bar b\bar A=b A E=b(I-C)E
             =\bar b\pi(I-C)E=\bar b(I-\bar C).
\]
In particular both \(\bar b\) and \(\bar b\bar A\) kill the literal unit vector \(e_j\) of the new zero-weight row \(j\). This quotient is not asserted to preserve arbitrary pointwise products.

## 3. Products through grade eleven, one high defect and one possible extension

On any local polynomial of degree at most three, the normalized raw18 row of \(\pi\) acts as evaluation at \(u=0\), since its actual \(b\) moments in degrees 1,2,3 vanish. The compensated raw \(j\) functional agrees with the same evaluation through degree two, since \(d(1)=d(u)=d(u^2)=0\). These two retained rows therefore have identical affine values, but must not be mistaken for one functional on cubics. All the other retained rows are literal selections, exactly multiplicative on arbitrary vectors.

For a product of genuine original factors of respective grades \(n_\ell\) with sum at most 13, the representing local polynomial product has degree at most three. Indeed a cubic needs grade at least 11 and every other nonconstant factor needs at least 4, so next to a cubic the others are local constants. A quadratic needs grade at least 8 and can meet at most one affine factor; with only affine factors, at most three can occur. If the local product has degree at most two, \(\pi\) is multiplicative even at \(j\), since each input and the product are evaluated there at zero. If a **single cubic** factor is present with only local constants, the \(j\)-functional is still multiplicative by linearity and its unit normalization. A product of lower-degree factors can create a cubic only from \(2+1\) or \(1+1+1\), requiring aggregate grade at least 12. Thus the actual original input products satisfy:
* Through total grade 11, \(\pi\) preserves the pointwise product exactly.
* At total grade 12 or 13 any difference is supported solely on the literal retained \(e_j\); the raw18 evaluation and all selector outputs still preserve the product.

For clarity, for a tree \(t=[t_1,\ldots,t_m]\) write \(S_t=\prod_\ell A S_{t_\ell}\) and \(S_\bullet=\mathbf1\); define \(\bar S_t\) in the same way with \(\bar A\). A factor \(A S_{t_\ell}\) has genuine grade \(|t_\ell|\). Induction using \(\bar A\pi=\pi A\) now gives \(\bar S_t=\pi S_t\) for stage grade at most 11. At grade 12 every child stage vector was exact (child grade at most 11), so \(\bar S_t-\pi S_t\) is supported in \(\mathbb R e_j\). At grade 13 there are just two possibilities. If every child has stage grade at most 11, the only possible error is the same new product defect in \(\mathbb R e_j\). If a child has stage grade 12, its factor consumes grade 13 after applying \(\bar A\) and is the only child; the already present error is then advanced once into \(\mathbb R\bar A e_j\). This is precisely one possible extension of a grade-12 defect; no assertion is needed about products of arbitrary projected errors. Equivalently a remaining grade-one clock factor cannot spread an error supported at its one raw.

The two paid output reads in §2 annihilate these errors. Hence for **every rooted tree of order at most 14**,
\[
                   \bar b\,\bar S_t=\bar b\pi S_t=b S_t .
\]
The new physical array is a genuine real ordinarily weighted lower triangular RK method of order at least 14 on 18 stages. It is neither a conditional linear-shadow quotient nor a formal interpolation relying on an unearned output grade.

## 4. The exact impossibility and three chronological placements

The public native theorem \(\mathrm{RKCert.Paired.dirk\_order14\_charZero\_field}\) in [DirkOrder14Bound.lean](../../lean/RKCert/DirkOrder14Bound.lean) is the unconditional all-tree lower bound 19 for lower triangular arrays over every characteristic-zero field. It has no equal-diagonal, stage-order, full-support, sign, or distinct-clock condition. With real coefficients, \(s=18\), \(p=14\), and the genuine rooted equalities and triangle above, it contradicts the constructed quotient. The source and its scope note are input-pinned; no new compiler check is needed or claimed.

* In the three-exterior inverse tail, the [late forward eigenline theorem](../dirk14-m6-two-two-live-bw-common-clock-silent-late-forward-eigenline/README.md) pays exactly \(AZ=A_{ii}Z\) for \(i=12\) and \(i=13\), both with \(j=14\), including the possible literal terminal-clock repeat. Thus **both original placements are excluded**.
* Separately, if raw16 **and** raw15 both return to \(\theta\), the [actual double shared tail theorem](../dirk14-m6-two-two-live-bw-common-clock-silent-four-shared-tail/README.md) pays the same eigenline with \((i,j)=(15,16)\) on physical \(\{3,15,16,18\}\). The identical construction excludes this separate original placement, not the one-return charts.

Earlier \(i\) when \(j=14\), either single earlier shared return at raw16 or raw15, other support counts/head ranks, and the unrestricted real width-19 lower bound remain open here.

## 5. Exact reproducibility

Both standard-library modes verify the public math packets and the pinned native floor declaration bytes. Signed synthetic rational controls check the chronological submatrix, exact \(A\)-intertwining, clock, actual row sums, both ordinary ghost reads, and the grade ledger. The controls intentionally show a **nonzero** genuine grade-12 cubic product defect in the compensated raw, and its annihilation both directly and after one actual \(\bar A\) advance. They are arithmetic checks of the quotient proof, not examples purported to be order-14 source tableaux. No native proof of this new quotient, compiler run or stage-bound update is claimed.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~
