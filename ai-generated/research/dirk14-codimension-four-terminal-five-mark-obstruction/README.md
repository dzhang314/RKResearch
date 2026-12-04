# A saturated twenty-stage method cannot finish with five distinct marked sites

Suppose a real twenty-stage DIRK tableau has order fourteen, and put \(Y=I-C\), \(y_i=1-c_i\), and \(\ell=\mathbf b^\top\operatorname{diag}(\mathbf f)\). Let \(V_n\) be the span of physical Butcher weight vectors through tree size \(n\). Assume
\[
 V_8=\bigcap_{j=0}^3\ker(\ell Y^j),\qquad \ell V_{11}=0.                 \tag{1}
\]
Assume enough distinct individually marked clocks to make the displayed polynomial rows independent (five suffice), and that some nonunit-clock stage has \(b_i\ne0,f_i=0\). Then the last six physical stages **cannot** be five individually marked sites at distinct clocks followed by an unmarked stage at \(c=1\). One marked clock is allowed to equal 1. Neither positivity of the weights nor the particular values of the other fourteen clocks enter.

In the [fifteen-mark geometry](../dirk14-fifteen-marks-four-measured-real-order-thirteen/README.md), if the first equality in (1) still holds, order fourteen would force the additional distinct unmarked measured site to be **stage 15**, immediately followed at **stage 16 by a marked site at the very same clock**. The first three measured sites in this statement are the origin and the earlier measured \(s\), followed eventually by the terminal 1. Thus changing high rows alone, or just permuting the existing distinct scalar sites, cannot lift the earlier example. Neither assertion alone excludes a general twenty-stage method.

## What the rank assumption buys

Write \(K_j=\bigcap_{i=0}^j\ker(\ell Y^i)\). The annihilator of \(K_j+YK_j\) consists of the rows \(r\in\ell P_j(Y)\) for which \(rY\in\ell P_j(Y)\); since the marked clocks are distinct in sufficient number, this is precisely \(\ell P_{j-1}(Y)\). Since multiplication by \(Y\) increases tree size by at most one, (1) consequently gives \(V_9=K_2,V_{10}=K_1,V_{11}=K_0,V_{12}=\mathbb R^{20}\). Inclusion in the indicated kernels follows from \(\ell V_{11}=0\); equality follows by the preceding dimension argument.

For \(d_j=\mathbf b^\top Y^j A-\mathbf b^\top Y^{j+1}/(j+1)\), order fourteen gives \(d_jV_{13-j}=0\). Therefore \(d_0=d_1=0\); for \(2\le j\le5\), \(d_j\) lies in \(\ell P_{j-2}(Y)\). Also \(\ell Y^j A\) lies in \(\ell P_{j+1}(Y)\) for \(j=0,1,2\), since it kills \(V_{10-j}\). These are identities of physical rows, including zero-weight columns.

For clarity, the second premise in (1) is earned at order fourteen on the linked fifteen-mark scalar data, not by fitting the high rows of its order-thirteen example. There \(f_i=P(c_i)/Q(c_i)\) on fifteen distinct rough nodes, with coprime degrees five and one; the four measured sites are off that curve, and \(b_i f_i=\kappa Q(c_i)^2/G'(c_i)\). Each \(d_1,d_2\) kills the known \(P_{10}+fP_7+f^2P_3+h\), using the paid size-seven \(C^3f\). Their entries at off-curve measured sites are zero by the isolating polynomials \((P-fQ)L\), \(\deg L\le3\), and the hidden singleton removes its own coordinate. The [cardinal argument](../dirk14-sixteen-mark-three-measured-causal-obstruction/README.md) now says that the interpolants of \(r_i G',r_i f_iG',r_i f_i^2G'\) are \(Q^2R,PQR,P^2R\) of degrees at most 3,6,10. So any nonzero such row must be proportional to \(\ell\). For \(d_1\), the last bound is nine because \(f^2c^4\) belongs to \(V_{12}\), forcing \(d_1=0\). The last weighted nonunit diagonal rules out \(d_1=d_2=0\), so \(d_2\) is a nonzero multiple of \(\ell\), and \(d_2V_{11}=0\) earns the claim. The first premise, the actual size-eight rank, is a separate condition.

## The moments seen by three, four and five terminal rough sites

Index the marked sites backwards starting with the one nearest the terminal unmarked site. For the nearest \(k\) of them, \(k=3,4,5\), put
\[
 H_k(X)\coloneqq\prod_{i=1}^k(X-y_i),\qquad
 M_j^{(k)}\coloneqq\sum_{i=1}^k \frac{y_i^j}{f_i H_k'(y_i)}.             \tag{2}
\]
In this paragraph omit the superscript \(k\). The vector \(E\) with coordinates \(1/(\ell_i H_k'(y_i))\) on these \(k\) sites and zero elsewhere is in \(V_{13-k}=K_{k-2}\), by cardinal interpolation. Its extension \(AE\) is supported on those sites and the terminal stage. For any scalar \(K=yW\) with \(\deg W\le k-1\), suppose \(K(y_i)/f_i\) is the evaluation of a polynomial of degree at most \(k-3\) on the \(k\) rough sites. Then \(\mathbf b^\top K(Y)AE=0\): the equivalent marked row kills \(AE\in V_{14-k}\), and \(K(0)=0\) takes care of the unmarked terminal. By transfer of the scalar output moments, this also equals
\[
 \mathbf b^\top(JK)(Y)E=\sum_i\frac{(JK)(y_i)}{f_i H_k'(y_i)},\qquad
 (JK)(y)\coloneqq\int_0^y K(v)\,dv.
\]
For each scalar monomial in \(K\) the transfer is precisely \(d_j E=0\). By cardinal interpolation the hypothesis on \(K/f\) is equivalently that the two sums for \(K\) and \(yK\), with the weights in (2), vanish. The resulting linear-functional inclusion on \(P_{k-1}\) implies constants \(A_k,B_k\) with
\[
 (1/(j+1)-B_k)M_{j+1}^{(k)}=A_k M_j^{(k)},\qquad 1\le j\le k.            \tag{3}
\]
The two functionals are independent: polynomial evaluation onto the \(k\) distinct sites is surjective and at least two of their backward clocks are nonzero and distinct.

## Why the recurrences leave only monomials

Deleting the farthest of the \(k\) sites, of backward clock \(x=y_k\), replaces \(M_j\) by \(M'_j=M_{j+1}-xM_j\). First suppose \(k=4\) or 5, \(A=A_k\ne0\), and the first nonzero moment \(M_e\) has \(e\le k-1\). Such an index is at most \(k\) by Vandermonde applied to the nonzero clocks. Let \(A',B'\) be the coefficients for the transformed moments (only the recurrence through index \(k-1\) is needed). All moments from \(e\) through \(k+1\) are nonzero by (3). Substituting (3) into the transformed recurrence gives, at \(n=\max(2,e),\ldots,k\),
\[
 A(1-B'n)[D(n+1)-x]=A'[1-B(n+1)](Dn-x),\qquad D\coloneqq A+Bx.           \tag{4}
\]
No division by a transformed moment is used; at \(n=e\) one may express \(M_{n-1}\) in terms of \(M_n\) directly.

With three comparison values (4) is a polynomial identity. If \(D\ne0\), the zero of \(D(n+1)-x\) cannot be the zero of \(Dn-x\); at that zero the remaining right factor is \(1-Bx/D=A/D\ne0\), forcing \(A'=0\) and making the identity impossible. With only two comparison values one must have \(e=k-1\ge3\). Then \(B=1/e\), and the transformed first nonzero index is \(e-1\), so \(B'=1/(e-1)\). Cancel the common linear factor in (4); two evaluations give a linear identity and again force \(D=0\). It follows that
\[
 x=-A/B,\qquad A'=A/(1-B),\qquad B'=B/(1-B).
\]
Here \(B\ne0,1\): the former follows from \(D=0,A\ne0\); the latter would give a constant nonzero transformed ratio, impossible in (3) at two indices. The first transformed nonzero index is \(\max(1,e-1)\). For \(k=5,e\le4\) both consecutive deletions must therefore occur at the same \(-A/B\), contrary to distinct clocks. If instead \(A_5\ne0,e=5\), the four zero moments \(M_1,\ldots,M_4\) imply that \(y_i/f_i\) is a constant on the five sites, by cardinal interpolation.

For completeness consider \(A_5=0\). Among \(M_2,\ldots,M_6\) exactly one, say \(M_J\), is nonzero: at most one by (3), and at least one by Vandermonde on the nonzero clocks. If \(x=y_5\ne0\), indices \(J=3,4\) give two consecutive nonzero transformed moments in indices 2–5 followed by a zero. A zero after a nonzero forces \(A_4=0\), which forbids the two nonzero entries. For \(J=5\), \(M_1\ne0\) would similarly give a nonzero transformed first moment followed by zero but two nonzero late entries; hence \(M_1=0\). For \(J=5,6,2\) respectively, the four consecutive zeros begin at indices \(1,2,3\); therefore \(y_i^r/f_i\) is constant on the five sites for \(r=1,2,3\), respectively. These constants cannot vanish because some clocks are nonzero.

If \(x=y_5=0\), the other four clocks are nonzero and the transformed moments are simply \(M'_j=M_{j+1}\). Four consecutive zeros are impossible on four nonzero sites, ruling out \(J=2,6\). For \(J=4\), deleting the next nonzero clock produces two nonzero entries in positions 2 and 3 followed by zero, impossible in (3) at \(k=3\). For \(J=3\) or 5 there are three consecutive transformed zeros, beginning at 3 or 1; hence \(f\) is proportional to \(y^3\) or \(y\) on the last **four** nonunit marked sites. Thus in every surviving case at least the last four consecutive marked sites satisfy \(f_i=\lambda y_i^r\) with one \(\lambda\ne0\) and \(r\in\{1,2,3\}\).

## The remaining monomial cases give incompatible diagonal entries

Put \(g_i\coloneqq b_i(f_i-\lambda y_i^r)\). The row \(g\) vanishes on the final four or five marked sites and on the terminal unmarked one. For each \(j=0,1,2\), the complete adjoints in the first section show that
\[
            gY^jA=\ell B_j(Y)-\lambda\mathbf b^\top Y^{r+j+1}/(r+j+1)
\]
for a polynomial \(B_j\) of degree at most \(j+1\): the scalar adjoint correction at \(r+j\) has degree at most \(r+j-2\le j+1\) when present. On the terminal marked sites the left side is zero by lower triangularity. They have nonzero \(f_i=\lambda y_i^r\), hence \(B_j(y_i)=y_i^{j+1}/(r+j+1)\). Four distinct evaluations determine all these polynomials. Consequently, **globally**
\[
                 gY^j A=gY^{j+1}/(r+j+1),\qquad j=0,1,2 .                \tag{5}
\]
Choose the last physical stage where \(g_i y_i\ne0\); one exists at a nonunit unmarked measured site. With \(j=1,2\), (5) makes \(a_{ii}=y_i/(r+2)=y_i/(r+3)\), a contradiction. This argument works directly with weighted rows, including hidden zero-weight stages.

## Where the extra unmarked site must go

In the fifteen-mark, four-measured geometry, let \(m\ne1\) be the additional measured clock, with nonzero individual weight. If its stage is before position 15 the five-mark theorem applies. If it occurs at or after 15, then \(e_m\in V_8\) by (1). The column \(Ae_m\) is causal. Scalar transfer gives exact moments \(b_m\int_0^t K(y)\,dy\), \(\deg K\le5\), where \(t=1-m\ne0\); the three marked moments through degree two vanish since \(Ae_m\in V_9=K_2\). With three or fewer following marked sites all their weighted column entries must therefore vanish. Only the two unmarked endpoints remain, which cannot integrate \(K=y(y-t)\).

Exactly four marked sites must follow, hence the extra measured stage is at 15. On the four rough sites (2) now gives \(b_i(Ae_m)_i=\alpha/[f_i H'_4(y_i)]\) for a nonzero \(\alpha\). Apply the scalar moments to \(K(y)=y^j(y-t)\), \(j=1,2,3,4\):
\[
    \alpha(M_{j+1}^{(4)}-tM_j^{(4)})=-b_m t^{j+2}/[(j+1)(j+2)].          \tag{6}
\]
These four transformed moments are all nonzero and obey (3) with \(A'=t/2,B'=-1/2\). The four-site recurrence cannot have \(A_4=0\): a single potentially nonzero entry of \(M_2,\dots,M_5\) cannot make all three transformed entries at 2,3,4 nonzero. The first nonzero index is at most two by the first equality (6). Comparing this transformation by \(t\) with the actual deletion of the fourth rough site, the regular comparison (4) forces **both** to equal \(-A_4/B_4\). In particular \(y_4=t\). In physical chronology the marked stage at 16 must therefore share the measured abscissa \(m\) at 15. Equation (4) also gives \(A_4=t,B_4=-1\), so \(M_j^{(4)}\) is proportional to \(t^j/(j+1)\), \(1\le j\le5\). This is a genuine remaining collision geometry, not a proof that it can be realized.

The proof is mathematical; `python -B replay.py` (SymPy) verifies the rational transformation, the resonance cancellation, the sparse-moment checks, and exact examples of the three exceptional monomial forms. No Lean verification or new unrestricted minimum is claimed.
