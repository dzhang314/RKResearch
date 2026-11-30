# Four-tail extension of the off-reference B6 starter: full pA and pCA

This strict real 20-stage tableau has complete first-Beta order nine and **exact ordinary order ten**, not ordinary eleven or twelve. The five V6-projected adjoints inherited from the virtual B6 starter are unchanged, and
\[
 bA=p=b(1-C),\quad
 pA=pT_1+S_0,\quad pCA=pT_2+S_1,\quad
 S_0|_{V_{10}}=0,\quad S_1|_{V_9}=0 .
\]
The whole original-tree census through twelve is independently evaluated. A distinct companion proof gives the exact next d3 obstruction; it is not an assumption of the positive construction.

## New physical ordering and paid reference

Keep the exact first twelve physical rows of the off-reference virtual B6 starter. The last eight rows are \(d_2,d_3,d_4,a_0,a_1,a_2,t,1\), with \(d_4=1\) a genuine early ordinary node (ordinary weight nonzero but \(p_{d_4}=0\)). The four tail clocks are \(73/1000,57/200,67/100,94/100\); their monic nodal is \(P_4\). The eventual ordinary endpoint is the final row, separate from the early stage at 1.

Write \(H=XJ_4\), \(W(s)=q_s[(X-e)H]'(s)\) on the fixed six-site reference. For a quadratic \(M_2\), define
\[
 C_5=(X-\beta)J_4+R_3,\qquad
 R_3(s)=\frac{2(s-e)M_2(s)}{(1-s)(s-x)(s-y)W(s)}
 \quad (J_4(s)=0).
\]
The conditions \(C_5(d_0)=C_5(d_1)=C_5(1)=0\) are an invertible linear three-column solve for \(\beta\) and the lower two coefficients of \(M_2\) after choosing its leading coefficient \(10^{-6}\theta\). Its remaining monic quadratic supplies real \(d_2,d_3\); choose \(d_3\) as the smaller root. Let \(N=(X-x)(X-y)C_5P_4\). As in the adjacent pA packet, set the quadratic \(K\)'s leading coefficient to that of \(M_2\) and match value and derivative at 1. Then \(L_3=2(P_4M_2-KJ_4)/(1-X)^2\) is polynomial of degree at most three. The \(L_3\) reference has exact degree-eleven ordinary quadrature, and pays \(H\) on the actual effective rows. Put \(\nu=1/(XN)'\) on the twelve distinct prefix scalar sites (including early \(1\)) and zero on the actual old rough/e-hole axes.

## Original causal donor payments

Let \(\sigma(X)=-K(t)+(X-t)/7\). Add the adjacent actual final V9-null correction to pay the full \(pA=pT_1+\nu\sigma\) on the four untouched tail columns. The target \(pCA\) correction there is initially \(\nu\Gamma\) with \(\Gamma=t(K+\sigma)-KB_1\), \(B_1=T_2/T_1=(1+2X)/3\). The tail scalar relation \(F=pT_1/\nu=K\) holds; at earlier nonreference effective sites, the same residue gives \(F-K=-P_4 M_2/J_4\).

The V6-null unit taps at \(d_2,d_3\) use the original first twelve columns. The genuine V7-null unit at \(d_4\) is \(\nu P_4/(\nu_{d_4}P_4(d_4))\) on eight earlier effective scalar sites including itself. The actual first fourteen V7 columns have full rank and the new tap is nonzero on an original size-eight input. The three causal receiving nodals have degrees six, seven and eight, vanish through their own actual physical donor, and skip the honest e hole. The lowest donor \(d_2\) allows an extra affine multiplier.

Write \(A_*=M_2(1)/J_4(1)\), \(A_*'=(M_2/J_4)'(1)\) and \(B=M_2(d_3)/J_4(d_3)\). On the actual four reference roots the highest receiving nodal satisfies
\[
 q_s\rho_{d_4}(s)=\frac{2M_2(s)}{(1-s)J'_4(s)} .
\]
By partial fractions and the barycentric zero sum of a quadratic on four roots, its first two moments are both \(2A_*\). The two required residuals at the literal early clock 1 agree; this unit tap is paid with a nonzero constant amplitude. This contributes \(-A_*\nu P_4\) to both lower effective transposes.

Now \(\rho_{d_3}=\rho_{d_4}/(X-1)\). Its first two moments are \(2A_*'\) and \(2(A_*'+A_*)\); the required residuals at the physical \(d_3\) are proportional to \(A_*-B,A_*-B_1(d_3)B\). The remaining exact scalar gate is therefore
\[
 A_*'(1-B_1(d_3))B=A_*(A_*-B).
\]
An outward sign crossing and strict derivative prove an isolated regular real root around \(\theta=0.7281848771\), with \(d_2\approx0.8826179727,\ d_3\approx0.3441556541\). The checker separately verifies distinctness, \(A_*A_*'B\ne0\), and original paid pivots. The final \(d_2\) affine solve pays both residuals with a nonzero pivot. The remaining residual is supported on the first twelve columns and vanishes on true V6 by the unchanged virtual B6 reference, so the full original rank twelve makes every remaining column zero.

## True high echo and order

Let \(P_3\) be nodal on the last three ordinary clocks. The common actual V8-null row \(d_8=\nu P_3\) is supported on the first nine effective scalar sites. Insert it at the last three ordinary receivers with amplitudes satisfying
\[
 (\nu\sigma)\cdot q=p\cdot q=0,\qquad (pC)\cdot q=2\,\operatorname{lead}(K)/3.
\]
The \(3\times3\) solve is outward nonzero. This leaves actual V9 unchanged. The only size-ten changes are unary grade-nine reads with response proportional to \(q\); consequently \(S_0=\nu\sigma\) remains genuinely V10-null. The new \(S_1=\nu(\Gamma+2\,\operatorname{lead}(K)P_3/3)\) has quadratic numerator and kills actual V9. All intermediate taps were at least V6-null, so all five earlier V6-projected adjoints remain exact. Append the strict ordinary endpoint from \(bA=p\).

Largest-child induction proves true first-Beta nine and ordinary ten using the two full adjoints and true \(pC^2 A\) payment on V6. All flat rules remain true through first-Beta eleven/ordinary twelve. The order-eleven ordinary root with a seven-vertex bush and three leaves is separated strictly above zero, near \(0.00015665918\). The all-7,813 replay evaluates the original rows and checks the complete \(1205/486/486/1205/572/913\) carrier/first-Beta-nine/ordinary-ten/flat counts. Outward zero enclosure corroborates the exact identities proved above; it is not used by itself to prove equality.

## Replay

~~~sh
python3 -B d4.py
python3 -B attach_pca.py --all
sha256sum -c MANIFEST.sha256
~~~

Use Python 3, SymPy, mpmath and python-flint, preserving the adjacent exact virtual B6 and full pA dependencies.
