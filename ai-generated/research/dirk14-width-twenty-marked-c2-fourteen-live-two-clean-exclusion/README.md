# The full marked C(2) fourteen-label two-clean branch is empty

**Scope.** Suppose the original real width-20 order-14 DIRK is in the marked \(C(2)\) rank chart \(c_s=1,\ b_s\ne0,\ e_6=13,\ e_7=15,\ e_{11}=19\), with fourteen distinct dirty labels and two actual nonterminal clean rows. This entire two-clean branch is impossible. This is not an exclusion of fourteen labels with fewer clean rows, or of the unrestricted width-20 case.

The [five-predecessor proof](../dirk14-width-twenty-marked-c2-fourteen-live-two-clean-five-before/README.md) already gives fourteen singleton dirty coordinates, three actual ghost axes \(K\), the two clean clocks \(0,r\) with \(r\ne0\) a proper fixed Lobatto root, and the full grade-five and higher head mesh. Put \(P=L_7'/(x-r)\). The true \(F_5\) head \(\mathbf w\) equals \(P(c)\) on the dirty rows and zero on the ghost, clean and terminal coordinates, and \(K\subset F_5\). The genuine outside \(F_6,F_7\) bands are \(\mathbf u\mathcal P_2(c)\) and \(\mathbf u\mathcal P_3(c)\); there is a nonzero affine polynomial \(R\) with \(\mathbf u R(c)=P(c)\) on dirties, and \(P(0),P(r)\ne0\).

Exactly five physical dirty rows \(z_1,\ldots,z_5\) precede the proper clean row, with the sixth dirty following it. The preceding packet pays the literal sixth diagonal \(0\), the first four dirty heads nonzero, and the following actual grade-five input vanishing through the proper clean row. Let
\[
  V_5(x)=\prod_{i=1}^5(x-z_i),\qquad
  \mu=V_5(0)/P(0),\qquad f=V_5-\mu P .
\]
Take the vector with scalar profile \(f\) and numerical value \(f(c)+\mu\mathbf w\), after clearing the genuine axes \(K\). It is exactly \(V_5(c)\) on dirties and zero at the actual initial origin. By the earlier clean commutator it is zero at the proper clean too, i.e. \(f(r)=0\). The physical first six dirty clocks are distinct. We will use the same input in both possibilities where zero and \(r\) do or do not occur among its five predecessor clocks.

## 1. Exact differential data on the first six dirty rows

Both \(A\mathbf v\) and \(AC\mathbf v\) vanish through the sixth dirty row by literal causality: the input is zero at every earlier nonterminal coordinate, including the masks and both clean rows, and the sixth diagonal is zero. In particular the scalar polynomials satisfy
\[
               f(0)=f(r)=0,\qquad Jf(r)=J[xf](r)=0 ,
\]
where \(Jg(x)=\int_0^x g(t)\,dt\). The clean zero of the pure grade-six/seven discrepancies is used here. Set \(H=J^2 f=xJf-J[xf]\). The polynomial \(f\) is not zero: otherwise \(V_5=\mu P\) would put all the already live first four dirty heads at roots of \(P\). Thus \(H\ne0\), has degree at most seven, and has at least triple zeros at \(0,r\) by \(H'=Jf,\ H''=f\). With \(U=x(x-r)\), write
\[
          H=U^3T_1,\qquad
          H'=U^2 B,\qquad B=3U'T_1+UT_1',\qquad \deg T_1\le1 .
\]

The fifth and sixth dirty heads are also nonzero. If a fifth head were zero, its clock would be a proper root \(\zeta\) of \(P\), distinct from \(0,r\). Then \(f(\zeta)=0\) since \(V_5(\zeta)=P(\zeta)=0\). The zero actual \(A\)-images and zero pure head there give \(Jf(\zeta)=J[xf](\zeta)=0\), so \(H\) has a third triple zero, impossible in degree seven. If the sixth head were zero at such a \(\zeta\), even the double zero \(H(\zeta)=H'(\zeta)=0\) would be impossible. Thus \(P\) is nonzero at all six dirty comparisons.

The actual pure output traces then give, at each of the six dirty clocks,
\[
           R H'+P F_2=0,\qquad R H+P F_3=0,\qquad
                         \deg F_2\le2,\ \deg F_3\le3 .
\]
Indeed if \(Jf=-\mathbf u F_2\) and \(J[xf]=-\mathbf u G_3\) on these rows, take \(F_3=xF_2-G_3\) and use \(\mathbf u R=P\). We do not divide by any value of \(H\) or \(f\).

## 2. The six rows force incompatible endpoint multiplicities

The differential identity \(UT_1 H'=BH\) and the six nonzero \(P\)-values show that
\[
                            UT_1 F_2-B F_3=0
\]
at six distinct clocks. Its degree is at most five, so it is a polynomial identity. At either endpoint \(0,r\), the order of vanishing of \(B\) is exactly that of \(T_1\): \(U\) has a simple zero there, and the leading local coefficient of \(3U'T_1+UT_1'\) is nonzero (its multiplier is \(3\) or \(4\)). Consequently \(U\mid F_3\). Write \(F_3=U L_1\), \(\deg L_1\le1\), giving \(T_1F_2=B L_1\).

The degree-at-most-six polynomial \(G=RU^2T_1+P L_1\) vanishes on all six dirty labels. Away from \(0,r\) this is the \(R H+P F_3=0\) read after factoring out \(U\). If a dirty label is one of these endpoints, \(R H'+P F_2=0\) instead gives \(F_2=0\) at that label. Cancelling the known local order of \(T_1,B\) in \(T_1F_2=BL_1\) gives \(L_1=0\) there and hence \(G=0\) there too. Therefore
\[
                         G=\gamma (x-z_6)V_5
\]
for a scalar \(\gamma\), possibly initially zero. At both endpoints \(V_5=\mu P\) because \(f=0\), and \(P\ne0\). The two endpoint values give the affine identity \(L_1=\gamma\mu(x-z_6)\). Subtracting that part of \(G\) leaves
\[
                          RU^2 T_1=\gamma (x-z_6) f .
\]
The left side is not the zero polynomial, so \(\gamma\ne0\). At each of \(0,r\), the multiplicity of \(H''=f\) is \(1+\operatorname{ord}(T_1)\), since the multiplicity of \(H=U^3T_1\) is \(3+\operatorname{ord}(T_1)\) and the coefficients are real. The left side has multiplicity at least \(2+\operatorname{ord}(T_1)\) at **each** endpoint. The linear factor \(x-z_6\) would therefore have to vanish at both \(0\) and \(r\), impossible.

Together with the original five-predecessor chronology, this eliminates the stated fourteen-label two-clean cell. It uses the actual sixth diagonal and actual rooted degree-six/seven pure spaces, not a smaller tableau asserted to have order fourteen.

## Replay

The two exact arithmetic modes check the differential identity and endpoint multiplicities with either coefficient inspection or iterated derivative evaluation. The physical reads, finite head bands and earlier fixed-grid guards are pinned to the actual mesh proof. No new native Lean theorem or unrestricted bound is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
