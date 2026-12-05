# The three Gaussian stages and all the nonfixed clean stages precede every positive fixed clock

**Theorem.** In the remaining real fourteen-clock solitary minimal-donor case, the first six distinct nonzero clean stages are the six nonfixed clean labels. By the [two-outer exclusion](../erk12-late-surplus-one-adjoint-solitary-offgauss-two-outer-exclusion/README.md), precisely one of the first four clean labels is Gaussian. The fifth and sixth clean labels are the two other Gaussian nodes. The fifth must have a nonaligned cubic value. The first nine *physical* stages have the form
\[
              0,\quad f/s,\quad 1,\quad 2,\quad 2,\quad x,\quad y,\quad w,\quad b
\]
in normalized units, with \(w,b\) the two final Gaussian clocks. The six nonzero fixed compensated scores and the four distinct adjoint pivots occupy the last ten stages. No further thirteen- or nineteen-stage case is inferred from this scoped assertion.

The [first-four identities](../erk12-late-surplus-one-adjoint-solitary-offgauss-four-clean/README.md) already put four nonzero clean labels \(1,2,x,y\) before a fifth nonfixed one. The two non-Gaussian nonexceptional clean labels have both been used, so this fifth clock \(w\) must be another Gaussian. Before it, \((Z-2I)\mathbf v\) on clean nodes is given by \(B(X)=X^2(X-2)^2/4\). The actual fifth-grade vector \(\boldsymbol\chi=\mathbf H+4\mathbf v/3\) on the same nodes equals the **single quartic**
\[
       K(X)=-X^2(6X^2-23X+21)/12.
\]
This includes both cubic classes at the normalized clock 2: each gives \(\chi=1/3=K(2)\). It includes the origin with value zero. The formula at the first stage with clock \(w\) is \(\chi_w=J(w)+D_0(w)v_w\), where \(D_0(X)=-X^2/4-5X/4+7/2\) and \(J(X)=X^3(3X^2-15X+20)/48\). Writing \(P(X)=X^2(X-2)/4\), note that \(K=J+D_0P\).

## A first fixed stage would force a cubic extension

Suppose a first nonzero fixed stage of normalized clock \(z\) intervenes after \(w\) but before the third Gaussian node. Write \(\lambda\) for its actual incoming sum on clock \(w\), \(\Delta=(w-2)(v_w-P(w))\), and \(I_z(h)=\int_0^z h(X)\,dX\). The row integrates degree-five scalar polynomials and annihilates \((Z-2I)\mathbf v,\ Z(Z-2I)\mathbf v,\boldsymbol\chi\). The total incoming weight on the sole dirty clock is zero, and the marked input vectors vanish there. Any repeat on a clean fibre has the same input values, also at 2. Thus
\[
  I_z(B)=-\lambda\Delta,\qquad I_z(XB)=-w\lambda\Delta,\qquad
  I_z(K)=-\lambda D_0(w)\Delta/(w-2).
\]
The first integral is nonzero since \(B\) is a square, including when the normalized interval is negatively oriented. The first two equalities fix \(w\); eliminating it from the third gives
\[
 w=\frac{z(5z^2-24z+30)}{2(3z^2-15z+20)},\qquad
 0=(w-2)I_z(K)-D_0(w)I_z(B)=
 \frac{z^4(z^2-6z+10)(5z^3-36z^2+90z-80)}{192(3z^2-15z+20)} .
\]
The quadratics are positive on the reals. The cubic \(5z^3-36z^2+90z-80\) has no root modulo 11 and retains degree three there, so it is irreducible over the rationals. Moreover \(w/z\) is not rational: its numerator and denominator as rational functions of \(z\) are nonproportional quadratics. Its being rational would give a nonzero polynomial of degree at most two vanishing at \(z\). It follows that the ratio \(w/z\) has degree three.

But \(w/z\) is the ratio of the **physical Gaussian node** \(sw\) and the **physical fixed node** \(sz\). Both belong to
\[
 \mathbb Q\!\left(\sqrt{15},\sqrt{(15+2\sqrt{15})/33},\sqrt{(15-2\sqrt{15})/33}\right),
\]
whose degree is a power of two. Indeed the fixed interior nodes are \(1/2\) and \((1\pm\sqrt{(15\pm2\sqrt{15})/33})/2\), and the donor's Gaussian nodes are \(t(1+j\sqrt{15}/5)/2\), \(j=-1,0,1\), for a fixed interior \(t\). A field of degree dividing eight cannot contain an element of degree three. This rules out the purported fixed stage **without prespecifying** \(s,x,y\).

It follows that all six distinct nonfixed clean sites precede any nonzero fixed clock. The same [nineteen-position count](../erk12-late-surplus-one-adjoint-solitary-offgauss-outer-prefix/README.md) now makes their first nine physical positions exact.

Finally, \(w\) cannot still be aligned. If it were, the signed cubic transfer law applied to this Gaussian and the earlier aligned Gaussian again forces them to be the outer pair, with \(e=4t/5\). The fifth-grade quartic \(K\) would give the aligned \(\chi\)-values on both extremes. Every clean predecessor of the Gaussian midpoint \(b\), including \(w\), would still satisfy \((Z-2I)\mathbf v=B(Z)\). But the donor then requires \(H_b=-25/128\) while the original clean-row formula gives \(1075/4096\), exactly as in the [two-outer comparison](../erk12-late-surplus-one-adjoint-solitary-offgauss-four-clean/README.md). Hence \(\Delta\ne0\).

Run the shared input verifier and then 'python3 check.py | diff -u check.expected.txt -' with SymPy. This argument narrows the original nineteen-stage chart, not the global nineteen-to-twenty interval.
