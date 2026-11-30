# A real rank-preserving endpoint-corrected size-six mode

This is a strict, exact-real, 20-row tableau of **ordinary order exactly eight**. The construction pays every ordinary flat order-twelve condition (largest root child size at most six), preserves a true V10 carrier on the first nineteen rows, and has a genuinely different size-six response at the last physical clock. It does not solve the remaining high ordinary order conditions. The separate V7 gate rules out the fixed early anchor for order twelve without restricting the later real mesh.

## Exact original ingress

Use the fixed old rational B6 bank scaled to \(e=9/10\), and normalized new clocks \((x,y,d)=(19/20,3/5,3/20)\). The new truthful old B6 endpoint is absent; an old internal stage has that clock but is not the virtual B6 read. As in the deleted-endpoint starter, the first nine actual rows have full V5 rank and one nonzero size-five leakage. Its ratio \(\rho=H(ey)/H(ex)\) is fixed exactly by the original two primitive aliases \(U,V\). These row conditions are checked over rationals, with \(H(ex)=1\).

Let
\[
 J_5=X^5-\tfrac52 X^4+\tfrac{25}{11}X^3-\tfrac{10}{11}X^2+\tfrac5{33}X-\tfrac1{132},
 \quad k=XJ_5,\quad h=(X-1)k,\quad H=h/F.
\]
The five interior roots of \(J_5\), with 0 and 1, form the ordinary Lobatto-seven reference. Direct integration gives \(\int_0^1 h X^j=0\) for \(0\le j\le4\), sufficient for ordinary degree-eleven exactness with the seven cardinal masses. The real root at \(1/2\) is taken exactly.

For a first-nine-zero actual V6 input, the normalized primitive P is divisible by \(X^2(X-1)\), has degree at most six, and obeys \(P'(y)=\rho P'(x)\). Here the clock 1 in the primitive zero is normalized old e, not the physical endpoint. Its effective input is \(P'-P'(x)H(eX)\); this follows from the exact old B6 and the actual x/y leakage. Allow a receiving gauge in the span \(1,X,1/(eX-1)\) multiplying H, or equivalently use \(k(eX)/F(eX)\) times a quadratic. Choose it by exact interpolation at x, y, d. At d, the first new row is from the rank-nine V5 decoder, and this choice makes the receiving response automatically causal.

Write \(\sigma=H(ed)\). The quadratic \(F(eX)\) is determined from its three values \(h(ex),h(ey)/\rho,h(ed)/\sigma\), so \(\sigma F(eX)\) is affine in \(\sigma\). For each of three basis primitives, the numerator of the receiving correction after multiplication by \(\sigma\) is affine in \(\sigma\) and is exactly divisible by \(X(X-x)(X-y)(X-d)\). Take a basis with \(P'_0(x)=P'_1(x)=0\), \(P'_2(x)=1\). The d input adds the functional \((P'_i(d)-\sigma P'_i(x))_i\). Proportionality of the remaining response at u to this functional, with a live first component, is exactly two equations: one linear in \(\sigma\), the other at most quadratic. The live linear division produces one univariate polynomial in u, with an oriented simple real root near 0.26378792486353. The next first-input kernel is spanned by the cross product of the two true evaluations at d and u. Its remaining response polynomial divided by \(X-u\) supplies another simple root v near 0.71596593612419. The respective d/u/v evaluations are independent, and \(F\) has strictly negative discriminant. All removed factors and solver implications are exact. Intervals certify root existence, distinctness, genuine response and nonzero pivots, not equality by tolerance.

On the full true V6 input space, choose the quadratic gauge by interpolating at x, y, d the three actual differences from the nominal primitive, divided by \(k/F\). On V5 this reduces to the constant H leakage times \(X-1\), so every new row retains the original V5 semantics. On the first-nine-zero subspace this is precisely the kernel argument above; it proves the chronological u and v solves on all true original shape inputs. The actual first-ten, first-eleven and first-twelve V6 ranks are 10, 11, 12. All five interior reference rows are truthful B6 (185 reads); the provisional physical clock-one row deliberately has a nonzero \(k/F\) component. There is an actual size-six input with a nonzero coefficient of that component.

## Exact 14-site weights and the endpoint correction

Let \(Z\) be the product of the fixed physical clocks \(0,ex,ey,ed,eu,ev,1\), and \(N=Z[(X+1/4)(X-5/4)J_5+10^{-8}R_4]\). At each interior reference site a give \(R_4\) the value prescribed by
\[
 q_a Z(a)R_4(a)/F(a)^2=1/J_5'(a),
\]
where \(q_a\) is its exact ordinary reference mass. All seven complementary roots are simple real and distinct from the other effective clocks, and all 14 effective ordinary b masses are nonzero. The six old internal axes have zero ordinary output weight.

Use the reference functional \(\mu_F(B)=\sum_a q_a B(a)/F(a)\), and transfer it by the cardinal polynomials for N to physical weights, multiplying by F at each respective physical clock. The signed reference residues \(r_a=q_a N(a)/F(a)^2\) have moments through degree three zero by the barycentric identity; origin and endpoint residues vanish exactly. In particular \(\mu_F(N)=0\), so the transfer is exact on all numerator polynomials through degree fourteen. Equivalently on each physical site u the ordinary weight is
\[
 b_u=q_u-10^{-8} F(u)^2/[N'(u)J_5(u)],
\]
where \(q_u\) is zero except at physical 0 and 1. In particular \(b_{20}-q_1\ne0\).

The pure moments through degree eleven and \(bHX^j=0\) through degree six follow. For squares and cross products use \(N\) invertible modulo \(F\): either numerator \(h^2\) or \(hk\), after subtracting \(N\) times its affine quotient modulo F, is divisible by F. After division, the quotient has degree at most thirteen, which stays at most fourteen after multiplying by X. The reference read of the original product numerator divided by \(F^2\) is zero (h vanishes on every reference), and the affine repayment is zero by the stated signed residue moments. Thus \(bH^2=bCH^2=bH(k/F)=0\) on the actual physical mesh.

Let \(\gamma=q_1 k(1)/F(1)\ne0\). On effective sites the physical extra response mode is
\[
 B_i=(k/F)(c_i)-\frac{\gamma}{b_{20}}\,[i=20].
\]
It has six zero ordinary moments against \(1,C,\ldots,C^5\), since the only reference read of \(k/F\) is \(\gamma\) at one, and \(bHB=0\) since \(H(1)=0\). This is an actual physical defect, not a nominal endpoint reweighting. The code constructs the terminal row from \(bA=p=b(1-C)\). Fubini on a true V6 input transfers its polynomial primitive as usual, and the missing \(k/F\) reference atom is exactly the displayed endpoint term. Thus the actual last row produces the corrected B; the values match the exact predicted terminal differences on all 37 true V6 inputs. A separated size-six change is about -0.000583634262.

## Literal scope

The shown moments pay all flat products: at most one size-six child and one size-five child occur together through size twelve, so only the stated square, clock-weighted square and cross payments are needed. Fubini with \((1-X)X^j\) also pays five actual adjoints on V6. All 85 first-Beta reads through seven hold, and the remaining nonflat ordinary size-eight unary parents are paid by \(bA=p\). A full original leaf-graft evaluation evaluates 7,813 shapes; 200 ordinary through eight, 912 first-Beta flat, 1,653 ordinary flat and all 1,205 true V10 prefix-carrier reads replay. The first separated ordinary size-nine failure is the root with a leaf and a seven-bush, with residual in \((-0.00037250,-0.00037248)\).

On the first 19 rows, the common scalar numerator for actual responses through six is at most degree eight, and the provisional higher row entries use the same first-twelve decoder and same degree bound. By the true tree product degrees the prefix V6 through V10 ranks are 12, 15, 16, 17, 18 (lower ranks from original pivot frames). In particular \(F(c_i)/N_{13}'(c_i)\), with \(N_{13}=N/(X-1)\), is a genuinely nonzero V10 prefix null. Independently the actual all-20 V11 frame has rank 20. Thus this extra response has preserved the chronological V10 null that the earlier quadratic gauge lost.

~~~sh
python3 -B exact_mesh.py
sha256sum -c MANIFEST.sha256
~~~

Uses the fixed older exact rational bank and interval/shape dependencies, and the rational first-nine decoder from `erk12-beta-no-literal-e-quadratic-starter`. No Lean claim, approximate zero or new order-twelve width bound is made.
