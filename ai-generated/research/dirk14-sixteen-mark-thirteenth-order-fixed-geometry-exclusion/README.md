# Why changing the tableau alone cannot lift this sixteen-mark geometry to thirteen

Keep the scalar weights, marks and clocks of the [sixteen-mark construction](../dirk14-single-defect-sixteen-mark-real-order-twelve/README.md), the first nine rows and their **prescribed global** low-stage trace \(V_7=P_6+fP_3+h\), with its exact scalar projection. Keep the terminal marked clock \(1\). The other ten sites after row nine may be permuted arbitrarily, and none of the higher row coefficients or adjoints is prescribed. There is no order-thirteen completion on these data. The proof gives two different ways a changed geometry could escape. This is not an obstruction for arbitrary twenty-stage DIRK methods.

Use \(M_3=x(x-s)(x-m)\), \(K=T/M_3\), and \(Y=I-C\). Here \(T\) is the unscaled octic of the preceding packet, with \(T\perp P_5\), and \(f=F/L\) at its sixteen marked sites. We write \(\ell^\top=\mathbf b^\top\operatorname{diag}(\mathbf f)\). All nineteen declared weights are individually nonzero; the singleton \(h\) accounts for the only unweighted coordinate. For an order-thirteen completion \(d_j=\mathbf b^\top Y^j A-\mathbf b^\top Y^{j+1}/(j+1)\) annihilates \(V_{12-j}\) by the rooted-tree conditions.

## The extra ninth-size adjoint is available, not mandatory

For \(n=9,10,11,12\), the known through-\(n\) columns include \(P_{n-1}+fP_{n-4}+h\): multiply \(c^3f\), already of size seven, by further clock factors. Their respective ranks on the nineteen weighted rows are \(15,17,18,19\). Indeed a vanishing pair must have \(LP+FQ=0\), since its degree is at most fifteen and it vanishes at sixteen distinct marks. The polynomials \(L,F\) are coprime (otherwise \(G\) has a multiple root). Thus \(P=F D,\ Q=-L D\) with \(D\) vanishing at the three measured sites, where \(F\ne0\). The available degrees of \(D\) are respectively \(1,2,3,4\), giving the stated dimensions. The \(h\) column supplies the remaining hidden coordinate independently of the weighted rank.

It follows successively that \(d_0=0\), \(d_1=0\), and \(d_2=\gamma\ell^\top Y\): the possible weighted annihilators at sizes eleven and ten are respectively \(\langle\ell^\top\rangle\) and \(\langle\ell^\top,\ell^\top Y\rangle\) by the marked moments. The terminal entries of the adjoints are zero at clock one after \(d_0=0\), whereas the terminal mark is nonzero. At the penultimate clock \(y=1-c_{19}\ne0\), the first two full rows force \(A_{19,19}=y/2\), so \((d_2)_{19}=b_{19}y^3/6\). Thus an unmarked penultimate stage is impossible; otherwise \(\gamma=y^2/(6 f_{19})\ne0\).

At size nine there is a fourth weighted annihilator of the **known low columns**. Define
\[
 a\coloneqq K(1)/f_{20},\qquad
 r_i\coloneqq b_i(K(c_i)-a f_i)- \begin{cases}
 \displaystyle\int_0^1 K(x)\frac{M_3(x)}{(x-c_i)M'_3(c_i)}\,dx,&i\text{ an unmarked measured stage},\\
 0,&\text{otherwise}.
 \end{cases}
 \tag{1}
\]
This row vanishes at the terminal site and the hidden stage. It kills \(P_8+fP_5\): \(K P_8\) has degree at most thirteen, division by \(M_3\) and \(T\perp P_5\) reduce its integral to the three measured terms, and all the marked terms vanish by the verified moments. On the rough sites \(K=fQ_2\) cannot hold: it would give the polynomial identity \(LK=FQ_2\) and hence \(F\mid K\) although \(\deg F=7>5=\deg K\). Thus \(\ell^\top,\ell^\top Y,\ell^\top Y^2,r^\top\) are four independent annihilators of the known weighted columns; they exhaust that room by rank.

Both \(d_3\) and \(\ell^\top YA\) vanish on the **actual** \(V_9\), the latter since \(d_2=\gamma\ell^\top Y\) annihilates \(V_{10}\). Consequently both belong to \(\langle\ell^\top Y,\ell^\top Y^2,r^\top\rangle\), after using their terminal coordinates. It is important not to assume at this point that \(r^\top\) annihilates the entire \(V_9\). If its coefficient is nonzero in either row, it *does*: \(\ell^\top Y,\ell^\top Y^2\) already annihilate \(V_9\) by the \(d_2\) identity and the clock operation. We first exclude that case.

## If the extra row is used, a quintic coefficient must vanish three times

Take one of the three independent size-at-most-seven inputs vanishing at the first nine rows. Its scalar and marked parts are \(P=x(x-s)V_4,\ Q=(x-s)v\), with \(v=1,x,x^2\) in turn. At the five old marks other than \(s\) interpolate \(V_4(t)=-f(t)v(t)/t\); the unused singleton \(h\) cancels the second coordinate. Denote the input by \(\mathbf E\) and its new unary output by \(\mathbf W=A\mathbf E\). It vanishes on the first nine physical rows. Write \(\overline I\) for \(JP\) corrected by shifted Legendre polynomials of degrees six and seven to vanish at \(0,s\); it still has the same first six scalar moments as \(JP\). Let \(B_5,S_1\) be the quintic interpolants of \(-\overline I/f,\ T/f\) on the six old marks.

The six scalar moments of \(\mathbf W\) through degree five and the three \(\ell^\top C^j\) moments for \(0\le j\le2\) are specified by order thirteen. The zero \(\ell^\top C^2\) moment follows, if necessary, by expanding the lower moments and \(\ell^\top Y V_{10}=0\). Moreover \(r^\top\mathbf W=0\): the six scalar moments and (1) then determine its value at the fresh measured site \(m\), since its cardinal integral is nonzero (checked in the replay). The particular output \(\overline I+fB_5\) satisfies these ten conditions, including the value at \(m\): reduce \(\int K\overline I\) to the three measured sites as before, and use orthogonality of \(K\) to the two added Legendre polynomials. On the ten fresh rough coordinates the nine constraint rows are independent: \(LP_5+FQ_2\) has degree at most nine, so vanishing at ten sites forces an identity, and \(F\) cannot divide a nonzero polynomial of degree five. The measured-site condition adds a tenth dimension. Thus the remaining freedom on eleven fresh coordinates is exactly one-dimensional. It is generated by \(T-fS_1\), which satisfies the homogeneous conditions and is nonzero: otherwise \(LT=FS_1\) at all sixteen marks, hence identically, contradicting coprimality of \(F\) with both \(L\) and \(T\). Therefore
\[
 W=\overline I+\lambda T+f(B_5-\lambda S_1)
 \tag{2}
\]
on weighted coordinates; there is no interpolation hypothesis on the high tableau here.

Since \(r^\top V_9=0\), the further condition \(r^\top Y W=0\) applies. The contribution of \(\overline I\) is zero by the three-site quadrature with test polynomial \(y\overline I\) through degree eight. The contribution of \(T\) is zero by \(\kappa T=f^2+Sf\): \(yK\) has degree six, so both resulting marked moments vanish. For \(f(B_5-\lambda S_1)\) the only surviving term is a nonzero constant times its top quintic coefficient, because
\[
                  \sum_i b_i f_i c_i^{11}=\kappa L_4/G_{16}\ne0 .
\]
Here and below coefficients with numeric subscripts denote leading powers. Hence \(B_5-\lambda S_1\) has degree at most four. Finally \(\ell^\top C^3W=0\) follows from the actual \(d_2\) identity on \(C^2 W\in V_{10}\) and the lower marked moments. In (2) only the leading scalar \(\lambda T\) can contribute: \(f^2(B_5-\lambda S_1)c^3\) has clock degree at most seven, and \(\overline I\) has degree at most seven. Thus \(\lambda=0\) and necessarily \([x^5]B_5=0\).

For the three original inputs these coefficients lie respectively in \((-109573,-109572),(-82675,-82674),(-62689,-62688)\). This obstruction is at the forward end; moving the remaining sites in time cannot fix it.

## If the extra row is not used, no terminal ordering works

Now \(d_3=\ell^\top Y(\alpha+\beta Y)\), \(\ell^\top YA=\ell^\top Y(\sigma+\tau Y)\). Consider the last four sites, use \(y_i=1-c_i\), and for column \(j\) write \(u_i=b_i a_{ij}/b_j,\ i\ge j\). The five complete rows impose
\[
 \sum_i(1,y_i,y_i^2,y_i^3,f_i y_i)^\top u_i=
 \big(y_j,\ y_j^2/2,\ y_j^3/3+\gamma f_j y_j,\
 y_j^4/4+f_jy_j(\alpha+\beta y_j),\ f_jy_j(\sigma+\tau y_j)\big)^\top .
 \tag{3}
\]
The penultimate case determines \(\gamma\) as above. In columns nineteen and eighteen the first three moments already fix the physical taps (only the first two are needed at nineteen). If \(f_{18}=0\), either nonzero residual in the last two equations at eighteen is fatal. Otherwise their values in these two columns uniquely fix all four constants \(\alpha,\beta,\sigma,\tau\). At column seventeen the five right-hand sides must be spanned by its four available evaluation columns; the five-by-five augmented determinant must vanish.

There are \(10\cdot9\cdot8=720\) ordered triples for stages 17,18,19 from the nine fresh rough points and the single fresh measured point. Seventy-two fail at the unmarked penultimate site, seventy-two at the unmarked antepenultimate site, and all remaining 576 have a nonzero determinant of (3), of absolute value greater than \(6.796\cdot10^{-11}\). This exhausts the second case. When changing the scalar geometry, (3) gives a small terminal gate; alternatively the forward quintic conditions directly target the first case. Neither test excludes other geometries.

Run replay.py with Python and python-flint alongside the pinned construction packet. This is a mathematical exclusion with exact root definitions and outward interval signs, not a native Lean result.
