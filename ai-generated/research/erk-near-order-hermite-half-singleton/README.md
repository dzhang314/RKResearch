# A zero-output singleton simplifies the even Hermite principal profile

This is a restricted result for the existing lifted, confluent Hermite algebra methods, not a new ordinary \(p\)-stage order-\(p\) tableau. The exact order and terminal reduction are established in the sibling balanced-Hermite and principal-profile packets.

Let \(p=2r+2\), \(r\ge2\), and \(n=p+1\). The algebra has an origin block of length \(r\), two singleton clocks \(a,d\), and a final monomial block of length \(r\) at one. We choose
\[
                  a=\frac{r+1}{2r+3},\qquad d=\frac12 .
 \tag{1}
\]
Then the terminal principal factorial-relative residuals are
\[
 \begin{gathered}
 E_c=\frac{(-1)^{r+1}}{\binom{p}{r}},\\
 E_0=E_{10}=E_{11}=\frac{E_c}{2(r+2)},\qquad
 E_{20}=0 .
 \tag{2}
 \end{gathered}
\]
In particular, every principal rooted tree **outside the fixed \(E_c\) terminal class** has absolute relative residual at most \(1/[2(r+2)]\). The immutable \(E_c\) class includes the chain residual \(-1\); it is unchanged by these choices. This is a meaningful comparison within the parameter family, where those fixed residuals cannot distinguish methods.

## 1. Why the zero output weight is allowed

The published two-singleton construction solves the final-block columns, and then the first singleton's column, using the rows of the final block. The square solve needs only the output weight at \(d\) and the highest final coefficient to be nonzero. It never divides by the first singleton's output weight \(b_a\). The remaining head columns follow by \(C(r)\); the same \(B(p),D(r)\), and additional scalar \(D(r+1)\) pairing on \(\mathbf c^r\) prove exact algebraic order \(p\).

The two singleton weights are the integrals of their Hermite cardinal polynomials. Up to nonzero denominators, their numerators are
\[
 \int_0^1 t^r(t-d)(t-1)^r\,dt,\qquad
 \int_0^1 t^r(t-a)(t-1)^r\,dt .
\]
The first vanishes at \(d=1/2\) by symmetry, so \(b_a=0\). The second is nonzero because \(a\ne1/2\). For the highest final coefficient the numerator is proportional to
\(\int_0^1 t^r(1-t)^{r-1}(t-a)(t-d)\,dt\).
Under the beta density proportional to \(t^r(1-t)^{r-1}\),
\[
 \mathbb E[(t-a)(t-\tfrac12)]
           =\frac{1-a}{2(2r+1)}>0 .
\]
All necessary denominators are nonzero. The linear construction therefore exists at (1) itself, not just as a singular limit of nonzero \(b_a\). Its coefficients are rational.

## 2. The five terminal values

Define the stage defect
\[
                 \mathbf q=A\mathbf c^r-\frac{\mathbf c^{r+1}}{r+1}.
 \tag{3}
\]
All products are in the separated product algebra. The defect is zero on the head block. The simplifying conditions and the extra pairing give \(\mathbf b^T\mathbf c^j\mathbf q=0\) for \(0\le j\le r\). On the nonhead algebra with defining polynomial
\[
              P_N(t)=(t-a)(t-d)(t-1)^r ,
\]
the functional \(g\mapsto\mathbf b^T\mathbf q\,g(\mathbf c)\) is thus a multiple of the top coefficient in the degree-\(<r+2\) power basis. Evaluation on the cardinal polynomial of the singleton \(a\) determines that multiple as \(b_a q_a P_N'(a)=0\).

Consequently the functional is zero on the whole nonhead algebra. The block at \(d\) has nonzero \(b_d\), and the final block's bilinear pairing is nondegenerate because its highest coefficient is nonzero. Hence \(\mathbf q\) is supported only on the zero-output singleton \(a\). In particular \(\mathbf b^T\mathbf q^2=0\). No inverse of \(b_a\) is taken.

The linear terminal-ratio identities from the principal-profile theorem hold unchanged at \(b_a=0\), either by their undivided derivation or continuity of the regular linear construction:
\[
 \begin{aligned}
 \frac{E_0}{E_c}&=1-\frac{n(a+d-2ad)}{r+2},\\
 \frac{E_{10}}{E_c}&=1-\frac{nd}{r+2},\\
 \frac{E_{20}}{E_c}&=1-\frac{na}{r+1}.
 \end{aligned}
\]
Here \(a+d-2ad=1/2\), so the first two ratios equal \(1/[2(r+2)]\), while the third vanishes. The two-large-child residual satisfies
\[
 E_{11}=2E_{10}-E_0+n(r+1)^2\mathbf b^T\mathbf q^2=E_0 .
\]
This proves (2).

Every heavy-child multiplier has absolute value at most the corresponding factor in the full chain reduction; their product is at most \(\binom{p}{r}\). The \(E_{11}\) class cannot be reached from a larger reduction, because its two large children already fill the entire principal grade. Formula (2) therefore gives the claimed bound for every flexible principal tree.

## 3. A sharp lower comparator within the terminal family

All of \(E_0,E_{10},E_{20}\) can reach the full chain multiplier \(\binom{p}{r}\): take a terminal subtree of order \(r+3\), then append \(r\) unary roots. For \(E_0\) choose two small children of sizes \(r,2\); for \(E_{10}\), one child of size \(r+1\) and one leaf; for \(E_{20}\), a unary child of size \(r+2\) whose children are all small. These examples exist for every \(r\ge2\). Thus the exact maximum relative residual outside the fixed \(E_c\) class is
\[
       \max\left(\left|\frac{E_0}{E_c}\right|,
                 \left|\frac{E_{10}}{E_c}\right|,
                 \left|\frac{E_{20}}{E_c}\right|,\ |E_{11}|\right).
 \tag{4}
\]
It is useful to bound the possible improvement of (1) in this objective without optimizing the signed square expression for \(E_{11}\).

Set \(A_0=r+1,\ B_0=r+2,\ n=A_0+B_0\), and put
\[
 x=E_{20}/E_c,\qquad y=E_{10}/E_c,\qquad z=E_0/E_c,\qquad
 k=A_0/(B_0 n).
\]
The first three terminal ratios satisfy
\[
               z=k(1-x)+y/n+2A_0xy/n.
 \tag{5}
\]
The minimum of \(z\) on the square \(|x|,|y|\le t\) occurs at \((x,y)=(t,-t)\): the bilinear function has its extrema at corners, and the other three corner values are larger for \(t>0\). Therefore
\(\max(|x|,|y|,|z|)\ge t_*\), where \(t_*\) is the unique positive root of
\[
            2A_0B_0 t_*^2+(B_0+1)n t_*-A_0=0 .
 \tag{6}
\]
Indeed a cap \(t<t_*\) makes even this minimum \(z\) exceed \(t\). Equality is attained by \(x=z=t_*,\,y=-t_*\).

The corresponding clocks \(a=A_0(1-t_*)/n,\ d=B_0(1+t_*)/n\) are distinct, nonzero, and lie inside \((0,1)\); \(a<1/2<d\) since \(0<t_*<k<1/(2B_0)\). The necessary guard at the final block is also nonzero. Its beta numerator after multiplication by \(2(2A_0-1)n^2\) is
\[
 2A_0^2+A_0+1
  -2A_0nt_* -2(2A_0-1)A_0B_0t_*^2 .
\]
The two subtracted terms sum to less than \(3A_0\) since \(t_*<1/(2B_0)\), while the leading expression exceeds \(3A_0\). Thus (6) is the exact minimax of the three ratios in the actual guarded family, although it need not minimize (4), which includes \(E_{11}\).

The minimum of (4) lies between \(t_*\) and \(1/(2B_0)\), the latter attained by the rational zero-output-singleton variant (1). Equation (6) implies \(2B_0t_*\to1\) as \(r\to\infty\). Hence (1) is asymptotically optimal for (4) within this family. No global optimality over all ordinary RK tableaux, no uniform signed-error dominance over ODEs, and no superiority in computational cost is asserted.

## Verification

The exact replay reuses the prior independently audited linear construction, changes only the two rational clocks and the separated Newton basis, checks both nonzero guards, confirms the defect is supported exclusively on the zero-output singleton, and reproduces (2) for even orders 6 through 20. For orders 6, 8 and 10 it additionally checks every tree through the principal grade using exact rational arithmetic, independently of the terminal statements. The symbolic identities (5)–(6) and beta numerator are checked in the same script. No new trajectory dataset or Lean verification claim.

Independent review: the benchmark research lane audited the zero-weight guard, exact defect support, all terminal classes, corner minimax and asymptotic comparison, with no gap identified. Its independent parametric construction also checks the zero-output singleton directly.
