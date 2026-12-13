# Reverse commutator and ordinary tap restrictions for the remaining late pole

**Exact scope.** Use the moving weighted-literal-origin live-pool triple
of the [original stage-window theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-stage-window/README.md) on the real
ordinary width-twenty DIRK14 rank tuple
\((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), hidden cubic, strict cyclic support \(R\),
and active pole of clock \(\rho\). The three ordinarily weighted
exterior cleans are literal \(O\), then proper \(a,t\); the
unique ordinarily weighted pole \(\omega\) is strictly after \(t\).
The unweighted pole peers precede \(t\).
Take \(\Lambda\ne0\), no nominal clock \(a,t,\rho\) numerical one,
physical \(a=8\), and \(\operatorname{idx}(\omega)\ge15\).
The first proper clean is genuinely explicit under the stage-window
theorem. This packet gives an exact signed commutator replacement
for the shorter suffix and a distinct ordinary terminal-tap bound.
It does not exclude all of physical \(\omega=15\) or \(19\).

Write \(K=CA-AC-A^2\), \(B=A^\mathsf T\) and use the
[genuine weighted contrast](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-weighted-suffix/README.md#1-the-original-pure-reverse-commutator-and-the-cleared-suffix-relation)
\(h=b\odot P(c)-\xi T_3(C)\), supported on the four actual
\(O,a,t,\omega\), where \(h_t=b_tP(t)\ne0\),
\(h_\omega=b_\omega P(\rho)\ne0\).
Here \(P\) is the monic complementary quartic,
\((X-a)(X-t)(X-\rho)P\propto W_\Lambda=H-\Lambda L_7\),
and \(b_kP(c_k)=\xi_k T_3(c_k)\) on all off-pole \(R\),
with \(T_3(\rho)=0\). All strict raws after \(\omega\)
are off-pole \(R\) with distinct clocks and nonzero
\(\xi\) entries; their ordinary weights need not vanish.

## 1. Signed shorter-suffix identity, with \(\omega=15\) isolated

Let \(m=20-\operatorname{idx}(\omega)\le5\) and
\(W_s(X)=\prod_{k>\omega}(X-c_k)\).
The true pure \(K^\mathsf Th\in M_6=\xi\mathcal P_5(C)\)
vanishes at all strict later raws by transpose causality.
Consequently
\[
 K^\mathsf T h=\xi\, W_s(C)L(C),\qquad \deg L\le5-m.
\tag{1}
\]
Interpret the right side as a column with entries
\(\xi_k W_s(c_k)L(c_k)\). This uses the actual nonzero
signed entries and simple off-pole suffix labels, not ordinary
weight zeros. The original rows \(O,a\) of \(K\) are zero:
at \(O\) the first original row is zero, and at \(a\) use
the stage-eight theorem. Thus (1) is precisely
\[
                 h_t K_{t,k}+h_\omega K_{\omega,k}
                            =\xi_k W_s(c_k)L(c_k)
                            \quad\text{for every }k .
\]
At the last actual support \(\omega\) of \(h\),
the left side is \(-A_{\omega\omega}^2h_\omega\).
Because \(W_s(\rho)\ne0\), this fixes
\[
                    L(\rho)=
           -\frac{A_{\omega\omega}^2 h_\omega}
                        {\xi_\omega W_s(\rho)} .
\tag{2}
\]
At the actual exterior \(t\) the right side is zero
since \(\xi_t=0\), giving the exact surviving relation
\(h_\omega K_{\omega,t}=h_t A_{tt}^2\).

For physical \(\omega=15\) there are five strict raws,
so \(L\) is exactly the constant in (2). Equivalently
\[
     K_{\omega,k}=-\frac{h_t}{h_\omega}K_{t,k}
       -\frac{A_{\omega\omega}^2}{\xi_\omega W_s(\rho)}
                      \,\xi_k W_s(c_k).
\tag{3}
\]
This is an exact rank-one signed correction to the
proportional-row identity. In particular the pure
commutator is globally zero in this placement if
\(A_{\omega\omega}=0\). If also \(t=14\), that explicit
adjacent pole is impossible by the
[verified adjacent explicit-pole obstruction](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-adjacent-explicit-pole-exclusion/README.md),
so \(A_{\omega\omega}\ne0\) in physical \(t=14,\omega=15\).
For physical \(\omega=16,17,18,19\), the degree bound
on \(L\) is instead \(1,2,3,4\), respectively. Even with
\(A_{\omega\omega}=0\), (2) there pays only a further
root at \(\rho\), not global vanishing. Neither (1) nor
(3) supposes either genuine reverse primitive error is
zero at a ordinarily weighted off-pole row.

## 2. Exact ordinary moments at the weighted pole

The true original ordinary adjoint errors are
\[
 D_j=A^\mathsf T\bigl(b\odot(1-c)^{j-1}\bigr)
                         -b\odot(1-c)^j/j\in M_j
                  \qquad (j=1,2,3).
\]
The inclusion follows by testing on \(E_{13-j}\)
and using Fubini at the exact order-fourteen grade.
The true \(M_1=0\) since \(e_{12}=20\); the genuine
[early reverse flags](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-equal-support-and-strict-pole-ingress/README.md) give
\(M_2=\mathbb Rq,\ M_3=\operatorname{span}(q,Cq)\),
\(q=\xi m(C)\) with \(m(\rho)=0\). Accordingly all
three \(D_j\) vanish at the actual weighted pole,
not because its own ordinary weight vanishes.
Put \(x=1-\rho\ne0\). In coordinates normalized by
\(u=(1-c)/x\), the true row-\(\omega\) transpose
equations for \(j=1,2,3\) give the exact unit-interval
scalar quadrature through degree two on the node
\(1\), of weight \(A_{\omega\omega}/x\), and later
nodes \((1-c_k)/x\), of weights
\[
                        A_{k\omega} b_k/(x b_\omega).
\tag{4}
\]
This follows by dividing the \(j\)-th equation by
\(b_\omega x^j\), so the model moments are \(1/j\).
Here “nonzero later weighted contribution” means
\(A_{k\omega} b_k\ne0\), not just a nonzero entry
of either factor. Future labels are off-pole and
distinct, hence distinct from the node \(1\).

There must be a nonzero later weighted contribution:
the node \(1\) alone cannot give moments \(1,1/2\).
Thus physical \(\omega=20\) is impossible. If exactly
one such contribution occurs, at a raw \(\ell\) of
normalized clock \(u\), test degree two
\((X-1)(X-u)\). Its integral is \(-1/6+u/2=0\),
so \(u=1/3\). The moments of 1 and \(X\) then
give normalized weights \(1/4,3/4\), respectively.
Equivalently the true original values are
\[
 c_\ell=(2+\rho)/3,\qquad
 A_{\omega\omega}=(1-\rho)/4,\qquad
 b_\ell A_{\ell\omega}=3(1-\rho)b_\omega/4 .
\tag{5}
\]
If \(A_{\omega\omega}=0\) there must be at least
two nonzero later contributions. Formula (5)
is unconditional in its one-contribution scope;
for \(\omega=19\) that contribution must be at
actual row twenty, but the placement is not
excluded in general.

## 3. Sharper bounds in the zero ordinary mark branch

Take \(T_3=0\) as an exact polynomial.
Outside \(O,a,t,\omega\) any ordinarily weighted raw
is an off-pole singleton root of \(P\), by the true
mark \(b_kP(c_k)=0\) there and the exact zero weights
at \(s,i,j\). In fact all four roots of \(P\) occur
as ordinarily weighted actual singleton raws. Otherwise
the original ordinary quadrature would have at most
six distinct nonzero weighted labels: \(a,t,\rho\)
and at most three more. The polynomial \(X\) times the
squared factors at all these distinct nonzero labels
has degree at most thirteen, vanishing quadrature sum
(including the literal weighted origin), and strictly
positive integral on \([0,1]\). This contradicts original
order fourteen. Thus \(T_3=0\) means exactly eight
actual ordinarily weighted rows in this chart.

Use one preparatory scalar fact from the first explicit
mask in the [7-adic proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-adjacent-explicit-pole-exclusion/README.md#2-unit-and-small-clock-regimes-at-7).
It is independent of the adjacent-pole equation: the
true \(A_{aa}=0\) mask pays \(J[XQ](a)=0\),
\(Q=(X-\rho)P\), with all actual scalar factors and
the nonzero \(N_F\) degree-sixty norm as in that proof.
This makes \(a,\Lambda\) and the roots of \(W_\Lambda\)
algebraic. At a place above \(7\), \(v_7(\Lambda)>0\),
since otherwise all the monic-clock roots would be units
and the first true primitive would have a unique
\(1/7\) leading pole. The reduction of the ensuing
integral \(W_\Lambda\) is \(\overline{3432}X^6\);
its reciprocal has a simple zero at zero in reduction,
and its degree-seven term before reduction has positive
valuation. Equivalently the last Newton segment has
length one. There is exactly one negative-valuation
root and all the other six have positive valuation.
No original coefficient place beyond the algebraic
scalar roots is needed.

In the zero-mark case, a lone future nonzero weighted
contribution in (5) would come from an actual off-pole
\(P\) root, since its \(b_\ell\ne0\). If \(\rho\) has
positive valuation, \((2+\rho)/3\) is a unit, not a
root of \(W_\Lambda\). If \(\rho\) is the unique large
root, \((2+\rho)/3\) is a distinct second large root
(the equality would give \(\rho=1\)). Again impossible.
Thus \(T_3=0\) requires at least **two** later nonzero
weighted contributions and physical \(\omega\le18\).

If \(T_3=0\) and \(A_{\omega\omega}=0\), two later
nonzero weighted contributions would be the only nodes
in the actual degree-two rule. Their two clocks
\(c_u,c_v\) are distinct \(P\) roots by their nonzero
ordinary weights. In original clock units the true
rule on \([\rho,1]\) would then force
\[
                         \int_\rho^1 (X-c_u)(X-c_v)\,dX=0 .
\tag{6}
\]
Here are all possible leading terms at the same
\(7\)-place, with denominators at most three units:

* If \(\rho,c_u,c_v\) are all small, the integral
  reduces to \(1/3\).
* If one donor \(c_u\) is large, \(\rho,c_v\) are
  small. In
  \(\int_\rho^1 X(X-c_v)-c_u\int_\rho^1(X-c_v)\),
  the first term is integral and the second has the
  uniquely negative valuation \(v_7(c_u)\), because
  its integral factor reduces to \(1/2\).
* If \(\rho\) is large, both donors are small and
  the monic quadratic primitive's term \(-\rho^3/3\)
  has strictly lower valuation than its other lower-limit
  terms and all integral upper-limit terms.

Thus (6) cannot vanish. In the zero-mark **explicit**
pole branch at least **three** later nonzero weighted
contributions are required, so physical \(\omega\le17\).
These conditional sharper bounds leave the nonzero-mark
\(\omega=19\) Radau placement (5) open, and do not
exclude general physical \(\omega=15\). No replay was run.

## 4. A strict \(E_6\) mark for physical \(t=12\) and \(\omega\ge15\)

Keep all the above hypotheses and take physical \(t=12\).
The strict-prefix construction in
[the compensated crop, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-weighted-origin-moving-stage-eight-twelve-thirteen-crop/README.md#1-exact-strict-prefix-kernel-and-restoration-at-the-weighted-pole)
uses no adjacency until its final rank-restoration read.
In particular both unweighted pole peers \(i,j\) are
already before \(a\), and the strict \(t\)-prefix
contains precisely six distinct off-pole \(R\) clocks:
the other five rows there are \(O,s,a,i,j\).
Write \(W_6\) for their monic hull.

At least four of these six clocks have \(P(c_k)\ne0\).
Indeed, three or more dead \(P\)-heads would give three
distinct roots of \(T_3\), using the division-free
\(b_kP(c_k)=\xi_kT_3(c_k)\) and \(\xi_k\ne0\) at each.
Together with the different pole root \(\rho\), this
would make \(T_3=0\). There would then be at most one
possible ordinarily weighted row after \(\omega\):
every such row has an actual \(P\)-root clock, and
at least three of the four distinct \(P\)-roots have
already occurred on their unique off-pole \(R\) raws
before \(t\). This contradicts the at-least-two bound
of §3. In particular this argument does not need those
three earlier raws to be known ordinarily weighted
before it establishes \(T_3=0\).

Let \(f=Q(c)+vD(C)+z\in E_6\) be the nonzero
strict-prefix kernel input of that same crop construction,
normalized by \(Q+PD=W_6\). Its quadratic \(D\) is
interpolated at \(0,a,\rho\) by the two exterior zeros
and the signed sum at \(i,j\); \(z\in Z\) clears the
actual pole pair and \(s\). It is zero on the entire
strict prefix before \(t\). The true \(K(E_6)\) is
contained in \(Z+v\mathcal P_4(C)\) and is zero at
the three exterior cleans and at the actual weighted
pole. Indeed only the scalar \(XL_7\) line could
otherwise remain, and the whole original row \(a\) of
\(K\) is zero with \(a L_7(a)\ne0\). The crossed
two-diagonal result gives \(A_{tt}\ne0\), as in the
crop theorem. Hence \(0=(Kf)_t=-A_{tt}^2 f_t\),
so \(f_t=0\) too.

In fact \(Kf=0\) globally. To see this, write
\(Kf=z_*+vU_4(C)\) with \(z_*\in Z\), \(\deg U_4\le4\).
Causality makes \(Kf\) zero at the actual \(i,j\)
and at all six earlier off-pole \(R\) raws. The
signed pairing on \(i,j\) annihilates \(z_*\) and gives
\(S P(\rho) U_4(\rho)=0\), with \(S P(\rho)\ne0\).
The at least four earlier live off-pole heads give
four further distinct roots of \(U_4\). Therefore
\(U_4=0\), and the zero values at \(i,j,s\) give
\(z_*=0\).

Physical row 13, denoted \(d\), is an off-pole \(R\)
singleton, because \(t\) is row 12 and \(\omega\ge15\).
Its clock differs from all six strict off-pole labels.
Thus \(f_d=W_6(c_d)\ne0\). As every earlier actual
coordinate of \(f\) is zero, the diagonal of the
genuine original lower-triangular \(K\) gives
\[
                     0=(Kf)_d=-A_{dd}^{\,2} f_d,
                     \qquad A_{dd}=0 .
\]
This does not assert that the whole row \(d\) of \(K\)
vanishes, or that the first thirteen rows form an
order-seven quadrature. It also does not impose an
ordinary zero weight at any live-head row.
