# The second independent profile must appear by stage 13

In the [fixed nine-row ERK12 branch of pure ranks \((f_5,f_6)=(5,7)\)](../erk12-nine-row-first-profile-departure/README.md), the first and second independent evaluations of the two prefix-zero weight-vector combinations occur by physical stages **12** and **13**, respectively, at every nonzero real dilation \(\rho\) of the prefix.

The previous result already gives those positions except at one scale. This proof removes that exception. It does not exclude a nineteen-stage completion or impose order twelve just by enforcing the rank constraints.

## 1. A second vector with the same initial vanishing

Use the normalized matrix \(T=A/\rho\), its abscissae \(x_i\), their diagonal \(X\), and the cubic defects \(e_i\) of the previous result. Its polynomials and two combinations have entries
\[
\begin{aligned}
K(x)&\coloneqq x(x-\tfrac12)(x-1),&
Q(x)&\coloneqq(x-\tfrac13)(x-\tfrac23),\\
h_i&\coloneqq(x_i-\tfrac12)(x_i-1)(x_i+27e_i),&
v_i&\coloneqq K(x_i)Q(x_i).
\end{aligned}\tag{1}
\]
As before, the first nonzero pair \((h_i,v_i)\) has \(h_i/v_i=9/2\). Thus the second independent pair is the first nonzero entry of \(\mathbf u\) below:
\[
 \mathbf u\coloneqq\mathbf h-\tfrac92\mathbf v,\qquad
 \mathbf s\coloneqq\mathbf h-18\mathbf v,\qquad
 \mathbf w\coloneqq(X-\tfrac{90}{181}I)\mathbf s.
 \tag{2}
\]
The grades of \(\mathbf u,X\mathbf u,\mathbf w\) are at most five, six, and six respectively. We need \(\mathbf w\) to vanish wherever \(\mathbf u\) does.

At \(x_i=1\) both are zero directly. At other clocks, the grade-six identity in the preceding proof gives just two possible labels, \(e_i=0\) or \(e_i=P(x_i)\), with \(P(x)\coloneqq -30+(586x-1220x^2+815x^3)/3\). In the first case, \(u_i\) is
\[
 -\tfrac94 x_i^2(x_i-1)^2(2x_i-1).
\]
Its roots make both \(h_i,v_i\) zero. In the second case, \(u_i\) is
\[
 \tfrac94(x_i-1)(2x_i-1)(3x_i-2)(3x_i-1)(181x_i-90).
\]
At the first four root values both \(h_i,v_i\) are zero. At the last, the extra factor in \(\mathbf w\) makes its entry zero. This shows the needed support implication on actual physical rows. It does not require \(\mathbf u\) or \(\mathbf w\) to have nonzero values exactly where an ordinary weight is nonzero.

The same factorizations give the two possible ratios at a row with \(u_i\ne0\) and \(x_i\ne1\):
\[
\begin{aligned}
\frac{w_i}{u_i}
 &=\frac{2(x_i-\tfrac{90}{181})(6x_i^2-6x_i+1)}
         {3x_i(x_i-1)}
 &&(e_i=0),\\
\frac{w_i}{u_i}
 &=\frac{2(271x_i-135)}{543}
 &&(e_i=P(x_i)).
\end{aligned}\tag{3}
\]

## 2. A second evaluation at stage 14 has no possible label

Let \(p_{\mathbf y}\) denote the nominal polynomial of a vector in (2), or of its clock multiple. Set
\[
 M_k(p)\coloneqq\int_0^1 p(t/\rho)(1-t)^k\,dt .
 \tag{4}
\]
The usual transposition of integrations gives \(\mathbf b^{\mathsf T}T^k\mathbf y=\rho^{-k}M_k(p_{\mathbf y})/k!\) when the grade plus \(k\) is at most eleven. In the preceding proof, \(M_6(p_{\mathbf u})\ne0\) gives a second independent evaluation by stage 13. The only remaining scale is the unique real root \(\rho\in(0,1)\) of
\[
 E(\rho)\coloneqq 55\rho^3-66\rho^2+30\rho-5=0.
 \tag{5}
\]
At this scale \(M_6(p_{\mathbf u})=0\) and \(M_5(p_{\mathbf u})\ne0\); the latter pays a second independent evaluation by stage 14.

Suppose it first occurs at 14. All three vectors \(\mathbf u,X\mathbf u,\mathbf w\) vanish through stage 13. Since \(T\) is strict on 19 stages, \(T^5\) cannot see coordinates after stage 14. Applying the same actual functional \(\mathbf b^{\mathsf T}T^5\) to these three vectors therefore determines their stage-14 ratios. The denominator is nonzero by \(M_5(p_{\mathbf u})\ne0\). In particular,
\[
 x_{14}=\frac{M_5(xp_{\mathbf u})}{M_5(p_{\mathbf u})}=\frac1\rho ,
 \qquad
 \frac{w_{14}}{u_{14}}=\frac{M_5(p_{\mathbf w})}{M_5(p_{\mathbf u})}.
 \tag{6}
\]
The middle equality follows by subtracting \(M_6(p_{\mathbf u})=0\) from \(M_5(p_{\mathbf u})\). The three tests cost \(5+5,6+5,6+5\) grades, so none uses an order condition beyond twelve.

To evaluate the last ratio use the nominal polynomials, obtained by setting \(e=0\) in (1). Integration of monomials uses \(\int_0^1 t^k(1-t)^5\,dt=k!5!/(k+6)!\). In particular
\[
\begin{aligned}
\rho^5 M_5(p_{\mathbf u})&=(33\rho^3-44\rho^2+22\rho-4)/2464,\\
\rho^6 M_5(p_{\mathbf w})&=(59400\rho^5-163515\rho^4+218295\rho^3
              -162932\rho^2+65100\rho-10860)/3344880.
\end{aligned}\tag{7}
\]
Using (5) yields
\[
 \frac{w_{14}}{u_{14}}
 =\frac{2(11385\rho^2-11872\rho+5113)}{543}.
 \tag{8}
\]
The denominator in (6) can also be checked here: \(\rho^6M_5(p_{\mathbf u})=-(32\rho^2-35\rho+10)/61600\) modulo \(E\); its quadratic has discriminant \(-55\).

Now substitute \(x_{14}=1/\rho=(55\rho^2-66\rho+30)/5>1\) in (3). For \(e_{14}=P(x_{14})\), subtracting that ratio from (8) gives, reduced by (5),
\[
 \frac{4}{2715}(21010\rho^2-20737\rho+9055).
 \tag{9}
\]
For \(e_{14}=0\), subtract the corresponding ratio and multiply by the nonzero factor \(x_{14}(x_{14}-1)\). The result is
\[
 -\frac{14}{13575}(79860\rho^2-63932\rho+13355).
 \tag{10}
\]
These quadratics have discriminants \(-330959031\) and \(-178820576\), respectively. Neither can be zero over the reals. Thus both possible physical labels at stage 14 are excluded. The second independent evaluation occurs by 13 at every scale, and the first occurs strictly before it.

## Check and scope

Use **python3 -B verify.py** with SymPy. The script verifies the two support factorizations, both label ratios, and the integral and polynomial reductions exactly. It uses the same rank-seven branch as the preceding first-departure proof and does not recheck the full tableau or its rank hypotheses. This is a written restriction supported by exact arithmetic, not a Lean certificate. In particular, earlier second departures and the rank-\((5,8)\) branch are untouched.
