# Real DIRK14 M6 (1,2): high exterior counts fail at the earlier mismatched proper head

**Exact scope.** Original real ordinary width-19 order-14 lower triangular
tableau, full \(E_{11}\), true M6 gain \(E_7\to E_8\), actual
\((k,z)=(1,2)\), zero numerical \(bw\) pools and \(F_4=U_f\).
Use the original terminal \(G=xD,S\) and actual simple eight-head hull \(K\).
Assume \(J_*=\gcd(G,S)\) has roots \(0,a\) with \(a\) proper,
\(\gcd(G,K)=x-a\), and the true reverse-core clock \(\theta\ne a\).
The physical \(a\)-head \(h_a\) precedes the clean \(a\)-row \(i\), with
genuine mismatch \(\Delta_a=f(a)+u(a)w_{h_a}\ne0\) for
\(f=G/J_*,u=S/J_*\). Then at most five exterior head contacts can occur
in the literal prefix strictly before \(h_a\), as defined below.
Both diagonals and \(u(a)=0\) are covered; lower counts and \(\theta=a\)
are not claimed.

## 1. Actual forward pivot and earlier head labels

Use the [distinct clean/fitted theorem](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-single-overlap-origin-canceled-proper-distinct-clean/README.md)
§1. Scale \(f,u\) together so \(f\) is monic on the five other proper
fixed roots \(R\); \(u\ne0\) has degree at most one, is coprime to \(f\),
and does not vanish at any exterior head. It may vanish at \(a\).
The true bands are \(F_6=U_f+wP_2(c)\) and \(F_7=U_f+wP_3(c)\).
There is **no** grade-five saturation or \(wu\in F_5\) assumption.

The true \(R_6=C(f(c)+u(c)w)+g\) with \(g\in U_f\) can be supported
just on \(h_a,i\) and the literal terminal: at noncanceled labels
divide the original terminal relation by \(J_*(t)\ne0\), not by \(u\);
\(C\) erases all zero raws; at \(a\) erase its genuine local masks.
The actual values at \(h_a,i\) are \(a\Delta_a,a f(a)\).
Thus \(h_a\) is the first physical support; \(Y=AR_6\) is zero strictly
before it and has true scalar \(T=I[xf]\), \(Ip(x)=\int_0^x p(t)\,dt\),
with error \(U_f+wU_3(c)\), \(\deg U_3\le3\).

On the complete physical prefix strictly before \(h_a\), select an
exterior head label \(t\) precisely when its unit restriction is not
matched by the genuinely localized \(U_f\) there. The true localized
terminal relation makes \(w=-(f(t)/u(t))\,1\) modulo \(U_f\) on that
prefix, including at \(\theta\) or any earlier numeric-one repeats
(the literal terminal is not in this prefix). At a head outside
\(\theta\), the unit detector is the one actual unmasked head.
There is no solitary carrier assumption at headed \(\theta\).
For the simple hull \(\Omega\) of selected labels, \(j=\deg\Omega\le7\),
the actual \(Y\) zeros give
\[
 uT-fU_3=\Omega A_*,\qquad \deg A_*\le8-j,\qquad
 \Omega(t)A_*(t)=u(t)T(t)\ne0\quad(t\in R).
\]
Here \(T(t)\ne0\) is fixed algebraic arithmetic. No reverse cut or
ordering of \(i\) relative to these five fixed roots is used.

## 2. Genuine grade-six matched advances

For \(j=6,7\) and \(0\le v\le7-j\) use \(p_v\in P_6\) uniquely
specified by \(p_v(0)=p_v(a)=0\) and
\(p_v(t)=T(t)t^v/A_*(t)\) for \(t\in R\).
Set \(Q_v=(u p_v-\Omega x^v)/f\). The numerator vanishes at all five
\(f\)-roots and has degree at most seven, so this is exact polynomial
division by monic \(f\), with \(Q_v\in P_2\). This costs genuine grade
six, including constant \(u\) and \(u(a)=0\).

Every raw strictly before \(h_a\) can be matched by actual \(U_f\):
- At exterior heads the selected-unit criterion and
  \(u p_v-fQ_v=\Omega x^v\) give precisely the earlier matching.
- At fixed \(t\in R\) there is no head. The actual \(Y=0\) on that
  part of the prefix and the nonzero \(T(t)\) put its unit in the
  prefix restriction of \(U_f\). This includes split/nonclass \(\theta=t\);
  no coordinate-class assumption.
- At \(a\), \(h_a,i\) are not earlier and the remaining coordinates
  are genuine \(U_f\) masks by the full raw trace outside \(\theta\).
  At zero the scalar anchor matches and \(w|_0=0\).
- At every other unheaded clock, the true terminal relation gives its
  nonterminal unit in \(U_f\). This includes numeric-one repeats.

Sum the independent local matches by clock invariance. The compensated
input and its advance vanish throughout the same actual strict prefix.
The advance has scalar \(Ip_v\) and error \(U_f+w\widetilde U_3\).
Its weighted numerator divided by \(\Omega\) has degree at most \(8-j\)
and the five fixed samples \(A_*(t)I p_v(t)/T(t)\). No value at \(h_a\)
or assumption on its diagonal is used.

## 3. Exact characteristic-zero certificates

Let \(z\in\mathbb R^n\), \(n=9-j\), be the nonzero coefficient vector
of \(A_*\), \(L_t(z)=A_*(t)\), and \(J_t=\prod_{s\in R,s\ne t}L_s\).
All \(L_t(z)\ne0\) at a candidate. Clear their product in the true
scalar inputs: interpolate \(p_v(t)=T(t)t^vJ_t\) with the same anchors.
The forbidden coefficients of degrees \(9-j\) through four at the
five output samples give homogeneous quintics \(\sum_t c_t J_t\)
with fixed linear \(c_t\), four for \(j=6\) and three for \(j=7\).

Use homogeneous degree \(m=8\) for \(j=6\), \(m=7\) for \(j=7\).
The map from the five slots \(J_tP_{m-4}^{\rm hom}\) to polynomials has
kernel exactly \(r_t=L_t h_t,\ \sum_t h_t=0\): mod \(L_t\) only the
slot \(t\) survives and \(J_t\) has no \(L_t\) factor; then divide by
the common product. The kernel is generated by the degree-\((m-5)\)
multiples of four differences \(L_t e_t-L_{t_0}e_{t_0}\).
The image dimensions are \(75-40=35\) and \(20-12=8\).
The two exact replays show the degree-\(m\) multiples of the genuine
gates span these full images. In particular at \(j=6\) the earlier
degree-seven rank would not suffice for only four generators.

Both backends check all six fixed assignments at four complete
split primes 1237, 1361, 202751, 202987, preserving leading coefficient
429, root and anchor differences, primitive denominators, and \(T(t)\).
The represented checker adds the exact coefficient kernel rows and
gets ranks 75 / 20. The independent expanded checker uses rational
Vandermonde, coefficientwise integration and a separate elimination
order, getting 35 / 8 directly. The nonzero minors lift at a place
above each complete prime for the characteristic-zero root data.
No unknown tableau coefficient or cofactor is reduced.
Thus all \(J_t\) times monomials of degree \(m-4\) lie in the true gate
span; at a candidate use any nonzero coordinate's power to contradict
\(J_t(z)\ne0\). Lower cofactor degree and projective directions are
included by the homogeneous calculation.

The [older saturated calculation](../dirk14-m6-one-two-zero-bw-h2-gap-six-seven-forward-exit/README.md)
is pinned for the interpolation construction only. None of its
additional grade-five generators is used. This does not provide a new
unrestricted stage bound.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~
