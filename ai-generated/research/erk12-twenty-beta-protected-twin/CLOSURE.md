# The protected-twin ghost cannot complete this rank-slack chart

Let a real strict 19-stage array have six rough physical sites
\(2,3,4,5,6,8\) and thirteen distinct active clocks, with
all the last four sites active. Suppose:

* All profiles through size five are honest on the active sites,
  the actual full grade-five rank is ten, and on the active
  sites the size-five child primitive corrections have the form
  \(R(C)L_t(C)/F(C)\) of the entrance, with
  \(\deg F=2,\ \deg R\le6,\ \gcd(R,F)=1\), no zero of \(F\)
  at a physical active site, and the \(L_t\) span all affines.
* The physical rows \(5,6,7\) share the clock \(e\); row 7 is
  their strict incoming average (of 5 and 6). Their actual
  child primitives agree through child size three, and
  disagree at some child of size four. Thus
  \(\Omega=e_7^T-(e_5^T+e_6^T)/2\) kills all
  \(\mathcal V_8\) and does not kill the double-child variance
  of size nine. No other nonflat rank condition is assumed.

Then there is **no** true first-Beta row \(p\) through eleven
together with a nonzero true null \(\Theta\) through ten.
This theorem does not posit that \(p\) vanishes on rough
coordinates; it follows. It does not claim that general
19-stage first Beta eleven is impossible.

## The flat ranks and their actual consequences

The \(\mathcal V_n\) are the spans of literal normalized rooted
derivatives. Five independent true rough-only vectors occur
in \(\mathcal V_5\): projection onto the active coordinates
has rank five from the pure degree-four polynomials.
Any such vector has identically zero nominal polynomial,
because that polynomial vanishes on thirteen distinct sites.
The variance tree of size nine minus the same-size bush
is also supported only on the rough sites, and its nominal
target is zero. It separates \(\Omega\), giving the sixth
rough-only vector. Thus a true \(p\) kills all six rough sites,
as does any true \(\Theta\).

For each \(6\le n\le10\), the projected flat span contains
every rational state \(M(C)/F(C)\) with \(\deg M\le n+1\):
bushes give \(F\mathbb R[X]_{\le n-1}\); subtracting the
size-six bush from actual unary size-six trees gives the
two-dimensional remainder space \(R\mathbb R[X]_{\le1}\)
modulo \(F\). Conversely all flat states have this numerator
degree, because through size ten no flat has two size-five
children, and the smaller primitives are honest. This proves
the flat ranks at grades eight to ten are \(15,17,18\).
In particular a true through-ten \(\Theta\) must be a
nonzero scalar times \(F(c_i)/N'(c_i)\) on the active set
with nodal \(N\), and zero outside. All thirteen entries
on that set are live.

The true leaf shifts of \(\Theta\), alongside the true
\(\Omega\), now determine the *entire* actual spaces:
\[
\begin{split}
 \mathcal V_8&=\ker(\Theta,\Theta C,\Theta C^2,\Omega),\\
 \mathcal V_9&=\ker(\Theta,\Theta C),\\
 \mathcal V_{10}&=\ker\Theta .
\end{split}
\]
The displayed rows are independent, since the \(\Theta\)
shifts are independent on the active set and \(\Omega\)
has nonzero rough entries. Thus passing from flats to all
rooted profiles has not been assumed; the stated null
forces these exact dimensions.

## The late chain and the alignment step

We recall the actual late-chain calculation from the
[terminal-alignment lemma](../erk12-beta-terminal-alignment/README.md).
Its intermediate alignment alternatives require only the
late chain below, so they also apply when \(\mathcal V_8\)
has the extra, early-supported \(\Omega\).
For \(w\) true with density \((1-X)^m/m!\), write
\[
 T_{j+1}^{(m)}(X)=
    \frac{\int_X^1(1-t)^m t^j\,dt}{(1-X)^m}.
\]
It is a polynomial and actual leaf and unary extension give
\(w C^j A v=wT_{j+1}^{(m)}(C)v\)
on \(\mathcal V_n\) whenever \(n+j+1\) was paid. In particular
\(r=p(1-C)/2\) is true with \(m=2\) through ten.

Take \(a,b\) as the first two of the last four distinct
physical clocks, \(B\) their four-site nodal, and \(v\) supported
there with values \(1/(\Theta_i B'(c_i))\).
Then \(\Omega v=0\) by early support, the other three nulls
vanish by the cardinal identity, and \(v\in\mathcal V_8\).
Strictness and the last two exact spaces give
\[
 Av=\kappa u,\qquad u=(C-a)v,\qquad
 Au=\lambda(C-b)u .
\]
Let \(m_j=p C^j v,\ P_j=m_{j+1}-a m_j,\ 
U_j=pT_{j+1}^{(1)}(C)u\).
The genuine size-eight and size-nine tests give
\(pT_{j+1}^{(1)}(C)v=\kappa P_j\) for \(j=0,1,2\),
and \(U_j=\lambda(P_{j+1}-bP_j)\) for \(j=0,1\).
Integration by parts, or direct degree-three polynomial expansion,
gives \((1+\kappa)U_j=\kappa(P_{j+1}-aP_j)\)
for \(j=0,1\). The displayed late chain is the sole rank use
in the ensuing scalar calculation:

* If \(\kappa=0\), the first three tests give equal
  \(m_0,m_1,m_2,m_3\). On the four-site cardinal basis this
  means \((1-c_i)p_i/\Theta_i\) is constant; thus \(r\)
  aligns with \(\Theta\) there.
* For \(\kappa\ne0,-1\), if the two pairs
  \((P_0,P_1),(P_1,P_2)\) are independent the two equations
  force \(a=b\). For \(a\ne1\) in the dependent case, either
  \(P_0=P_1=0\) or \(P_j=P_0 t^j\).
  For \(t\ne1\), the literal integral moment ratio
  \(U_1/U_0=(1+2t)/3\) cannot equal \(t\); for \(t=1\)
  the zero \(U_j\) contradicts \(a\ne1\).
  Consequently \(m_0=m_1=m_2=0\), which makes \(p/\Theta\)
  constant on the last four. For \(\kappa=-1\), the transfer
  identity instead gives \(P_{j+1}=aP_j\); the same ratio
  argument for \(a\ne1\) gives that alignment.
* For \(a=1\) the initial three tests have the triangular
  form
  \((1+2\kappa)P_0=0\),
  \(P_0+(2+6\kappa)P_1=0\),
  \(P_0+2P_1+(3+12\kappa)P_2=0\).
  All zero again aligns \(r\); otherwise \(\kappa\) is
  \(-1/2,-1/3,-1/4\).
  For \(-1/3\) the two pairs are independent and force
  collision. For \(-1/2\) the \(P_j\) are equal, and
  \(u=(C-1)v\) is a cardinal vector on the final three.
  Thus \(r/\Theta\) is constant on those three. For \(-1/4\),
  \(P_0=P_1=0\) and the two moments on the final three
  similarly align \(p/\Theta\).
  
In every surviving case \(w=p\) or \(w=r\) is a constant
multiple \(\xi\Theta\) on at least the last three, including
the possibility \(\xi=0\).

## Eliminating the new early adjoint remainder

By the exact three spaces, the two adjoints of \(w\) and
of \(\Theta\) give, for \(q=w-\xi\Theta\),
\[
 \begin{split}
 qA&=qT_1^{(m)}(C)+\Theta D_1(C),\\
 qCA&=qT_2^{(m)}(C)+\Theta D_2(C)+\varepsilon\Omega ,
 \end{split}
\]
where \(\deg D_i\le i\).
Indeed \(pC^jA-pT_{j+1}^{(1)}\) lies in the actual
annihilator of \(\mathcal V_{10-j}\) for \(j=0,1,2\),
and \(\Theta C^jA\) lies in that of \(\mathcal V_{9-j}\)
for \(j=0,1\).
For \(r\) subtract the corresponding \(p\) rows using
\((T_j^{(1)}-T_{j+1}^{(1)})/2=(1-X)T_j^{(2)}/2\).
Only the second adjoint can acquire \(\Omega\).
On the last three aligned donor columns both left sides
vanish by strictness, \(\Omega\) vanishes, and \(\Theta_i\)
is live. Hence both \(D_i\) vanish identically.

If any non-clock-one nonzero \(q_i\) lies later than stage
7, choose the highest such index. All later live \(q\) masses
are at clock one, so the two adjoint reads coincide there.
Yet \(\Omega_i=0\) and
\(T_2^{(m)}(c_i)-T_1^{(m)}(c_i)=-(1-c_i)^2/(m+2)\ne0\),
a contradiction. Thus any future non-clock-one \(q\) above
the **rough donor 6** could only be at stage 7.
Both \(q_6=0\) (forced rough zero) and \(A_{7,6}=0\)
(the strict incoming average) hold. Subtracting the two
adjoints on donor 6 now gives
\(0=\varepsilon\Omega_6\), so \(\varepsilon=0\).
Repeating the highest-non-clock-one argument on the whole
array forces \(q\) supported at clock one alone. That
contradicts the true scalar moments
\(q\mathbf1=\ell_m1\ne\ell_m X=q c\).
This closes the guarded architecture without a numerical search.
