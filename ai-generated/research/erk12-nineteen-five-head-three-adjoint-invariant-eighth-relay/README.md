# Both actual second-adjoint clock pieces constrain the invariant eighth tail

**Result.** In the protected real strict width-nineteen ordinary
ERK12 \((f_5,f_6;r,q)=(5,7;5,3)\) full-spread solitary chart,
with original \(bA=bY,\ (bA)_{18}\ne0,\ d=Ac-c^2/2\in U\),
genuine \((\dim L_4,\dim L_5)=(4,5)\), and actual
\(E_8=\mathcal H=K^\perp\), the earlier redundant stage \(j\)
must follow the **fifth** positive fixed physical failure \(j_5\).
Let \(a=c_{j_5},\ \chi=1-a,\ \eta=1-c_{18},\ z=1-c_j\), and
\(\rho=2\chi/3\). Then the genuine second-adjoint entry \(h_j\)
satisfies the original necessary conditions
\[
          b_j z+h_j/\eta\ne0,\qquad
          h_j(\eta-\rho)=\eta\,b_j z(\rho-z).                    \tag{1}
\]
If the earlier redundancy is raw or at unit, the true clock
\(c_{18}\) is the nonfixed relay \((1+2a)/3\); if \(h_j=0\),
it is instead \(c_j\). If the two redundant clocks are equal,
their common clock is that relay. No singleton, positivity of
individual weights, or nonzero \(b_j\) is assumed. These are
necessary tail constraints, not a width-nineteen exclusion.

Use actual rooted grades (size minus one),
\(C=\operatorname{diag}(c),Y=I-C,\ h=2bYA-bY^2\).
The ordinary pools \(\omega_a\) at the seven fixed labels
\(\mathcal N=\{0,1\}\cup\Xi\) are from the
[neutral head census](../erk12-nineteen-full-spread-neutral-head-census/README.md).
The invariant \(K\) is the maximal clock-invariant part of
\(W=\operatorname{Ann}(E_6)\) and has rank two.
The local carrier \(\mathcal H=K^\perp\) and its pure part
\(\mathcal G\) are actual numerical comparison spaces on the
original nineteen coordinates.
Use the previously proved
[invariant eighth timing](../erk12-nineteen-five-head-three-adjoint-invariant-eighth-timing/README.md).
There are exactly two original local redundancies \(j<18\)
and physical18; physical19 is the literal independent unit
failure. Every positive interior failure is before 18.
The actual rank through grade nine is eighteen in this chart.
This proof does not apply to a dimension-seventeen \(E_8\)
with \(\operatorname{Ann}(E_8)\ne K\).

## 1. Two actual local relations and a genuine earlier score row

Let \(r_j\in K\) be the normalized redundancy row of the
first redundant stage \(j\), assigning its read to earlier
actual peers at clock \(c_j\). Let \(r_{18}\) be the second
local relation, normalized at 18. If it uses actual \(j\),
subtract that coefficient times \(r_j\). This only happens
at the same numerical clock, so the latter relation remains
localized and causal, now with zero \(j\) entry.
Thus \(r_j,r_{18}\) form a basis of \(K\), with identity
reads at the two redundant positions and supports strictly
at or before their own original indices.
Right multiplication by \(Y\) scales each by the
corresponding numerical value \(z\) or \(\eta\).

Use the
[auxiliary fixed-failure score](../erk12-nineteen-neutral-reverse-failure-detector/README.md)
\(b^*=\sum_{a\in\mathcal N}\omega_a\lambda_a\) on the
original nineteen indices. It represents \(b\) modulo \(K\).
The row \(\lambda_a\) has support only through the genuine
failure of its original fixed fibre. In particular all
nonunit support of \(b^*\) is at or before \(j_5\); its
unit weight is at physical19 and \(b^*_{18}=0\).
If \(b^*_j\ne0\), subtract \(b^*_j r_j\), keeping exactly
the same action on \(\mathcal H\); its support cannot grow
beyond \(j_5\), since then \(j\le j_5\) and its proxy is
earlier. Denote the resulting row by \(\bar b\).
It still represents the original ordinary score on
\(\mathcal H\), but has zero entries at both redundancies.
Consequently the precise full row relation is
\[
                           b-\bar b=b_j r_j+b_{18}r_{18}.
                                                                    \tag{2}
\]
The matrix for all tests below is the original \(A\),
not a matrix for a presumed \(\bar b\)-order tableau.

## 2. Original order-paid two reflected marks and the \(hA\) read

Let \(z_5\in\mathcal H\) be the genuine localized
fifth-failure comparison with support starting at
the physical \(j_5\) and \(b z_5=\omega_a\).
Its first read there is nonzero.
Put \(\varphi_i=r_i A z_5\) for \(i=j,18\).
The actual rows
\[
            bYA-bY^2/2=h/2,\qquad
            bY^2A-bY^3/3=\ell_3
\]
annihilate \(\mathcal H=E_8\): the first lies in
\(K\), and the second is the true grade-three
primitive seed. Since the true \(h\) kills \(E_9\)
and \(A E_8\subset E_9\), the actual \(hA\) also
annihilates \(\mathcal H\).

The old row \(\bar bY^i A\) has zero read on
\(z_5\) for \(i=1,2\) by strictness and its
support through \(j_5\) except the literal unit,
which is killed by the mark. Thus the two
original identities and (2) give
\[
   b_j z\,\varphi_j+b_{18}\eta\,\varphi_{18}
                  =\omega_a\chi^2/2,\qquad
   b_j z^2\varphi_j+b_{18}\eta^2\varphi_{18}
                  =\omega_a\chi^3/3 .                           \tag{3}
\]
In the actual \(K\) basis \(h=h_j r_j+h_{18}r_{18}\).
Strictness and protection give \(h_{18}=-b_{18}\eta^2\ne0\),
so its advancing identity is
\[
                 h_j\varphi_j-b_{18}\eta^2\varphi_{18}=0 .       \tag{4}
\]
In particular \(\varphi_j\ne0\): otherwise (4)
would force \(\varphi_{18}=0\), contrary to the
first nonzero right hand side in (3).
But \(r_j A\) is supported strictly before \(j\),
while \(z_5\) is supported from \(j_5\) onwards.
This proves \(j>j_5\).
Eliminate \(\varphi_{18}\) by (4) in (3). The two
coefficients of \(\varphi_j\) are
\(b_j z+h_j/\eta\) and \(b_j z^2+h_j\) respectively.
Their ratio is \(2\chi/3=\rho\), giving (1)
without dividing by \(b_j,h_j,z\).

If \(b_j z=0\), then \(h_j\ne0\) and (1) forces
\(\eta=\rho\). If \(h_j=0\), (1) forces \(z=\rho\).
If the clocks agree, then \(z=\eta\) and the ratio
in (3) gives their common value \(\rho\).
The true relay \(1-\rho=(1+2a)/3\) lies strictly
between \(a\) and 1. It cannot be fixed: if it were
a fixed interior, the reflected grid would also
contain its \(Y\)-value \(\rho\), different from
the fixed \(Y\)-value \(\chi\). Then
\(J[X(X-\rho)](\chi)=\chi^3/3-\rho\chi^2/2=0\)
would violate the existing
[exact fixed-factor primitive gate](../erk12-nineteen-aligned-five-seven-six-head-constant-cubic/README.md#1-the-raw-tap-is-literally-zero-at-each-honest-nonzero-receiver).
Reflection preserves the grid since \(D(1-X)=-D(X)\).
No numerical ordering of the fixed interior labels
was used, only their original order of failure.

In particular, in the eight-visible-head case
\(j_4=15,j_5=16,j=17\).
If only seven heads were visible before \(j_4\)
then \(j_4=14\) and the missing head, \(j_5\) and
\(j\) occupy 15,16,17 subject to \(j>j_5\).
If \(j\) immediately follows \(j_5\), strictness
makes
\(\varphi_j=A_{j,j_5}(z_5)_{j_5}\ne0\).
If an intervening head reveal occurs, only the
proved nonzero compensated read \(\varphi_j\) is
asserted without another clock condition.

This is an original weighted-row proof with only the
cited exact fixed gate (212 choices, product 73 modulo
479). It leaves the remaining nonfixed relay cases,
the general multiclock coefficients satisfying (1),
and the unrestricted real ERK12 interval **19–21** open.
