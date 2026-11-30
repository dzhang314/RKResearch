# A seven-slot two-copy rank-four/rank-five prefix has no independent eighth

This is a scoped real **old-bank** obstruction for one
possible higher-rank degree-five fold, not a DIRK stage
lower bound. It makes no ordinary order-six method
assumption on the dirty part of the bank.

Take a causal seven-slot prefix with original clock
\(X=c\), a distinguished physical clean site at \(0\)
and another at \(1\), and five other coordinates.
Write \(F_j\) for its actual rooted deviation space
from the exact stage monomials through size \(j\).
Assume \(F_6,F_7\) have ranks four and five, respectively,
and \(F_7\) vanishes on both distinguished sites.
All other numerical clocks and all physical signs
are unrestricted; repeats and zero weights are allowed.
Then no further causal row can extend \(F_7\) without
raising its rank while adding an independent coordinate
of the proposed degree-five feature bank.

## The actual clean-row weights and the old kernel

Use \(b^{\rm all}\) for the seven physical coefficients
of the actual clean-\(1\) row, with zero at any
chronologically unavailable column. The true scalar
unary tests through size seven make it a signed
\(P_5\) quadrature on the original physical clocks.
The same actual unary maps \(A F_6\) into \(F_7\),
hence \(b^{\rm all}\) kills \(F_6\).
Write \(b_i\), \(i=1,\ldots,5\), for its restrictions
to the five nondistinguished positions.
This restriction is nonzero: otherwise the squarefree
test \(X(1-X)\) would have zero quadrature but
positive integral \(1/6\).
In the five nondistinguished coordinates
\[
                    F_6=\ker(b\cdot),\qquad F_7=\mathbb R^5
\]
by the two checked ranks and vanishing at the copies.

Use the abstract feature space \(P_5\oplus F_6\).
In its seven physical evaluations, the kernel consists
of pairs \((p,v)\) with \(v_i=-p(c_i)\) at the five
nondistinguished positions and
\[
            p(0)=p(1)=Jp(1)=0,\qquad J=\int_0^X .
\]
The last condition is exactly \(b\cdot v=0\) by
scalar exactness, since the two copy terms vanish.
This kernel identifies with the three-dimensional
space \(F=Jp=X^2(X-1)^2 q,\ q\in P_2\).
In particular the seven old feature rows are independent.

## The actual eighth-row compatibility

Suppose an eighth physical label \(t\) preserves
the rank of \(F_7\). Restriction to the first seven
positions is then an isomorphism on the extended
\(F_7\): every prefix profile is unchanged by
causality, and the two ranks match. Its new
coordinate is a single functional
\(\ell(v)=\sum_{i=1}^5\ell_i v_i\) on the old
five nondistinguished coordinates. The actual
clock pad \(X F_6\subset F_7\) forces
\[
                         (c_i-t)\ell_i=\sigma b_i
\]
for one scalar \(\sigma\). This follows by applying
the new coordinate to the padded deviation and
using that the annihilator of \(F_6\) has dimension
one. It does not assert a full physical adjoint law.

For \(p\) in the old feature kernel above, the
new self feature value is
\(E_t(p)=p(t)-\ell(p(c_i))\).
Independence of the eighth feature row requires
that \(E_t\) not be identically zero on that kernel.
If it vanishes for some \(p\), the corresponding
scalar-plus-defect input \(p+v\) is zero on all
available sources, including self, so its actual
output at the new row is zero.
On the earlier physical slots \(A(p+v)=0\) by
chronology. The true deviation of the output
belongs to \(F_7\): \(A p-Jp\in F_7\) and
\(A v\in F_7\). Therefore its true new output
would be
\(P_t(p)=Jp(t)-\ell(Jp(c_i))\).
The necessary condition is
\[
                   \ker E_t\subseteq\ker P_t .
\]
Here \(P_t\) is a **true** primitive comparison on
the same raw donors, not an independent stage-order
ansatz. This is the only row compatibility used
below.

## Collision and zero-weight handling

If \(\sigma=0\), \(\ell\) is supported on the
old scalar fiber at \(t\), if any. Put
\(\eta=\sum_{c_i=t}\ell_i\) (zero for an empty fiber).
Then \(E_t=(1-\eta)p(t)\),
\(P_t=(1-\eta)Jp(t)\).
For \(\eta=1\) or \(t=0,1\), the new feature row
is already dependent. Otherwise testing
\(F=W\) and \(F=(X-t)W\), with \(W=X^2(X-1)^2\),
shows \(F'(t)\) and \(F(t)\) are independent
because \(W(t)\ne0\). The compatibility is
impossible.

Now suppose \(\sigma\ne0\).
At every dirty position hitting \(c_i=t\), we
must have \(b_i=0\). Their possibly **nonzero**
new coefficients \(\ell_i\) are not discarded;
their sum is still \(\eta\). At other dirty
positions \(\ell_i=\sigma b_i/(c_i-t)\).
For nonendpoint \(t\), no copy is at \(t\), and
all clean-row quadrature weights at that scalar
label are zero, even when the zero-weight
fiber repeats. Use the exact divided-difference
integrals
\[
 I_tf=\int_0^1\frac{f(X)-f(t)}{X-t}\,dX,\qquad
 S_t=\sum_{c_j\ne t}\frac{b^{\rm all}_j}{c_j-t},
 \qquad \rho=(1-\eta)/\sigma-S_t .
\]
The sum includes both distinguished copy
positions. Their contributions to \(\ell(p)\)
and \(\ell(Jp)\) are zero because \(p=Jp=0\)
there; they are retained in the exact scalar
divided-difference moment. Thus
\[
        E_t/\sigma=\rho F'(t)-I_tF',\qquad
        P_t/\sigma=\rho F(t)-I_tF.
\]
Both divided differences have degree at most
five. In particular a repeated zero-weight
interior fiber changes only \(\rho\), which
is unrestricted in the next test.

## Interior and exterior scalar obstruction

Let \(W=X^2(X-1)^2\),
\(m_0=\int W=1/30,\ \mu=\int XW/m_0=1/2\),
and \(F_j=(X-t)^j W\) for \(j=0,1,2\).
Write \(e,p_0\) for the scaled functionals
\(E_t/\sigma,P_t/\sigma\) on \(F\).
Direct division and integration by parts give
\[
 p_0(F_1)=-m_0,\quad
 p_0(F_2)=-(\mu-t)m_0,\quad
 e(F_2)=-m_0,\quad e(F_1)=p_0(F_0).
\]
For example, \(I_t F'_2=\int
[2W+(X-t)W']=m_0\), and
\(\int W'=0\) in \(e(F_1)\).
Compatibility forces proportionality; the
midpoint already fails \(p_0(F_2)=0\) and
\(e(F_2)\ne0\). Otherwise the proportion is
\(e=p_0/(\mu-t)\). At \(F_1,F_0\) this requires
\[
(\rho W(t)-I_tW)(\mu-t)=-m_0,\qquad
(\rho W'(t)-I_tW')(\mu-t)^2=-m_0 .
\]
Eliminate only \(\rho\) to obtain
\[
[(I_tW)W'(t)-(I_tW')W(t)](\mu-t)^2
       -m_0W'(t)(\mu-t)+m_0W(t)=0 .
\]
The exact left side is \(-t(t-1)/120\).
It cannot vanish at a nonendpoint. This
argument includes exterior \(t\) and never
requires the sampled masses positive.

## Endpoints with a nonzero Cauchy coefficient

For \(t=0\) or \(1\), take
\(F=W(X-t)^k,\ k=1,2\).
Both \(F,F'\) vanish at the hit fiber, so its
\(\ell\)-terms vanish. The quotients
\(F/(X-t)\) and \(F'/(X-t)\) also vanish
at \(t\) (order at least three for \(F\)).
Therefore the full exact scalar quadrature
can be used even if the known clean copy
weight at \(t\) is nonzero. They give
\[
 P_t=-\sigma\int F/(X-t),\qquad
 E_t=-\sigma\int F'/(X-t)
      =-\sigma\int F/(X-t)^2 .
\]
The last equality is integration by parts with
zero boundary. At \(t=0\) the two ratios
\(E_t/P_t\) are \(5/2\) and \(2\), since
\(\int X(1-X)^2=1/12\),
\(\int X^2(1-X)^2=1/30\), and
\(\int X^3(1-X)^2=1/60\).
At \(t=1\) reflection reverses the signs,
again leaving unequal finite ratios.
Thus no endpoint can repair the obstruction.

This rules out the additional row with the
specified useful ranks, not a higher-rank
or different-timing old bank. The replay is
only the exact scalar arithmetic; all hypotheses
are on actual rooted spans and true physical
rows in this argument.

~~~sh
python replay.py | diff - replay.txt
sha256sum -c SHA256SUMS
~~~
