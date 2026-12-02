# The shared-root debit of a stable literal numerator

Retain the [actual nonzero numerator chart](../erk-written-stable-literal-nonzero-numerator-head-scores/README.md)
of a strict width-eighteen, order-twelve ERK tableau over a characteristic-zero
field. Assume the same clock-invariant grade-four raw core, actual
first-adjoint alignment, and grade-seven rank at least fifteen as in the
[Cauchy comparison](../erk-written-stable-literal-nonzero-numerator-cauchy/README.md).
There are exactly twelve original living coordinates, the literal one is
\(t\) at clock \(1\), \(e_t\in E_6\), the true head \(w\in F_4\) is zero
at \(t\), and
\[
 P(c)=e_t+u+Q(C)w,\qquad P=XD,\quad u\in U,\quad
 D=132X^5-330X^4+300X^3-120X^2+20X-1,\quad 0\ne Q,\quad \deg Q\le2.
\]
The actual \(b_t=1/42\); we do not assume \(t\) is physically last.
Write \(A_*=\gcd(P,Q)\) monic, \(S=P/A_*,\ E=Q/A_*\), and
\(k=\deg A_*>0\). Write \(h=2A^{\mathsf T}((1-c)b)-(1-c)^2b\) with
products here coordinatewise. This packet rules out \(k=1\) with at
least three physical \(h\)-clock labels. For \(k=2\) and at least three
such labels, it gives a sharp census, not a contradiction. The companion
singleton argument is separate.

## 1. Every common root has a nonzero ordinary deficit

Use the virtual Lobatto functional \(L\) on the six roots of \(P\) and
\(1\), which is exact through degree eleven and has weight \(1/42\) at
\(1\). It is defined by interpolation in a splitting extension; no
actual fixed support is asserted. Its six weights \(\lambda_a\) at
roots \(a\) of \(P\) are nonzero, also over a characteristic-zero field.
Indeed \(42D\) is the derivative of the shifted Legendre polynomial
of degree six: orthogonality gives six simple interior zeros of that
polynomial, and Rolle gives five simple interior zeros of \(D\).
For an interior root \(a\) the nonnegative real polynomial
\(X(1-X)(D/(X-a))^2\) tests only that virtual weight and has positive
integral. At \(0\) use \((1-X)D^2\) in the same manner. These polynomials
have degrees at most eleven. All nodes and weights are fixed algebraic
numbers in the rational splitting field of \(P\), which embeds in
\(\mathbb R\); the nonvanishing therefore transfers to any copy of that
splitting field in a characteristic-zero extension. In particular \(P\)
is squarefree. No sign of an original weight is used.

Outside the literal \(t\), dividing the marker just by \(A_*(x)\ne0\)
on a noncommon living clock gives \(S(c_i)=E(c_i)w_i\).
This division does not assume \(Q(c_i)\ne0\).
For \(j=0,\ldots,k-1\), the true quartic moments give
\(\sum_i b_i c_i^j E(c_i)w_i=0\), since \(j+\deg E\le\deg Q-1\le1\).
The ordinary scalar moments give
\(\sum_i b_i c_i^j S(c_i)=L(X^jS)\), since the degree is at most five.
At \(t\) both comparisons contribute the same \(b_t S(1)\).
All roots of \(P\) that are not common have \(S=0\).
Consequently, if
\[
 \Delta_a=\sum_{i:c_i=a} b_i\bigl(S(a)-E(a)w_i\bigr),
\]
the equations after subtraction are
\(\sum_{a:\,A_*(a)=0} a^j (\Delta_a-\lambda_a S(a))=0\).
Vandermonde gives
\[
                \Delta_a=\lambda_a S(a)\ne0
                \qquad(A_*(a)=0).
\]
The calculation takes place in a splitting extension if needed; the
nonzero deficit at each root in fact forces that root to be an original
living clock in the base field. The literal clock \(1\) is not common.

## 2. One common root is impossible with many physical h-clocks

Put \(W_i=b_iw_i\), and let \(\mathcal H\) be its physical clock support,
not just its nonzero signed pools. If \(h\) has at least three clocks,
the exact third reverse room gives \(W_i=P_2(c_i)h_i\) with
\(P_2\ne0,\ \deg P_2\le2\). Put \(m_h=|\mathrm{supp}_{\rm clock}h|\);
then \(m_h\le|\mathcal H|+2\le13\). The true Cauchy numerators computed on
that full physical hull obey \(P R_0=Q R_1,\ P R_1=Q R_2,\ R_0\ne0\).
If \(k=1\) and \(Q\) is linear, the paid extension in the Cauchy comparison
gives \(\deg R_0\le m_h-13\). If \(k=1\) and \(Q\) is quadratic,
\(E^2\mid R_0\) with \(\deg(E^2)=2\) and \(\deg R_0\le m_h-11\).
Either way \(m_h=13\), so \(|\mathcal H|=11\). All eleven nonterminal
living sites are weighted heads and have distinct clocks among
themselves; the literal \(t\) may share the unit clock.

At any head clock \(x\in\mathcal H\), the individual nonzero \(W\) makes
\(P_2(x)\ne0\). Thus exactly one site of that fibre has nonzero \(h\) as
well; this holds even at the common root. There \(R_0(x)\ne0\) and
\(R_1(x)=w_iR_0(x)\) from the actual numerator evaluation. The canceled
identity \(S R_0=E R_1\) now gives \(S(x)=E(x)w_i\) at each nonterminal
living site. In particular an excess root of \(E\) cannot be a living
head, even when it is a repeated root of \(Q\) at the shared clock.
But then the sole common-root deficit is zero, contradicting Section 1.

## 3. Two common roots leave exactly nine measured heads

Here \(k=\deg Q=2\), \(E\ne0\) is constant and \(R=S/E=P/Q\) is a
polynomial. Still suppose \(h\) has at least three physical clocks.
At every clock the canceled Cauchy identities now give
\[
 \sum_{c_i=x} W_iw_i=R(x)\sum_{c_i=x} W_i,\qquad
 \sum_{c_i=x} W_iw_i^2=R(x)^2\sum_{c_i=x} W_i.
\]
This follows by multiplying each actual \(h\)-pool relation by
\(P_2(x)\); it holds even when \(P_2(x)=0\).
With only one living site on a common head clock, its nonzero \(W_i\)
would therefore force \(w_i=R(x)\), violating the nonzero deficit.
A common clock outside \(\mathcal H\) also costs one living site
by that deficit. Thus the two common roots cost at least two living
sites beyond the physical head label count. The score floor
\(|\mathcal H|\ge9\) and eleven available nonterminal living sites force
\(|\mathcal H|=9\) and equality in this count. Each noncommon head
label uses exactly one site after the literal \(t\) is removed; each
common label has exactly one living site beyond its head-label count.

Also \(m_h\le9+2=11\). The nonzero numerator
\(\deg R_0\le m_h-11\) gives \(m_h=11\), \(R_0\) a nonzero constant.
In particular the ordinary \(h\)-pool is nonzero at every physical
\(h\)-label, and every physical head label has nonzero signed \(W\)-pool.
The two additional physical \(h\)-labels are exactly the two roots of
the genuine quadratic \(P_2\) and are not head labels.

At a common head clock there are exactly two living sites.
If both had nonzero \(W_i\), the two displayed identities would give
zero first and second \(W\)-moments of \(w_i-R(x)\). If the two centered
values differ, subtract one value times the first moment from the
second to force the other value to zero, then use the first moment to
force both to zero. If they are equal, their nonzero total \(W\)-pool
also forces the common value to zero. Both conclusions contradict
the nonzero deficit. There is therefore precisely one quiet living
site with \(w_i=0\) there and the one head has \(w_i=R(x)\). At a
common nonhead clock its only living site is quiet. By the deficit
formula each quiet living site's weight is exactly its own virtual
Lobatto weight. The two quiet sites and all nine heads are original
physical sites. This conclusion does not impose chronology and does
not exclude this quadratic shared-root branch.
