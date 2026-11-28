# Releasing the reverse body of the three-copy width-18 chart

These are exact exclusions of two further **specified**
factorial-localized ordinary DIRK12 construction families,
not an arbitrary 18-stage lower bound. Keep the same old
ten-row bank, the three actual copies at \(1/3,1/2,2/3\),
and the literal low and top \(\mathit K\) conditions from the
[fixed-body argument](../dirk12-fixed-seven-three-copy-exclusion/README.md).
The seven distinct reverse body clocks \(C\) and three
proper head clocks are all coefficients in \(S=\mathbb Z[1/12!]\).
All root and moment assertions below allow signs.

## Keeping the five old body clocks cannot release the remaining pair

Write \(Y=1-X\), \(I(P)=\int_0^1P(X)\,dX\), and
\(P=X\prod_{c\in\{1/6,1/4,1/3,1/2,2/3\}}(X-c)\).
If \(\{d,m\}\) are the two additional body clocks, the
actual degree-eight offset identity is
\(I(P(X-d)(X-m)Y^3)=0\). Here
\[
I(PY^3)=0,\quad
I(PY^4)=-1/190080,\quad
I(PY^5)=-1/171072 .
\]
Consequently \((1-d)+(1-m)=10/9\), or \(d+m=8/9\).
Moreover, if the actual offset vector \(\boldsymbol\Delta\)
is paid, the two paid reads of \(P\) and \(XP\) yield
\[
\Delta_dP(d)+\Delta_mP(m)=0,\qquad
d\Delta_dP(d)+m\Delta_mP(m)=-1/(6\cdot190080).
\]
The latter is a unit in \(S\). It equals
\((d-m)\Delta_dP(d)\), and likewise using \(m\).
Thus all gaps from \(d,m\) to the six fixed roots of \(P\),
the mutual gap \(d-m\), and both \(\Delta_d,\Delta_m\) are
units. This imposes **no** unit requirement on a gap to
the terminal clock 1.

Write \(d=n/e\) in reduced form. The denominator \(e\)
and the primitive integer forms for \(d-c\),
\(8/9-d-c\), and \(d-4/9\) must be units, for the six
fixed roots \(c\). Remove duplicate affine roots.
For any pair of forms, the gcd of the two values divides
the determinant of the primitive coefficient rows.
For each of the five paid primes, at most one form
can exceed its maximal pair-determinant valuation.
Enumerating bounded signed divisors on pairs of any seven
forms therefore catches every \(d\), without a size bound.
The only nondegenerate unordered pair is \(\{1/18,5/6\}\),
already treated by the fixed-body exclusion. This part
uses the **paid offset** premise, not merely a paid final
coefficient matrix with an arbitrary unpaid intermediate
offset.

## Releasing one old body clock, with all base gaps units

Keep the copy clocks and either \(1/6\) or \(1/4\) in \(C\).
Allow its three other clocks to vary, but require
all pair gaps in \(C\cup\{0,1\}\) to be units. This is
a new scoped assumption; proper head gaps are not
restricted. Individually each of the three new body knots
must have unit gap to the six fixed finite base knots.
The same seven-form divisor argument (including the
denominator form) lists exactly 46 choices in each pilot
case. The exact nodal moment and mutual-gap checks leave
the following five \(C\) values:
\[
\begin{gathered}
\{-2/3,1/6,2/7,1/3,1/2,2/3,2\},\\
\{1/6,2/7,1/3,2/5,4/9,1/2,2/3\},\\
\{1/12,1/4,1/3,1/2,2/3,3/4,5/6\},\\
\{2/11,1/4,1/3,2/5,5/11,1/2,2/3\},\\
\{1/4,2/7,3/10,1/3,2/5,1/2,2/3\}.
\end{gathered}
\]
On every one of these meshes the actual four noncopy
offsets are nonzero. The same fixed-first-two derivation
is valid: knot changes preserve the degree-eight offset
moments and the actual forward defect condition
\(f(0)=f(1/2)=0,\ f(2/3)=-2f(1/3)\).
The six unordered first-two noncopy pairs of each mesh
therefore give the necessary reciprocal equation
\(t_1+t_2+t_3=L\), \(t_i=1/(1-h_i)\).
The denominator of \(L\) need not be paid. No inference
that all head reciprocals are in \(S\) is made.

### The finite height argument with a nonunit moment

Put \(B=(X-1)X\prod_{c\in C}(X-c)\) and
\((U,V,0)=(I(B),I(BY),I(BY^2))\).
All five \(V\) are nonzero; two have unpaid factors
\(311\) and \(19\cdot43\), respectively. At an unpaid
prime \(p\), write \(v=\nu_p(V)\ge0\).
For exact degree-11 scalar weights, the effective
head contributions \(a_i=w_iB(h_i)\) give these moments,
and
\[
\sum_{i<j}a_i a_j\big((1-h_i)-(1-h_j)\big)^2=-V^2.
\]
If two of the \(1-h_i\) had valuation \(>2v\), each term
on the left would have valuation \(>2v\), a contradiction.
Hence the pole order of any reciprocal \(t_i\) is bounded
by \(\max(2v,-\nu_p(L),0)\): a larger pole would be
the unique largest and survive in the sum \(L\).

For a fixed nonterminal base clock \(c\), let
\(e=\nu_p(h_i-c)>0\) and \(t_c=1/(1-c)\).
If \(e>2v\), then \(a_i\) has valuation at least \(e\).
The single term in the determinant from the other
two heads has valuation exactly \(2v\); in particular
\(\nu_p(1-h_j)+\nu_p(1-h_k)\le2v\).
Paid order on \(B(Y-(1-h_j))(Y-(1-h_k))\) gives
\[
(1-h_j)(1-h_k)V\big(U/V-t_j-t_k\big)
  =a_i\big((1-h_i)-(1-h_j)\big)\big((1-h_i)-(1-h_k)\big).
\]
It follows that \(\nu_p(t_i-L+U/V)\ge e-3v\).
Both \(1-c\) and \(1-h_i\) are local units, since
the base terminal gap is a unit and \(e>0\).
Their primitive reciprocal gap therefore has the
same valuation \(e\). Combining the two bounds gives
\[
e\le \max(2v,\,\nu_p(L-U/V-t_c)+3v)
\]
whenever the constant in the valuation is nonzero.
At most one \(c\) can make that constant zero; it can
be omitted when selecting seven bounded forms.

For \(t_i=n/e'\) reduced, \(n\) has only paid prime factors
because \(h_i\) is paid. The denominator and the eight gap
forms to finite nonterminal base reciprocals now have
the fixed unpaid-prime exponent bounds just proved.
Their allowed paid factors are bounded on all but at most
five forms by the pair determinants. The same finite
divisor reconstruction gives the list of all possible
individual \(t_i\), then exact triples with sum \(L\).

## Outcome and limits

The 30 chart lists have between 8 and 22 candidate
individual reciprocals. **None** has a distinct
unordered triple with the required sum. Hence none of
these five base meshes can give a paid 18-stage
construction under the stated conditions, before the
remaining scalar denominators or reverse taps are even
tested. The proof makes no bounded-height assumption and
does not require paid head-to-head or head-to-terminal
gaps. Releasing both old pilots, retaining only paid
offsets but permitting other unpaid base gaps, or
changing the actual reverse block/copy conditions
is not excluded.

Run \(\mathtt{python3\ -B\ check.py}\) and compare with
\(\mathtt{check.txt}\). The integer factorization and
signed divisor enumeration use only the standard
library. This is an exact mathematical replay, not a
native Lean proof of the chart.
