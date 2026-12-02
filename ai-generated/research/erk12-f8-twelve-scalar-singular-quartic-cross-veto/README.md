# The genuine quartic cross cannot lose its pivot in the delayed-fifth Euler chart

In the
[real twelve-scalar first-grade-five mismatch architecture](../erk12-f8-twelve-scalar-late-fifth-eleven),
the actual through-four model itself rules out an extra free fourth
scalar clock from an identically zero cross. This is a structural
low-model statement, not a claim that the high projective gates
are impossible. Missing cubic rank, a first old-\(L\) mismatch
through four, or adding another independent old donor are outside
the assumptions.

## Actual guard and the scalar law that cannot propagate

Use the genuine strict reverse histories of the twelve-scalar
topology, with one separate earlier nonorigin Euler donor at
local clock \(1\), and only origin otherwise before the first
actual scalar. Its final scalar \(L\) has real physical clock
\(a\ne0\), local clock \(1\), and the **same actual through-four
responses** as the earlier Euler. The earlier donor is separate
and its comparison values equal \(L\)'s only because these
actual profiles agree; it is not an extra quadrature node.
The scalar endpoints are silent. The ten scalar nonendpoint
clocks are distinct, nonzero, and all genuine cardinal
numerators \(g_i\) there are nonzero.
Set \(\gamma_i=g_i/g_a\), \(R_i=1/\gamma_i\).
Assume all genuine through-four scalar cofactor degrees at most
\(j-1\) at length \(j\), with genuine full cubic scalar \(P_2\)
cofactor span. All inputs discussed below are true combinations
of through-three words, with the nominal monomials from genuine
clock powers. They vanish at the zero-history origin. Signed and
exterior scalar geometry is allowed.

A law \(\gamma_i y_i^e=S(y_i)\) on the four earliest
comparison labels, with \(1\le e\le3\) and \(\deg S\le2\),
is already impossible. The four comparison labels are the raw
earlier Euler at \(1\) (legitimately equal to \(L\) through four)
and the first three scalar receivers. In fact the genuine
input \(Y^e-RS\) vanishes on all those earlier original inputs,
including the old Euler, as well as on the origin. Its
true primitive also vanishes at those four comparison values,
since those rows use only earlier histories. Its genuine
degree-at-most-three cofactor must therefore be exactly
\(-YS(Y)/(e+1)\), as shown by those four distinct labels.
On every next actual scalar, the whole causal history of this
input is zero too; its primitive forces the same law there
since the new clock is nonzero. The true scalar \(L\) already
has the comparison value by actual alignment. Thus strict
propagation obtains the law on all ten scalar sites.
The exact cardinal relation for \(T(T-1)\,dT\) gives
\[
 \int_0^1 T(T-1)T^e\,dT
      =\sum_i\frac{T_i^e g_i}{E_{10,T}'(T_i)}=0 ,
\]
since \(T_i=a y_i\) and \(T_i^e g_i\) is a polynomial
of degree at most two at all sites. The integral is
nonzero for \(e=1,2,3\). No positive-weight hypothesis
is needed for this contradiction.

## Full rank and two exact aliases

Let \(m(P)\) denote the leading sum
\(\sum_i\gamma_i P(y_i)/E_4'(y_i)\) over those four
comparison labels. The genuine cofactor \(RP_2\) has
rank three there. If \(m\) vanished identically on
\(YP_2\), the three vanishing moments would say
\(\gamma_i y_i\) is constant on all four, by
Vandermonde interpolation. The propagation above
rules this out. Thus the genuine rank of the six
input features \(YP_2+R P_2\) on these four donors
is exactly four. Their two-dimensional vanishing
space is parameterized by \(P\in YP_2\) with \(m(P)=0\):
subtract the unique quadratic cofactor interpolating
\(\gamma_iP(y_i)\).

Write the two actual primitive aliases as
\(I_i(Y)-R J_i(Y)\), where \(I_i=I_Y P_i\),
\(P_i\) a basis of that kernel. Then \(I_i\in Y^2P_2\)
are independent and \(J_i\in P_3\).
The actual four comparison rows all have zero incoming
aliases, so \(J_i(y_j)=\gamma_j I_i(y_j)\) on them.
Hence their cross \(I_1J_2-I_2J_1\) has degree at most
seven and is divisible by \(Y^2 E_4(Y)\). A subsequent
fourth actual singleton, distinct from the first four
comparison clocks and the origin, must satisfy both
original aliases, so must be a zero of the resulting
at-most-linear quotient. The only way to avoid a live
linear pivot is for this quotient to be identically zero.

## Exclusion of the identically zero cross

If the cross is zero, write \(I_i=g W_i\) with
monic \(g=\gcd(I_1,I_2)\) and coprime \(W_i\).
Then \(J_i=S W_i\) for a common polynomial \(S\).
The independence and degrees of \(I_i\) give
\(Y^2\mid g\), \(\deg g\le3\), and at least one
\(W_i\) has positive degree. Thus \(\deg S\le2\).
At every earlier comparison label the two actual
equalities give \(\gamma_j g(y_j)=S(y_j)\): at
least one \(W_i\) is nonzero there, including when
\(g(y_j)=0\). No possible common-root comparison
is discarded. If \(g=Y^2\) this is the forbidden
propagating law with \(e=2\).

Otherwise \(g=Y^2(Y-r)\), including \(r=0\).
The two-dimensional kernel of
\(\widetilde m(f)=m((Y^2 f)')\) on \(P_2\)
then consists precisely of polynomials vanishing
at \(r\), so \(\widetilde m=c\,\operatorname{ev}_r\)
for some \(c\ne0\). In particular, writing
\(m_j=m(Y^j)\),
\[
          2m_1=c,\qquad 3m_2=cr,\qquad 4m_3=cr^2.
\]
On the actual four comparison sites
\(\gamma_j y_j^2(y_j-r)=S(y_j)\). Since the four-site
leading sum kills \(P_2\), this gives \(m_3-rm_2=0\).
The three undivided readings give
\(m_3-rm_2=-cr^2/12\), so necessarily \(r=0\).
We obtain the forbidden propagating law with \(e=3\).
This covers all possible gcd degrees, including a
repeated zero root. Thus a valid later comparison in
this low model necessarily has a genuine live linear
cross pivot. The parameter-count gain from a singular
cross is not available here.

~~~sh
set -o pipefail
python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
The short symbolic replay checks the undivided moment
elimination and all three exact cardinal moments; the
original chronological zero-history proof is above.
