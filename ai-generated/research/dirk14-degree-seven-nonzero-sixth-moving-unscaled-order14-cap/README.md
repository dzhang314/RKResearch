# Moving all three clean old clocks does not give order 14 in the unscaled fold

This excludes ordinary order fourteen in the following **unscaled
12+8 architecture**, even with arbitrary real new weights. It does
not exclude real width twenty in general, and it does not exclude
order thirteen for a changed old bank.

Retain the first nine literal rows of the [twelve-old
half-trapezoid bank](../dirk14-degree-seven-half-trapezoid-old/README.md).
Append three further old rows with distinct proper clocks, different
from both \(c=0,1\). They can move and use any causal taps
(including earlier appended rows). Require their literal integration
of \(P_5\) and zero actions on the original four \(F_6\) columns
\(h,ch,c^2h,g\), with those columns extended by zero at the
three clean rows. Their old \(P_7+F_6\) decoder is nonsingular.
Only the five clean old rows at \(0,1\) and the three appended
clocks may have old weights. In the same [two-print
fold](../dirk14-degree-seven-nonzero-sixth-order13-cap/README.md)
the eight new labels in reverse order consist of the literal
first origin \(X=0\), then seven distinct proper labels none
at the five measured old labels. All weights can be signed
or zero. There is no specified split at the origin.

## 1. Actual order forces a measured polynomial print

Let \(X=1-c\), let \(B\) vanish exactly at the five measured old
labels in \(X\), and use \(Z_m,D_j\) from the linked fold.
The true cubic \(h=Ac^2-c^3/3\) is zero at every measured old
site and on the new bank. The three \(D(c^j h)\),
\(j=3,4,5\), give \(BP_2\) in \(Z_9\): their independence
modulo \(F_6\) is already certified on the unchanged **first
nine physical rows**. A nonsingular decoder carries this
independence to degree-seven polynomials, and each has the five
actual measured zeros. The true reflected bushes add the next
degrees as in the previous cap, giving \(BP_5\subset Z_{11}\)
and \(BP_6\subset Z_{12}\).

Suppose the original order is 14. The original unary/leaf identities
give \(D_1\perp Z_{12}\) and \(D_2\perp Z_{11}\). In this calculation
the measured old rows kill the four \(F_6\) inputs and integrate
\(P_5\), and the literal full sixth/seventh primitive prints
have their paid \(X^j\) moments for \(j=1,2\). Thus the exact
transfer in the linked cap applies, with one additional order.
The origin components of \(D_1,D_2\) vanish by reverse triangularity.
On the seven proper coordinates the \(BP_6\) tests force \(D_1=0\).
At least one proper weight is live by scalar exactness for \(B^2\).
On the first such row \(D_1=0\) forces self \(x_i/2\), so
\((D_2)_i=w_i x_i^3/6\ne0\), independently of any earlier zero
weights. Hence \(D_2\) is the nonzero multiple of the seven-point
weighted cofactor \(1/[B(x_i)Q'_7(x_i)]\) from the \(BP_5\) tests.

Let \(u=A(c^3h)\), a true size-eight discrepancy with pure model
zero. Write \(T=D(u_{\rm old})\) and \(\Gamma=Z(u)\).
The original leaf pads through \(X^3 u\) are in size at most
eleven. Their clock corrections are polynomials of degree at
most ten vanishing on the five measured copies, so \(D_2\)
annihilates them. Hence \(D_2\) annihilates \(X^k\Gamma\) for
\(0\le k\le3\). The seven-point interpolation sums successively
remove the top four coefficients of the interpolation of
\(\Gamma_i/B(x_i)\). Therefore \(\Gamma_i=B(x_i)S(x_i)\) on the
proper new sites for some \(S\in P_2\). All weights are still
the original weights, including any erased physical stage.

The full measured \(u\) thus equals the evaluation of \(L=T+BS\)
except possibly at the first new origin. On the original
unscaled old endpoint rows both original values of \(u\) vanish,
so \(L(0)=L(1)=0\). Its full signed moments through six vanish
by the original rooted order, and positive powers of \(X\) kill
the possible new-origin discrepancy. The exact scalar rule
through degree thirteen therefore gives
\(\int_0^1 X^j L(X)=0\) for \(1\le j\le6\).
As \(L\in P_7\), write \(L=X(X-1)V\) with \(V\in P_5\).
The permitted test \(X V\) gives
\(\int_0^1 X^2(X-1)V(X)^2\,dX=0\), forcing \(V=0\) over the
reals. Consequently the actual \(A(c^3h)\) action must vanish
at all five measured old sites.

## 2. The first appended old row cannot have zero print

Let \(t\) be the **first physical** appended proper old clock.
Only the fixed nine donors and its own diagonal are available
to this row. The original square feature equations are on
\(P_5+F_6\). The fixed donor null vector has scalar polynomial
\[
 p(t)=t(t-1)(35t^3-60t^2+30t-4)/105 .
\]
Its actual primitive read is
\(J_c p(t)=t^2(t-1)^2(5t-2)(7t-6)/630\);
the literal equation is \(a_{tt}p(t)=J_c p(t)\).
The gcd is exactly \(t(t-1)\), so an admissible proper clock
cannot be at the still-undivided polar. The live square solve
then gives the original action
\[
 (A_o(c^3h))_t=
 \frac{2t^3(t-1)^3(23t^2-38t+16)}
      {2835(35t^3-60t^2+30t-4)} .
\]
Its numerator is nonzero, since
\(23(23t^2-38t+16)=(23t-19)^2+7\).
This contradicts the forced measured zero and completes the
exclusion. The derivation never imposes that later appended rows
omit their available earlier-clean taps.

A nonunit overall old scale changes \(L(0)=0\) to a zero at
a shifted interior clock, so this positivity argument no
longer applies. A new overlap or a repeated new proper site also
changes the Vandermonde count. These alternatives remain outside
this result.

## Exact replay

The only executable predecessor is the literal rational old bank.
The replay verifies the first-nine rank and measured reads, the
original moving square system, the no-polar gcd, and both genuine
sixth and marked eighth actions of its first appended row.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
