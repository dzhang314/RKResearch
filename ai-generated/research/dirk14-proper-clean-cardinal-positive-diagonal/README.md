# A genuine proper clean cardinal has strictly positive earliest physical diagonal

**Exact statement.** In an original ordinary order-14 real RK
tableau with lower triangular \(A\), let \(c_s=1,Ae_s=0\),
\(b_s=\beta_1>0\), and actual \(F_7\) vanish at literal
\(s\). Use the fixed positive degree-thirteen Lobatto rule
\(\Lambda=\{0,1\}\cup D^{-1}(0)\) with
\(D=L_7'/56,\ G=xD\), where \(L_7\) is shifted Legendre.
Let \(t\in D^{-1}(0)\) and \(C_t\) be an actual indicator
supported at \(t\) with ordinary mass \(\beta_t\),
zero \(F_7\) entries on all its physical support,
and an actual degree-six lift \(C_t+P_t(1)e_s\)
with scalar model \(P_t=G/[(x-t)G'(t)]\).
Then at its **first physical raw** the original literal
diagonal is
\[
             a_{ii}=I P_t(t)=\frac{\beta_t}{2}
                                  \big(1-L_7(t)^2\big)>0 .
\]
The class may be the true two-raw opposite-\(d\) pair.
This is an original causal result, not positivity of
individual ordinary weights or any diagonal at a later copy.

The true \(A C_t\) has scalar model \(I P_t\) of degree
seven since \(A e_s=0\), and true \(F_7\) error zero on
the actual clean class and terminal. At the first raw of
the class lower triangularity and its indicator give
\((A C_t)_i=a_{ii}\). Moreover \(B(C_t,A C_t)
=\beta_t I P_t(t)\), regardless of signs on its copies,
and \(B(e_s,A C_t)=\beta_1 I P_t(1)\).
True degree-six plus degree-seven pairing therefore gives
\[
 \beta_t I P_t(t)+P_t(1)\beta_1 I P_t(1)
     =\int_0^1 P_t I P_t=\tfrac12(I P_t(1))^2.
\]
The fixed ordinary exactness yields
\(I P_t(1)=\beta_t+\beta_1P_t(1)\), so
\(I P_t(t)=[\beta_t^2-\beta_1^2P_t(1)^2]/(2\beta_t)\).
The *same fixed* degree-thirteen Lobatto rule applied
to \(L_7P_t\) gives
\(0=\beta_t L_7(t)+\beta_1P_t(1)\)
by its actual Legendre orthogonality. Thus no separate
weight formula is needed.

For strictness, write \(a=x(1-x)\); the exact differential
identity \((aL_7')'=-56L_7\) gives
\[
       \left(L_7^2+a(L_7')^2/56\right)'
                    =(2x-1)(L_7')^2/56 .
\]
This energy is 1 at the endpoints and strictly below 1
in the interior, by integrating on either half and since
the derivative of the fixed nonconstant polynomial cannot
be identically zero on any interval. Thus \(|L_7(t)|<1\)
over the reals. The exact stdlib replay verifies the
polynomial identities and orthogonality without floating
point. This argument does not apply to a formal mixed
selector whose actual rows are not \(F_7\)-clean.

In the original two-carrier cubic compensation, the
retained diagonal is the original one times the nonzero
inverse-scale factor, including if the clean class is
the genuine opposite pair (the removed reverse pivot
is strictly before its retained partner).
Consequently any independently paid zero-diagonal
commutator excludes a **new** weighted clean proper
debut at that raw. That consequence must not be used
on a same-clock repeat whose diagonal was not paid,
nor on an \(\eta\)-silent sixth if its higher error
strip is unknown. No compiler or new stage bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
