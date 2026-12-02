# The uniform third-mark alias obstruction at clock-tight even length two

Retain the characteristic-zero \(q=6,\ldots,10\)
[genuine even literal length-two chart](../erk-written-even-literal-length-two-forward/README.md).
In particular \(t\) is the actual literal living *physical last*
unit coordinate, \(e_t\in E_q\), the core \(U\subset F_{q-2}\) is
invariant and raw, and the first three head marks in
\(F_q=U+wP_2(c)\) are independent. The actual marker uses
\(P=XD,\ D=L_q'/[q(q+1)]\), of degree \(q\) for \(P\).
The forward theorem earns \(Q=0\), all \(q-1\) model openings
and the first two foreign head-only marks at \(1,b_*\), where
\[
                 n=q-1,\qquad b_*=\frac{n+2}{2(n+1)}.
\]
Put \(u_*=X^2D'\). This packet excludes the actual clock-tight
case
\[
                 E_{q+1}=P_q(c)+U+wP_3(c).
\]
There is no condition on first-adjoint alignment or counts
of weights in this clock-tight result.

## 1. All actual zero-model aliases are earned

Every scalar polynomial \(A\) of degree at most \(q+1\)
with \(A(c)\in F_{q+1}\) vanishes at original zero and
satisfies the true moment tests \(\ell(X^j A)=0,\ 0\le j\le q-2\).
Here \(\ell\) is formal integration from zero to one.
These \(q-1\) conditions are independent on anchored
polynomials: restrict to \(X P_{q-2}\) and use the fixed
rational Gram of weight \(X\). Thus the possible scalar
space has dimension at most two. There are two genuinely
earned aliases:
\[
                         (X-1)P,\qquad JP .
\]
Indeed \(P(c)=e_t+u,\ u\in U\). Applying \(C-1\) gives a
true pure by \(C e_t=e_t\); applying \(A\) to \(e_t\)
gives zero and the true scalar primitive of \(P\), so
\(JP(c)\) is genuinely pure through grade \(q+1\).
The first alias has a simple origin zero and the second
a double one, proving independence. The normalized
model read of \(JP\) is
\[
                  \frac{JP}{u_*}=\frac{X-1}{(n+1)(n+2)}
                       \quad\text{on the fixed nodes}.
\]
It follows by differentiating \(X^2D+X^2(X-1)D'\) using
the genuine fixed Jacobi ODE. The other alias vanishes
on every fixed model root.

## 2. The actual third reveal pays two roots of its output head

All first \(n\) model openings have ties \(f(\gamma)=z_\gamma v(\gamma)\)
with \(z_\gamma=\kappa u_*(\gamma),\ \kappa\ne0\): the forced first two
foreign marks had the profile \(d=0\). On the next genuine event,
which exists by the \(q+2=n+3\) anchored actual quotient rank,
choose a true grade-\(q\) input with
\(v=(X-1)(X-b_*)\) and the anchored degree-\(n\) scalar
interpolant \(f\) taking values \(\kappa u_* v\) on the fixed roots.
All earlier reads are genuinely clearable by \(U\), since there
were only the \(n\) model openings and the two previous foreign
head marks. Repeated physical rows up to the same read are treated
with their original local quotient correction. Strictness gives
zero output through the new event.

The genuine output has nominal scalar model \(Jf\). Under the
clock-tight equality it is also represented as
\(F(c)+U+w v_+(c)\) with \(\deg F\le q,\ \deg v_+\le3\).
The difference \(F-Jf\) is one of the just-proved scalar
aliases through grade \(q+1\). On the fixed model openings
the output scalar reads equal \(\kappa u_*v_+\);
the prior foreign mark at \(b_*\) and the new event at \(x\)
force \(v_+(b_*)=v_+(x)=0\). Indeed the new event is either
a model completion or another head-only mark. Its clock is
distinct from \(1,b_*\), since the same effective nonmodel
condition cannot be booked twice.

## 3. The second root is still \(b_*\) for every degree

For this computation divide \(f\) by its overall scale \(\kappa\).
Its original anchored interpolant is obtained by dividing
\(XD'(X-1)(X-b_*)\) by \(D\) and multiplying the remainder
by \(X\). Only the leading two coefficients of the quotient
are needed:
\[
                       nX^2-n(b_*+1/2)X+A_0 .
\]
This is immediate from \([X^{n-1}]D/[X^n]D=-n/2\).
Subtract the derivative of \(X^2(X-1)(X-b_*)D\);
its primitive part is zero at the model nodes. The remaining
model primitive is
\[
 -(n+4)J(X^3D)+((n+3)b_*+n/2+3)J(X^2D)
                 - (A_0+2b_*)J(XD) .
\]
For \(M=n(n+3)\), the following three derivative identities
are direct consequences of the same Jacobi equation:
\[
 \begin{split}
 [X^2D+X^2(X-1)D']'&=(M+2)XD,\\
 [X^2D+X^3(X-1)D']'&=MX^2D+2XD,\\
 [X^4(X-1)D'-(X^4-2X^3)D]'&=(M-4)X^3D+6X^2D.
 \end{split}
\]
All are anchored at zero. On dividing model values by
\((X-1)u_*\), the respective \(J(XD),J(X^2D),J(X^3D)\)
have degrees \(0,1,2\) with leading coefficients
\(1/(M+2),1/M,1/(M-4)\).
Using the linear term in the last formula, the quadratic
and linear coefficients of \(Jf/(\kappa(X-1)u_*)\) are
\[
 -\frac{1}{n-1},\qquad
 \frac{6/(n-1)+(n+3)b_*+n/2+3}{M}
      =\frac{2b_*}{n-1}.
\]
The constant is immaterial, because it is the only change
allowed by the \(JP\) alias in this normalized expression.
Thus \(v_+\), a true polynomial of degree at most three, is
of the form \((X-1)(-X^2/(n-1)+2b_*X/(n-1)+c)\);
the equality of model values is polynomial equality on at
least five nodes. Its required zero at \(b_*\) makes it
exactly
\[
                      -\frac{(X-1)(X-b_*)^2}{n-1}.
\]
No third distinct clock can be a root. This contradicts the
actual new reveal. The accompanying independent rational
polynomial replay verifies the normalized cubic, up to its
only \(JP\)-controlled constant, at every \(q=6,\ldots,10\).
