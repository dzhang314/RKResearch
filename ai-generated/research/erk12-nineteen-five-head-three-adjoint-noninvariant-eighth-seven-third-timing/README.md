# The seven-visible late chart forces the third failure at literal 13

**Result.** Retain the original protected real strict nineteen-stage
ordinary rooted ERK12 full-spread solitary noninvariant flags
\((f_5,f_6;r,q)=(5,7;5,3)\), \(F_6=F_5+CF_5\), \(d\in U\),
\(bA=bY,\ (bA)_{18}\ne0\), \(\dim L_4=4,\ \dim L_5=5\),
and \(\dim E_8=17,\ E_8\ne\mathcal H\).
In the late seven-visible chart with fourth failure 14, newest
head 15, and distinct fifth/shadow at 16,17, the third positive
fixed failure is **literal 13**. This holds in both physical
orders and even if \(A_{15,14}=0\). It also holds in the
eight-visible newest-head-at-14 chart when \(A_{15,14}=0\):
the inverse strict adjacent swap applies because the head and
fourth clocks there are distinct. This is a written chronology
theorem, not in itself an exclusion or a new stage bound.

Use true rooted grades (size minus one), original \(Y=I-C\) and
\(s_0=g-g_jr_j\) from the
[literal-prefix theorem](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-literal-prefix/README.md).
Write \(m\) for the fifth failure. For this proof rescale
\(Y\) and \(A\) by \(U=Y_m>0\) (only in the numerical row
identities) so the fifth reflected clock is 1. Put
\(a=Y_j/U,\ w=Y_{14}/U,\ v=Y_{15}/U\) and let the
original auxiliary score be \(b^*\).
The nearby-repeat theorem and genuine third timing
setup give \(w>0\), \(w\ne1\), and \(v\notin\{1,w\}\).
The actual 15, \(j\), 18 auxiliary scores are zero.

As in the
[true quadratic necessity](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-seven-unary/README.md),
for the normalized polynomials
\[
 Q=X(X-1),\qquad P_3=(X-a)Q,\qquad P_4=(X-\theta)P_3
\]
the following are exact full original row identities
after the proportional rescaling indicated above:
\[
 \begin{aligned}
 \Delta_Q(b^*)&=s_0(Y/U-vI)\{\Lambda(Y/U-I)+B I\},\\
 \Delta_{P_3}(b^*)&=\lambda s_0(Y/U-vI),\\
 \Delta_{P_4}(b^*)&=k s_0(Y/U-vI)(Y/U-I).
 \end{aligned}                                                \tag{1}
\]
Here \(\Delta_P(\rho)=\rho P(Y/U)(A/U)-\rho(JP)(Y/U)\).
The second and third identities come from the literal-prefix
theorem and the first from the paid \(r_j A\) correction.
Their weights and matrix are the original ones, with no
fictitious equality of profiles. In particular \(\lambda\ne0\)
and \(\Lambda\ne0\).
The quartic primitive is chosen to vanish at 1,
so \(\theta=J[XP_3](1)/JP_3(1)\) since \(JP_3(1)\ne0\).
The scalar \(k\) may vanish. The original fifth and fourth
reads of (1), with strictness as in the cited results, give
\[
 \frac{B}{\lambda}=\frac{JQ(1)}{JP_3(1)},\qquad
 \frac{\Lambda}{\lambda}=
     \frac{JQ(w)JP_3(1)-JQ(1)JP_3(w)}
          {(w-1)JP_3(1)JP_3(w)},\qquad
 \frac{k}{\lambda}=\frac{JP_4(w)}{(w-1)JP_3(w)} .              \tag{2}
\]
Here \(JP_3(w)\ne0\) from its actual strict 14-read, and the
degrees and all divisions were paid before making this
normalization.

The prefix through 13 has rank thirteen in the original
carrier \(\mathcal H\), and the two core features have
already been measured through 5. Therefore 13 is either the
third positive fixed failure or another head reveal. In the
head case take its original localized comparison \(e\),
supported from 13 on its numerical clock \(x\), where
\(x\) is also reported in reflected units divided by \(U\).
The head census gives \(b^*e=0\) and \(s_0e=ge\ne0\).
Also \(x\ne v\) since the two off-core head reveals have
different effective labels (the head at \(p\) was seen
before 13). All three advancing score rows in (1) kill
the fifth and unit, and the literal 15 is silent. They are
supported through 14, so after the first support at 13
the only possible recipient is original 14. The primitive
score terms on \(e\) are all zero because \(b^*e=0\)
and \(e\) is localized. Thus the advancing content on
\(e\) of the three identities has the same actual scalar
\[
                        \beta=b^*_{14}(Ae)_{14}/U
\]
times \(Q(w),P_3(w),P_4(w)\), respectively.

If \(a=w\), the middle test reads zero on the left but
\(\lambda(x-v)s_0e\ne0\) on the right. Otherwise
\(P_3(w)\ne0\). Divide the first and third equalities
by the middle one using
\(P_3(w)=(w-a)Q(w),\ P_4(w)=(w-\theta)P_3(w)\).
They give
\[
 x-1=\frac{1/(w-a)-B/\lambda}{\Lambda/\lambda},
 \qquad (k/\lambda)(x-1)=w-\theta .                          \tag{3}
\]
No inversion of \(k\) is made. Substituting (2) and the
actual \(\theta\) into the difference of the second equation
of (3) gives exactly
\[
 \frac{k}{\lambda}
       \frac{1/(w-a)-B/\lambda}{\Lambda/\lambda}
       -(w-\theta)
                   =-\frac{w(w-1)}{5(w-a)}\ne0 .
\]
For clarity the polynomials used in this elementary
simplification are
\(JQ(X)=X^3/3-X^2/2\),
\(JP_3(X)=X^4/4-(a+1)X^3/3+aX^2/2\), and
\(J[XP_3](X)=X^5/5-(a+1)X^4/4+aX^3/3\).
The exact simplification is reproduced in [replay.py](replay.py).
This excludes every new-head status at actual 13, including
a head whose own label is fixed, and earns \(j_3=13\).

Finally in the eight-visible newest-head case with zero
\(A_{15,14}\), the literal adjacent transposition of
14,15 is strict and transports every rooted weight,
as proved in the
[adjacent transfer](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-adjacent-transfer/README.md).
The head and fourth clocks differ by the nearby-repeat
proofs, so the swap does not change which old row
is the first fixed failure on its own clock. The head
moves after the fourth, giving the seven-visible
chronology, while row 13 stays put. No transfer is
made if the edge \(A_{15,14}\) is nonzero.
