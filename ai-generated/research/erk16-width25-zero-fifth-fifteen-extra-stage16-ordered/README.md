# The stage-sixteen shared-next case has a nonreal ratio

Consider the original strict explicit width-25 ordinary order-sixteen
chart with original pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\),
actual zero fifth fit, and fifteen reflected seed labels on fifteen
physical singleton seed sites. Work over a field with \(16!\ne0\).
Assume its unique nonseed/nonblind/nonterminal extra row \(e\) is
stage 16 and all eight blind stages physically precede it.
Then, for \(\xi=y_e\), the reflected ratio \(T=y_{19}/\xi\)
satisfies \(21T^2-28T+10=0\). Thus **stage 16 is impossible
over an ordered field**. Over a general paid field this
lemma only imposes the quadratic ratio; it does not infer
nonexistence from a real discriminant.

For the nonorigin extra row over an ordered field, the
[nonzero upper primitive](../erk16-width25-zero-fifth-fifteen-nonorigin-extra-lower/README.md)
earns the earlier-blind premise. The
[stage-seventeen exit](../erk16-width25-zero-fifth-fifteen-extra-not17/README.md)
and the previous upper cut then improve its upper chronology
to **\(e\le15\)** over ordered fields. No claim is made
that positions 14 or 15 are impossible.

## 1. The two leading tail profiles lie on the same quadratic line

Use the
[stage-sixteen necessary shared-next result](../erk16-width25-zero-fifth-fifteen-extra-stage16-shared-next/README.md)
and its notation:
\(a_i=y_{16+i}\) for the eight true later seed rows,
\(v_m=A^m e_e\), \(B_m=b_e\xi^m/m!\),
\(G_{k,n}=b^{\mathsf T}A^n g_k\) for the constant signed
suffix vectors \(g_k\), and \(P_m\) for the actual signed
quadratic numerators of \(v_m\).
Its conclusion is \(a_1=\xi\), so each of \(a_2,\ldots,a_8\)
is different from \(\xi\) by singleton distinctness.
The true recurrences for \(k\ge2,n\ge1,k+n\le8\) are
\[
 (n+1)G_{k,n+1}=a_kG_{k,n}+G_{k+1,n},\qquad
 G_{k,n+1}=\kappa_k G_{k+1,n}.                               \tag{1}
\]
When \(m=1,2\) and \(P_m,P_{m+1}\) are not proportional,
with \(P_{m+1}\) quadratic, decompose their tail numerator
as in that proof:
\[
 (Y-a_m)v_m
    =\rho v_{m+1}+\beta g_{m+1}+\gamma g_{m+2}
                                     +\text{a terminal term}.
\]
Here \((\beta,\gamma)\ne(0,0)\). Pairing with the true mixed
reverse word at \(n\ge1,\ m+n+1\le7\), with the terminal
killed by \(A^n\), gives
\[
 \beta G_{m+1,n}+\gamma G_{m+2,n}
         =\bigl((n+1)-\rho-a_m(m+n+1)/\xi\bigr) B_{m+n+1}.
                                                               \tag{2}
\]
A proportional pair instead gives \(a_m=\xi\) by subtraction
at \(n=1,2\), valid for \(m\le4\), with no ordinary tap sign
assumption.

Both \(P_2,P_3\) are genuinely quadratic in the shared-next
case. To see this, any constant \(P_k\) for \(k=2,3,4\)
propagates as a constant by (1) in the Newton suffix basis,
with nonzero subsequent profiles. The proportional comparison
at that \(k\) forces \(a_k=\xi\), already impossible.
If \(P_2\) is affine, \(P_3\) is affine too by advance of
\(g_2,g_3\). They cannot be proportional since \(a_2\ne\xi\).
Then the affine version of (2) has just the \(G_{3,n}\)
term after removing \(v_3\), so
\(G_{3,n}=C(n+z)B_{n+3}\), \(1\le n\le4\), \(C\ne0\).
The second recurrence in (1) forces \(\kappa_3\ne0\),
as otherwise at least three of those values would vanish.
Substitution in the first recurrence at \(k=3\)
gives a degree-two polynomial identity across \(n=1,2,3\):
\(\xi(n+1-\kappa_3^{-1})(n+1+z)=a_3(n+4)(n+z)\).
Its leading coefficient gives \(a_3=\xi\), contradiction.
Hence \(P_2\) is quadratic. If the next \(P_3\) were affine,
the \(g_4\) component of \(v_2\) is nonzero and could
not advance into \(g_5\); thus \(\kappa_4=0\).
The affine \(v_3\) would then advance to a constant
\(P_4\), already impossible. This proves the assertion.

Now suppose \(P_1,P_2\) are not proportional. Use (2)
at \(m=1\). With \(a_1=\xi\), its right side is a
constant \(L=-1-\rho\) times \(B_{n+2}\) for \(1\le n\le5\).
If \(L\ne0\), then \(\kappa_2\ne0\) by (1). Put \(K=\kappa_2^{-1}\)
and \(D(n)=\beta(n+1-K)+\gamma K a_2\).
The same two recurrences give \(D\not\equiv0\):
the only potential loss is \(\beta=0,\ a_2=0\), in
which case \((n+1-K)G_{2,n+1}=0\) would kill the
nonzero \(L B_{n+2}\) at at least four indices.
Eliminating \(G_{2,n+1}\), as in the shared-next
ingress, now gives
\[
                    \xi(n+2-K)D(n)=a_2(n+3)D(n+1)
                                \qquad(n=1,2,3,4).
\]
This polynomial has degree at most two; leading
coefficients force \(a_2=\xi\), contradiction.
So \(L=0\), and
\(\beta G_{2,n}+\gamma G_{3,n}=0\) for all \(1\le n\le5\).

This zero relation and (1) force
\(G_{3,n}=G_{4,n}=0\) at \(n=2,3\).
If \(\kappa_2=0\), then \(G_{2,2},\ldots,G_{2,6}=0\),
so \(G_{3,2},\ldots,G_{3,5}=0\) by the first recurrence.
If \(\kappa_2\ne0\) and one of \(\beta,\gamma\) is zero,
the zero relation kills the other sequence and gives
\(G_{3,2},G_{3,3},G_{3,4}=0\) by (1).
If all are nonzero it would force
\(G_{2,n+1}=R G_{2,n}\) with one nonzero ratio \(R\).
A nonzero value anywhere would propagate to all six values,
and \((n+1-K)R=a_2\) at \(n=1,2\) would contradict \(R\ne0\).
So again \(G_{3,2},G_{3,3},G_{3,4}=0\).
In all cases the first recurrence at \(k=3\) kills
\(G_{4,2},G_{4,3}\).
But \(P_2,P_3\) are nonproportional since \(a_2\ne\xi\),
and (2) at \(m=2\) has a nonconstant affine coefficient
of \(B_{n+3}\). It cannot vanish at both \(n=2,3\).
This contradiction proves \(P_1,P_2\) proportional.

The proportional comparison now gives \(\rho=-1\)
in \((Y-\xi)v_1=-v_2+\eta e_t\).
In fact \(\eta=0\) by \(b^{\mathsf T}Yv_1=b^{\mathsf T}Av_1=B_2\)
and \(\xi B_1=2 B_2\), since the terminal weight is
nonzero. In particular \((A+Y-\xi)v_1\) has zero
seed component. Since \(P_1\) is quadratic, the
\(g_3\) coefficient of \(v_1\) in its actual
\(g_1,g_2,g_3\) expansion is nonzero. On this basis
the only contributor to its \(g_4\) advance in
\(A+Y-\xi\) is that coefficient times
\(\kappa_3+1\) (the advance of \(g_1\) cannot reach
the \(g_4\) direction). Therefore \(\kappa_3=-1\).

## 2. The remaining mixed words force the quadratic ratio

Use (2) now at \(m=2\), with a fixed pair of coefficients
\((\beta,\gamma)\ne(0,0)\) from this comparison.
Then \(\beta G_{3,n}+\gamma G_{4,n}\), divided by
\(B_{n+3}\), is a nonconstant affine function of
\(n=1,2,3,4\), since \(a_2\ne\xi\).
But \(\kappa_3=-1\) gives
\[
        (n+2)G_{3,n+1}=a_3G_{3,n},\qquad G_{4,n}=-G_{3,n+1}.
\]
If \(a_3=0\) or \(G_{3,1}=0\), the combined sequence
would vanish at both \(n=2,3\), impossible. So both
are nonzero. The displayed recurrence then gives
\(G_{3,n}=2G_{3,1}a_3^{n-1}/(n+1)!\).
Writing \(T=a_3/\xi\), we conclude that
\[
                   T^n(n+3)\bigl(\beta(n+2)-\gamma a_3\bigr)
\]
is affine in \(n=1,2,3,4\), up to the same nonzero
factor for all four values. The two second differences
are homogeneous equations on \((\beta,-\gamma a_3)\),
a nonzero vector. Their determinant is exactly
\(-2T^3(T-1)^2(21T^2-28T+10)\), as checked by the
companion symbolic replay. Since \(T\ne0,1\) by
\(a_3\ne0\) and the distinct actual labels \(a_3,a_1=\xi\),
the asserted quadratic holds. Over an ordered field
its left side is \(21(T-2/3)^2+2/3>0\), contradiction.

Run the exact second-difference determinant replay with Python and SymPy:

    python3 replay.py
