# At stage sixteen the next singleton seed must share the extra clock

Consider an original strict explicit width-25 order-sixteen tableau
with pure rooted ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\),
actual zero fifth fit, and fifteen reflected seed labels on
fifteen physical singleton seed sites. Work over a field with
\(16!\ne0\). Assume the unique extra row \(e\) outside the seeds,
blind rows and terminal is physical stage **16**, and all eight
original blind rows are earlier. Then the next original seed
row, **physical stage 17, has \(y_{17}=y_e\)**.
This proves a necessary shared-clock constraint, not impossibility
of stage sixteen. The earlier-blind premise is earned for the
nonorigin extra row by the
[nonzero upper-primitive gate](../erk16-width25-zero-fifth-fifteen-nonorigin-extra-lower/README.md),
including in characteristic zero and \(103\).

## 1. The quadratic signed suffix and constant Newton basis

Under these physical assumptions stages 17–24 are eight
different singleton seeds and stage 25 is the terminal.
Write \(a_i=y_{16+i}\), \(1\le i\le8\), in physical order,
\(\xi=y_e\ne0\), \(Y=\operatorname{diag}(y)\), and
\(v_m=A^m e_e\) for the literal extra axis. Let
\[
        T_k(Z)=\prod_{i=k}^8(Z-a_i),\qquad
        d_{16+i}(g_k)_{16+i}=\frac1{T_k'(a_i)}\quad(i\ge k),
\]
with each \(g_k\) zero elsewhere, including at the terminal.
These are signed physical coordinates, without any assumption
about numerical ordering. As in the
[seven-seed tail proof](../erk16-width25-zero-fifth-fifteen-extra-not17/README.md),
\[
 Yg_k=a_k g_k+g_{k+1},\qquad
 A g_k=\kappa_k g_{k+1}+\gamma_k e_t\quad (2\le k\le7).       \tag{1}
\]
Here the grade count differs by one: \(g_k\in E_{6+k}\) for
\(k\ge2\), since the later seed sum kills \(d\) powers through
\(7-k\), while \(g_1\in E_8\) is enough and does not assert
membership in \(E_7\). Consequently \(A g_1\) is in the span
of \(g_2,g_3,e_t\): it lies in \(E_9\), is supported on the
later suffix, and its seven seed sites with five signed
constraints allow an affine numerator. The two seed columns
\(g_2,g_3\) respectively have constant and linear numerator
relative to \(T_2\).
This is the additional physical degree of freedom at 16.

Let \(B_m=b^{\mathsf T}v_m=b_e\xi^m/m!\ne0\) for \(0\le m\le7\).
At a fixed suffix \(m\), \(v_m\in E_{8+m}\) has signed
seed coordinates
\[
              d_{16+i}(v_m)_{16+i}
                       =P_m(a_i)/T_m'(a_i),\quad i\ge m,
                       \qquad\deg P_m\le2,\quad 1\le m\le6. \tag{2}
\]
Here \(9-m\) actual seed sites and \(6-m\) signed restrictions
give the quadratic bound, with zero restrictions at \(m=6\).
Every numerator is nonzero, else \(Av_m=0\) by terminal
strictness, contrary to \(B_{m+1}\ne0\).

For \(G_{k,n}=b^{\mathsf T}A^n g_k\), the genuine reverse
recurrences proved by precisely the same flag calculation as
in the seven-seed tail are
\[
 \begin{split}
 (n+1)G_{k,n+1}&=a_kG_{k,n}+G_{k+1,n},\\
 G_{k,n+1}&=\kappa_k G_{k+1,n}
                     \qquad(k\ge2,\ n\ge1,\ k+n\le8).
 \end{split}                                                \tag{3}
\]
Indeed the error of \(YN^n b-(n+1) N^{n+1}b\) is in \(L_n\),
whose \(d\)-weighted degree at most \(n-1\) is killed by
\(g_k\) at \(n+k\le8\). For the extra row the paid word is
\[
              b^{\mathsf T} A^nY v_m=(n+1)B_{m+n+1}
                    \quad(n\ge1,\ m+n+1\le7).               \tag{4}
\]
It follows from \(N^m Y N^n b\) at the literal \(d_e=0\)
site, as in the stage-seventeen proof, not a scalar
assumption about a late tableau row.

## 2. Compare the first two profiles using the one additional tail direction

If any \(P_m,P_{m+1}\) are proportional for \(m\le4\), the
factorization \(T_m=(Z-a_m)T_{m+1}\) gives
\((Y-a_m)v_m=\rho v_{m+1}+\text{terminal}\).
Equation (4) with \(n=1,2\) then forces \(a_m=\xi\).
A constant \(P_m\) for \(m\ge2\) propagates by (1),
so neither \(P_2\) nor \(P_3\) can be constant: it would
give two consecutive proportionalities at indices
\(2,3\) or \(3,4\), contrary to distinctness.

If \(P_1\) is quadratic while \(P_2\) is affine, the first
seed component of \(v_1\) expands in \(g_1,g_2,g_3\) with
nonzero coefficient of \(g_3\), the unique quadratic
numerator direction. Under \(A\), the first two columns
have seed read in the span of \(g_2,g_3\).
The third gives \(\kappa_3 g_4\), the only quadratic
numerator relative to \(T_2\), so \(\kappa_3=0\).
But then \(A\) sends the entire affine \(v_2\) seed read
to a constant \(v_3\) seed read, contrary to the preceding
paragraph. Thus this degree-drop case cannot occur.

Suppose now \(a_1\ne\xi\). By the proportionality observation
\(P_1,P_2\) are not proportional. Since the degree drop was
excluded and \(P_2\) is not constant, \(P_1\) is a combination
of \(P_2,1,Z-a_2\). This is the full quadratic span when
\(P_2\) is quadratic; if both are affine, the \(Z-a_2\)
term can be omitted. On the physical tail after the
first seed, this gives
\[
            (Y-a_1)v_1=\rho v_2+\beta g_2+\gamma g_3
                                             +\text{terminal}.
\]
Here \((\beta,\gamma)\ne(0,0)\). Applying \(b^{\mathsf T}A^n\)
and (4) yields
\[
  U_n:=\beta G_{2,n}+\gamma G_{3,n}
              = L(n) B_{n+2},\qquad 1\le n\le5,
\]
where \(L(n)=n+1-\rho-(n+2)a_1/\xi\) is nonconstant
because \(a_1\ne\xi\). If \(\kappa_2=0\), (3) forces
both \(G_{2,n},G_{3,n}\) zero for \(2\le n\le5\), which
is incompatible with \(L\). Thus \(K=\kappa_2^{-1}\)
exists.

Write \(a=a_2\), \(G_n=G_{2,n}\), \(h_n=n+1-K\), and
\(D(n)=\beta h_n+\gamma K a\). From (3)
\(h_nG_{n+1}=a G_n\), as well as
\(U_n=\beta G_n+\gamma K G_{n+1}\).
In particular \(a U_n=D(n)G_{n+1}\) and
\(h_{n+1}U_{n+1}=D(n+1)G_{n+1}\).
Eliminating the same value gives, without dividing by
\(h_n,D(n),L(n)\), or any \(G\)-value,
\[
   \xi(n+2-K)D(n)L(n+1)=a(n+3)D(n+1)L(n)
                                      \quad (n=1,2,3,4).    \tag{5}
\]
Here \(D\not\equiv0\). If \(\beta\ne0\) this is immediate.
Otherwise \(\gamma\ne0\), and \(a=0\) would force
\(G_{n+1}=0\) except possibly at one root of \(h_n\),
hence too many zero values of \(U_n\), contradiction.

## 3. The resulting mixed words force two later distinct labels to coincide

Equation (5) is a polynomial identity, of degree at most
three, because its four test integers are distinct.
Compare leading coefficients, with the nonzero leading term
of \(D L\), to get \(a_2=\xi\).
Write \(L(n)=l(n+t)\), \(l\ne0\), and cancel the common
nonzero scalars in (5).

If \(D\) is constant, the identity is
\((n+2-K)(n+t+1)=(n+3)(n+t)\).
At \(n=-t\) it implies \(K=2-t\); cancellation then
gives \(t=2\) and \(K=0\), impossible.

If \(D\) is linear, write it as \(d(n+s)\).
The identity becomes
\[
                 (n+2-K)(n+s)(n+t+1)
                          =(n+3)(n+s+1)(n+t).
\]
Evaluation at \(n=-t\) gives either \(s=t\) or \(K=2-t\).
In the latter branch with \(s\ne t\), cancellation of \(n+t\)
and evaluation at \(n=-s\) force \(s=3\), then cancellation
of \(n+3\) gives \(t=3\), contradiction. Thus \(s=t\)
and canceling the shared factors gives \(K=-1\).
All these evaluations are identities of polynomials
over the field, not an assumed numerical distribution
of the tail labels.

It now follows from \(D(n)G_n=h_n U_n\) that
\(G_{2,n}=C(n+2)B_{n+2}\) for one \(C\ne0\),
initially at any \(n\) with \(L(n)\ne0\).
The recurrence \((n+2)G_{2,n+1}=\xi G_{2,n}\) from (3)
extends this expression to all \(1\le n\le5\) using
paid units, including a possible zero of \(L\).
Advancing with \(\kappa_2=-1\) gives
\(G_{3,n}=-C(n+3)B_{n+3}\), all nonzero for \(1\le n\le4\).
Thus \(\kappa_3\ne0\). Apply its recurrence at \(n=1,2\):
\((n+1-\kappa_3^{-1})\xi=a_3(n+3)\).
Subtraction yields \(a_3=\xi\), contradicting \(a_2\ne a_3\).

This contradiction discharges the assumption \(a_1\ne\xi\).
The necessary equality \(a_1=y_{17}=\xi\) refers to a
particular **later physical singleton seed row**. It is
not a repeat among the seed sites; the extra row is not
a seed. A shared next clock at stage 16 is not ruled out.
