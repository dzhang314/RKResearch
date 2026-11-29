# One reverse mask and a paid iterate exclude the last row-nine clean placements

**Real result.** In the maximal all-live rank-two nonhalf \(N=10\)
chart with a genuinely quadratic carrier profile and seven distinct
active clean clocks, the early clean slots \((r,s,u,v)\) cannot be
\((5,6,8,9),(5,7,8,9),(6,7,8,9)\).
All have \(u\) at physical row 8 and \(v\) at row 9, with exactly
two early carriers after both. The preceding
[double reverse-mask packet](../erk11-quadratic-double-reverse-mask/README.md)
excluded \((5,6,7,8),(5,6,7,9)\). Together they force the last
early clean to physical row 10 or 11, since the first nonorigin
clean requires at least three earlier carriers. No premise about
the forward grade-five class \(f\), ordinary reverse order, or
monotonic clock chronology is used. Other placements and the overall
17–18 gap remain open.

## 1. Two adjoint traces are collinear even without the second blank

Continue the notation of the two-mask packet:
\(P_2=(X-\theta)(X-1)\), \(U\) the literal grade-two clean selector,
\(W=QP_2\), \(J=\mathcal J W\), \(H=X(X-r)\), and \(m_j,n_j,w_j\)
the paid scalar integrals of that packet. Here
\(\mathcal I P=\int_0^X P\), \(\mathcal J P=\int_X^1 P\).
On this chronology \(h_2=A^*[U P_2(C)]\) is still wholly clean,
supported among \(0,r,s,u\): it has six distinct carrier zeros
and trace degree at most five. Its \(H\)-masked moment row
therefore still has the actual signed charges at \(s,u\),
with neither assumed nonzero.

Consider both actual vectors
\[
 h_3=A^*[\,U P_2(C)(C-v)\,],\qquad
 h_{22}=(A^*)^2[\,U P_2(C)\,].
\]
Both vanish at and after \(u\), by strict backward support; for
\(h_{22}\) use the just-proved support of the actual \(h_2\).
For either vector its first three carrier barycentric moments
vanish. For \(h_3\) this is the grade \(5+(3+j)\) pairing
of its input with \(A(\delta C^j)\); for \(h_{22}\) it is
grade \(4+(4+j)\) with \(A^2(\delta C^j)\), \(j=0,1,2\).
Both have carrier trace degree at most six. The same six
distinct later carrier zeros leave at most one carrier polynomial
direction. Thus the traces are collinear, including zero traces.
Their surviving clean coordinates are among \(0,r,s\).

The \(b\)-moment models of \(h_3,h_{22}\) are respectively
\(J_3=(X-v)J+\mathcal J J\) and \(J_{22}=\mathcal J J\)
through scalar test degree four. These are obtained by transposing
one or two actual forward primitives with total grade at most ten,
not by assuming reverse method order. Pair with \(H(X-s)\)
and \(XH(X-s)\), which kill the three clean coordinates. The two
columns of reads are proportional on the actual carrier direction,
so their determinant is zero. With \(M_j=m_{j+1}-s m_j\),
\(N_j=n_{j+1}-s n_j\), and \(M_{j+1}=uM_j\), its cleared form is
\[
             (u-v)M_0(N_1-uN_0)=0.
\]
When the \(u\) charge is live, \(M_0=\lambda_u(u-s)\ne0\),
and this forces the same symmetric relation
\[
             n_2-(s+u)n_1+su\,n_0=0.                   \tag{1}
\]
There is no division by \(M_0\) in the zero-u-charge case.

## 2. An independent clean causal read pays the missing norm

Pair the same two vectors with \(U H(C)\) (grade four), which
kills all carrier coordinates and the clean coordinates \(0,r\).
Only \(s\) can contribute. This rooted read is paid by
\(4+6=10\) for \(h_{22}\) (two forward primitives), and
\(5+5=10\) for \(h_3\) (one forward primitive).
At the actual clean row \(s\) both adjoints have only one later
input with possible nonzero value, namely \(u\). Write
\(V_3=U P_2(C)(C-v)\), and \(V_3(u)=W(u)(u-v)\ne0\).
Those adjoint values at \(s\) are therefore the same physical
weighted edge times \(h_2(u)\) or \(V_3(u)\), respectively.
Cross-multiplication remains valid if that edge or \(h_2(u)\)
is zero.

Define
\[
 B=\int J\,\mathcal I(Q H),\qquad
 \ell_j=\int J Q H X^j\quad(j=0,1),\quad
 w_{su}=w_2-(s+v)w_1+sv w_0 .
\]
The one-charge read of \(U P_2(C)H(C)(C-s)(C-v)\) has
grade eight and sees exactly \(u\), giving
\(w_{su}=b_u W(u)H(u)(u-s)(u-v)\ne0\).
Since \(M_0=b_u h_2(u)H(u)(u-s)\), the shared-edge cross is
\[
             w_{su} B-M_0(B+\ell_1-v\ell_0)=0.          \tag{2}
\]
Here \(B\) and \(B+\ell_1-v\ell_0\) are precisely the scalar
reads against \(QH\) of \(h_{22}\) and \(h_3\).
In particular \(M_0=0\) now forces \(B=0\) independently.

## 3. Projection and guards

Keep \(D,S,T,C_j,L,R_0\) from the prior packet.
If \(D\ne0\) then both signed charges are live, so (1) is
available; \(v=C_1/C_0\) has a live denominator by the actual
ordinary selector one-charge read. Multiply (2) by \(C_0\).
Write
\[
\begin{aligned}
 B_3&=C_0(B+\ell_1)-C_1\ell_0,\\
 E_0&=(C_0w_2-C_1w_1)B-m_1B_3,\\
 E_1&=(-C_0w_1+C_1w_0)B+m_0B_3.
\end{aligned}
\]
Then \(E_0+E_1s=0\), and \(Ds^2-Ss+T=0\) implies
\(R_2=DE_0^2+SE_0E_1+TE_1^2=0\) by a cleared norm.
No division by \(E_1\) is performed.

For exceptional earliest coefficient \(E=a-6y^2=0\)
the already forced \(r=y=3/4\) is used with original \(Q\).
The exact univariate gcd of \((L,R_0,R_2)\) in \(t\) is 1,
and the singular \((D,S,T)\) gcd is also 1. On \(E\ne0\) the
same live profile scaling as in the prior packet is used.
Here \(R_2\) is exactly divisible by \(D\); its quotient has
bidegree \((34,34)\). This cancellation is restricted to
the regular branch \(D\ne0\).

The monic gcds of the two padded resultants from \(L\)
against \(R_0,R_2/D\), on the \(r\) and \(y\) axes, are
\[
 \begin{split}
 &(r-3/4)^{18} P_{42,r}^2 (r-3/2)^4 (r^2-8r/3+2)^6,\\
 &(y-3/4)^{18} P_{42,y}^2 y^{22}.
 \end{split}
\]
The \(P_{42,z}\) factors are **exactly** the prior singular
axes after removing \(z=3/4\). The quadratic \(3r^2-8r+6\)
is strictly positive by \(3(3r^2-8r+6)=(3r-4)^2+2\).
The actual guard is \(y\ne0\).
Directly at \(r=3/4\) or \(r=3/2\), the gcds of the three
specialized regular equations in \(y\) force respectively
\(y=3/4\) or \(y=0\), both forbidden here.

At each real \(P_{42,r}\) root the certified exact singular
match from the prior packet applies unchanged: its existence
uses the finite singular resultant plus leading-degree and
\(m_0\) guards, then complex-root separation gives uniqueness.
The new regular equations have nonzero interval residuals at
100 other real pairs, leaving exactly the 10 same singular
boxes. Hence all regular possibilities are exactly singular,
not merely near a \(D=0\) fibre.

For \(D=0\), the actual two-charge row forces \(S=T=0\).
The same 10 real width pairs (with the earliest exception
already paid) have \(m_0\ne0\), so at least one charge is live.
If \(M_0\ne0\) then (1) holds and the prior interval proof of
failure of the symmetric ordinary hull applies to both orders.
If \(M_0=0\), (2) forces \(B=0\); its strict enclosure at each
of the 10 pairs excludes this case too. No degenerate charge
was silently reconstructed as two live cells.

## Replay

`python replay.py` uses the two-mask packet as a sibling,
with Python FLINT 0.9.0 and assertions active. It independently
constructs the new norm, checks the specialized factors and
strictly encloses the zero-u-charge test in all 10 matched
real boxes. Stock Lean verifies the scalar cross and positivity
identities, not the physical flags or the resultant calculation.
