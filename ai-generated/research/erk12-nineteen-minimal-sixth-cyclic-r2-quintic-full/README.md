# The full fourth adjoint cannot sustain the cyclic quintic ERK12 head

**Result.** In a real explicit width-nineteen tableau of ordinary
rooted order twelve with \(f_5=5,f_6=6\), the full nonaligned
cyclic case
\[
       W=L_5=\operatorname{Ann}(E_6)=\ell P_5,\qquad
       \ell=bA-b(I-C)\ne0
\]
is impossible. This packet closes its precise last branch, forward
\(r=2\) with a genuine quintic fit and \(L_4=\ell P_4\).
It does not exclude the noncyclic or aligned backward charts or
other pure-rank pairs at width nineteen. The unrestricted real
interval stays **19–21**.

Use grade equal to rooted size minus one, the original strict
\(A\), original ordinary row \(b\), and \(Y=I-C\).
The [cyclic core](../erk12-nineteen-minimal-sixth-cyclic-core/README.md)
and [four-head exit](../erk12-nineteen-minimal-sixth-cyclic-r4/README.md),
[three-head exit](../erk12-nineteen-minimal-sixth-cyclic-r3-complete/README.md),
[two-head fit](../erk12-nineteen-minimal-sixth-cyclic-r2-fit/README.md)
and [minimum fourth exit](../erk12-nineteen-minimal-sixth-cyclic-r2-quintic-minimum/README.md)
leave precisely the stated branch. In it \(L_2=\ell P_1\),
\(L_3=\ell P_2\), and the final six **physical** rows 14–19
are all \(\ell\)-active with different actual clocks.
The three literal raw masks are at physical 2,3 and either
4 or 5, hence none is among the last seven.
There is no ordering of numerical values and no assumed
nonzero \(b_i\) at the six active rows other than the literal
terminal \(b_{19}\ne0\), which follows from the real
width-eighteen floor. The last reflected clock \(t\ne0\)
since \(\ell_{19}=-b_{19}t\) is active.

## 1. Actual seven-position bank and its paid one-slot rows

Write \(y_j=1-c_{13+j}\), \(0\le j\le6\), so \(y_6=t\).
For \(1\le j\le6\) let \(v_j\) be the normalized barycentric
column on **exactly the physical suffix** \(13+j,\ldots,19\),
with nonzero reads
\[
 (v_j)_{13+i}=\frac{1}{\ell_{13+i}\prod_{k\ge j,\ k\ne i}(y_i-y_k)}
                      \quad(i\ge j).
\]
Thus \((Y-y_jI)v_j=v_{j+1}\) for \(j<6\), and
\(\ell p(Y)v_j=[X^{6-j}]p\) for \(\deg p\le6-j\).
In particular the true \(v_1\in E_7\): the actual \(E_7\)
has rank fourteen by its degree-eight restriction to
the fourteen active rows and its five free silent axes,
and equals \(\ker(\ell P_4)\). This is the full-fourth
alternative in the two-head fit. There are two ways
to define the actual starting column at physical 13:

* If \(\ell_{13}\ne0\), all seven suffix clocks are
  distinct and \(v_0\) is the normalized barycentric column
  on all seven, genuinely \(E_6=\ker(\ell P_5)\), with
  \((Y-y_0I)v_0=v_1\).
* If \(\ell_{13}=0\), it is one of the two literal
  mismatch rows, not an original raw mask or origin,
  so \(v_0=e_{13}\in E_6,\ b_{13}\ne0\).
  Here \(Yv_0=y_0 v_0\). If \(y_0=0\), the literal
  axis has true model \(XD\) of the
  [direct delayed marker](../erk12-nineteen-minimal-sixth-invariant-adjoint/README.md#1-broad-ingress-noninvariance-and-the-true-forward-marker).
  The original strict prefix has twelve rows. Each of
  its numerical fibres is read surjectively in \(E_6\)
  because \(W\) has no localized row. Subtract at most
  three pure mask dimensions and the literal origin
  anchor: there remain \(12-3-1=8=6+r\) genuine
  effective reveals. Thus the direct marker rules
  out \(y_0=0\) in this second branch. Its numerical
  clock may otherwise repeat an active clock.

By strictness and the true \(\ell P_4\) tests on \(E_7\),
in either case \(Av_0=k_0 v_1\). Likewise,
\[
        Av_1=U(Y)v_1,\quad Av_2=V(Y)v_2,\qquad
        \deg U,\deg V\le2,\quad U(y_1)=V(y_2)=0.               \tag{1}
\]
Indeed \(Av_1\in E_8\) annihilates \(\ell P_2\)
and has only the last five possible coordinates,
so it lies in \(\langle v_2,v_3\rangle\).
Similarly \(Av_2\in E_9\) annihilates \(\ell P_1\)
and lies in \(\langle v_3,v_4\rangle\).
The Newton clock factors give exactly (1).
For \(j=3,4,5\), \(Av_j=k_j v_{j+1}\).
Use strictness and the transported actual \(L_2,L_3\)
moments: for \(j=3\), both \(\ell A\in\ell P_1\)
and \((\ell Y)A\in\ell P_2\) kill \(v_3\);
for \(j=4\), \(\ell A\) kills \(v_4\);
for \(j=5\) only the terminal is possible.

All genuine one-slot word differences with zero exact
scalar functional at cost \(d>0\) belong to \(L_d\).
For example, \(bY^n A-bY^{n+1}/(n+1)\) has zero
model by an upper primitive, and costs \(n+1\).
The exact grades on the needed columns are as follows:
* \(v_0\) pays all costs at most five because it is
  actual \(E_6\) and \(L_5=W\);
* \(v_1\) pays costs at most four because it is actual
  \(E_7\);
* \(v_2\) pays costs at most three; \(v_3\) also pays
  costs at most three, even though its natural
  forward grade is nine: all the true residuals
  through three are \(\ell P_2\), and its four
  actual distinct barycentric sites annihilate those
  rows;
* \(v_4\) pays costs at most two by \(L_2=\ell P_1\),
  and \(v_5\) pays cost one.
In particular for \(v_j\), \(j=0,1,2,3\),
\(bY^n A v_j=bY^{n+1}v_j/(n+1)\)
holds respectively for \(n\le4,3,2,2\).
This is an actual row payment and not an enlarged
ordinary order or a lowered rooted grade.

The first two reverse pivots of the
[minimum fourth packet](../erk12-nineteen-minimal-sixth-cyclic-r2-quintic-minimum/README.md#1-two-exact-reverse-pivots-paid-at-grades-two-and-three)
use only \(L_2,L_3\); their hypotheses are still exact.
The degree-one and degree-two leading coefficients of
\((\ell A)/\ell\) and \(((\ell Y)A)/\ell\) are nonzero.
The barycentric top tests therefore give \(k_5,k_4\ne0\).
If \(k_3=0\), the paid \(bA^2Y v_3=3bA^3 v_3\) and
\((Y-y_3I)v_3=v_4\) give
\(0=bA^2v_4=k_4k_5 b v_6\), contrary to
\(b v_6=b_{19}/\ell_{19}=-1/t\ne0\).
This also proves that each of the last three **literal
adjacent physical** taps is nonzero: the first output
read of \(Av_j=k_jv_{j+1}\) can see only the first input
read of \(v_j\). No analogous statement is needed for
the other actual adjacent taps.

## 2. Two reverse vetoes and a nonzero first advance

Let \(N\) be the original reversed strict transpose,
\(v=b^\mathsf{T}\) in that order, and \(y\) the corresponding
reflected clocks. Write \(\alpha_i=v_i/\ell_i\) at active
rows, permitting \(\alpha_i=0\). The actual formulas are
\[
 Nv=vy+\ell,\quad N(vy)=v y^2/2+\ell R_1(y),
 \quad N\ell=\ell D_1(y),\quad \deg R_1,\deg D_1\le1 .
\]
If \(\alpha_i=Q(y_i)\) on the initial six reverse
rows for a polynomial \(Q\in P_3\), then
\(N(\ell yQ)=\ell T_5(y)\) genuinely, since
\(\ell yQ\in L_4=\ell P_4\) and \(L_5=\ell P_5\).
On the six actual measured rows it equals \(N(vy)\),
by strictness and the agreement on predecessors.
Hence \(T_5=Qy^2/2+R_1\) identically by degree and six
distinct clocks. It follows that
\[
               N[y(v-\ell Q)]=y^2(v-\ell Q)/2
\]
globally. Strictness forces \(y(v-\ell Q)=0\) because
this input itself vanishes at all \(y=0\) rows, whereas
its true sum is \(1/2\) by ordinary moments and
\(\ell P_4\mathbf1=0\). Thus no such cubic fit exists.
The same proof forbids a **constant** fit on the first
three reverse rows, since for constant \(Q\) the exact
advancing row is the genuine quadratic \(Q\,N(\ell y)\),
so three roots suffice.

Second, suppose \(\alpha_i y_i\) is affine on the
initial six reverse rows. Because \(\alpha_1 t=-1\),
one has \(\alpha_i y_i+1=\delta(y_i-t)\) there.
The nonzero affine pivot gives
\(N\ell=\ell\gamma(y-t)\) for \(\gamma\ne0\),
so \(N(v-\delta\ell/\gamma)\) is zero on those
rows. The now proved nonzero literal adjacent taps
at reverse rows 2,3,4 imply successively
that the first three entries of \(v-\delta\ell/\gamma\)
are zero. This is the forbidden constant fit just proved.

It follows that \(k_0\ne0\). If the start is literal
\(v_0=e_{13}\), then \(bAv_0=b_{13}y_0\ne0\).
For the barycentric start, if \(Av_0=0\), the actual
cost-five words would give
\(bY^j v_0=j!\,bA^j v_0=0,\ j=1,\ldots,5\).
On the seven distinct sites the first five moments
of \(y_i\alpha_i\) against the normalized barycentric
row then vanish. This makes that interpolating polynomial
affine: remove the leading coefficients in descending
order upon multiplying by \(1,y,\ldots,y^4\).
It would also be affine on the last six, impossible.

Write \(B_n=bY^n v_1\). Two other applications of
the barycentric argument on six actual sites give
\[
 \begin{array}{ccl}
 B_0=B_1=0
    &\Longrightarrow& \alpha_i \text{ fits a cubic},\\
 B_1=B_2=B_3=B_4=0
    &\Longrightarrow& y_i\alpha_i \text{ fits an affine}.
 \end{array}
\]
Both are therefore impossible. These statements
include a possible active unit row with \(y_i=0\);
the proof never divides by that clock.

## 3. Physical 13 active: regular and singular scalar tests

Set \(a=y_0\) and \(\lambda=1/k_0\ne0\).
Let \(M_n=bY^n v_0\). The true relation
\(Av_0=k_0(Y-a)v_0=k_0v_1\) and the actual
upper primitives on \(v_0\) give
\[
 (\ n-\lambda\ )M_n=n a M_{n-1},\qquad
 B_{n-1}=\lambda M_n/n,\qquad 1\le n\le5.                     \tag{2}
\]
In particular \(M_1\) or \(M_2\) is nonzero by
the first reverse veto. The actual advancing polynomial
\(U(X)=U_0+U_1 X+U_2 X^2\) satisfies
\[
           \sum_{j=0}^2 U_j B_{n+j}=\frac{B_{n+1}}{n+1},
                         \qquad n=0,1,2,3.                  \tag{3}
\]
At \(n=3\) this determines the unmarked numerical
\(B_5\) when \(U_2\ne0\); no order cost five on \(v_1\)
is asserted.

First suppose \(a\ne0\) and
\(\lambda\notin\{1,2,3,4,5\}\).
Equation (2) makes \(M_0,\ldots,M_5\) all nonzero
and gives
\(B_{n+1}/B_n=(n+1)a/(n+2-\lambda)\) for \(n=0,1,2,3\).
For \(n=0,1,2\), (3) becomes
\[
 U_0(n+2-\lambda)(n+3-\lambda)
 +aU_1(n+1)(n+3-\lambda)
 +a^2U_2(n+1)(n+2)=a(n+3-\lambda).
\]
This is a quadratic polynomial identity in \(n\).
At \(n=\lambda-3\) it gives
\(a^2U_2(\lambda-2)(\lambda-1)=0\).
The remaining affine comparison gives
\(U(X)=(a-X)/(1-\lambda)\). But \(U(y_1)=0\)
would force a repeat \(y_1=y_0\) among the seven
distinct actual active rows.

If \(a\ne0\) and \(\lambda=3,4,5\), (2) at its
singular index and backward substitution give
\(M_1=M_2=0\), forbidden. At \(\lambda=1\) it gives
\(B_n=B_0 a^n\), \(0\le n\le4\), \(B_0\ne0\).
Then (3) at \(n=0,1\) gives both \(U(a)=a\)
and \(U(a)=a/2\), impossible.

At \(a\ne0,\lambda=2\), we instead have \(B_0=0\)
and \(B_n=n a^{n-1} B_1\) for \(1\le n\le4\),
\(B_1\ne0\). Equation (3) at \(n=0,1\)
gives \(U(X)=X-a+U_2(X-a)^2\).
Since \(U(y_1)=0\) and \(y_1\ne a\), \(U_2\ne0\).
The \(n=3\) row of (3) therefore forces
\(B_5=5a^4 B_1\). Now take
\(C_n=bY^n v_2=B_{n+1}-y_1 B_n\),
so \(C_n=a^n B_1(1+n d)\) for \(0\le n\le4\)
with \(d=(a-y_1)/a\). The genuine \(Av_2=V(Y)v_2\)
primitive equations through \(n=2\) say
\[
      V(a)(1+n d)+d a V'(a)
                     =a\left(d+\frac{1}{n+1}\right),
                   \qquad n=0,1,2 .
\]
The left side is affine in \(n\), whereas the
right side has second difference \(a/3\ne0\).
This excludes \(\lambda=2\) at nonzero \(a\).

If \(a=0\), (2) and the nonzero \(M_1\) or \(M_2\)
force \(\lambda=1\) or \(2\).
For \(\lambda=1\), \(B_1,\ldots,B_4=0\), already
forbidden by the affine-product veto. For \(\lambda=2\),
\(B_1\ne0\) and \(B_0=B_2=B_3=B_4=0\).
Let \(D_n=bY^n v_3\). The two actual Newton
factors give \(D_1=y_1 y_2 B_1\ne0\) and \(D_2=0\).
The true \(bYAv_3=D_2/2\), together with
\(Av_3=k_3(Y-y_3I)v_3\), would then give
\(0=-k_3 y_3 D_1\), impossible: the three active
\(y_1,y_2,y_3\) are different from \(a=0\).
This completes all cases with active physical 13.

## 4. Physical 13 silent: the repeated-clock branch

Now \(v_0=e_{13}\) and \(a=y_0\ne0\).
The genuine primitive moments of this literal axis give
\(B_n=b_{13}a^{n+1}/(k_0(n+1))\), \(0\le n\le4\).
Here \(B_0\ne0\); ratios are those of the regular
quadratic comparison in §3 with parameter \(\lambda=0\).
The same polynomial comparison using (3) therefore
gives \(U(X)=a-X\). Its root \(y_1=a\) is **allowed**:
the silent row 13 and active row 14 can have equal
clocks. Consequently \(Av_1=-v_2\).

Scale both word letters by \(1/a\) and the numeric
moment row by \(1/B_0\). This rescales each Newton
factor by \(1/a\), preserves all paid homogeneous
word identities and degree bounds, and is not a new
tableau. Thus in the remaining scalar calculation
\(a=y_1=1,\ B_n=1/(n+1)\) for \(0\le n\le4\).
Write \(s=y_2\); one has \(s\ne1\) since **rows
14 and 15 are both active** with different clocks.
The \(v_2\) moments are
\[
 (C_0,C_1,C_2,C_3,C_4)=(-1/2,-1/6,-1/12,-1/20,z).
\]
For the actual \(V(X)=p+qX+rX^2\), the first two
primitive moments and the root \(V(s)=0\) give the
matrix system
\[
 \begin{pmatrix}-1/2&-1/6&-1/12\\-1/6&-1/12&-1/20\\1&s&s^2\end{pmatrix}
 \begin{pmatrix}p\\q\\r\end{pmatrix}
 =\begin{pmatrix}-1/6\\-1/24\\0\end{pmatrix}.
\]
Its determinant is \(\Delta/720\), where
\(\Delta=10s^2-8s+1\). The determinant replacing
the last column by the right side is \((s-1)/144\).
Thus \(\Delta=0\) is impossible with \(s\ne1\).
Cramer's rule gives
\[
 2\Delta(p,q,r)=(s(10s-7),\,7-10s^2,\,10(s-1)).
\]
The third true primitive \(pC_2+qC_3+rz=C_3/3\)
therefore gives, after multiplying by \(120\Delta\),
\((s-1)(600z+19)=0\). In particular \(z=-19/600\).

For \(v_3=(Y-sI)v_2\) put \(D_n=C_{n+1}-s C_n\),
\(0\le n\le3\). With \(u=k_3,\ w=k_3 y_3\), the
genuinely extended \(v_3\) word budget in §1 gives
\[
                  u D_{n+1}-wD_n=D_{n+1}/(n+1),
                           \qquad n=0,1,2.
\]
But the augmented matrix with rows
\((D_{n+1},-D_n,D_{n+1}/(n+1))\) has determinant
\(\Delta/648000\ne0\). This contradicts the true
linear equations. There is no division by \(s\)
or \(y_3\), and no distinctness imposed on the
silent clock and earlier actual rows.

This finishes the full cyclic (not unrestricted
width-nineteen) conclusion. Run
\(\texttt{python3 replay.py}\) (SymPy) for the regular,
singular and literal-silent scalar identities.
[FullQuinticTail.lean](FullQuinticTail.lean) checks the
exact integer determinant coefficients and budgets
using stock Lean. The actual tableau and physical-order
argument is written, not a native ERK lower theorem.
