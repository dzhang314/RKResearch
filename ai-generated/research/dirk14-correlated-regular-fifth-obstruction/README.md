# The regular diffuse-first flag cannot have five distinct live heights

This is a scoped chronological result for the scalar and marked
degrees in the
[correlated four-copy chart](../dirk14-minus-five-thirds-correlated-restore/README.md).
It does **not** assume that the first two rows are diagonal.
In particular a genuinely independent non-diagonal second height
cannot advance a regular live branch to five separated rows.
No unrestricted width-20 lower bound is claimed.

Precisely, use an actual causal normalized reverse matrix and
the real low reads
\[
 A_*\! X^j=JX^j+hT_j,\quad T_0=0,\ T_1=1,\ \deg T_j\le j-1
    \quad(1\le j\le4),\qquad
 A_*\!(X^j h)=hR_j,\quad \deg R_j\le j+1\quad(0\le j\le2).
\]
Here \(J\) is the polynomial primitive vanishing at zero.
Suppose the first five numerical clocks are distinct and their
five actual heights are nonzero. Let \(H\in P_2\) interpolate
the first three heights, \(M\) be their monic hull, and
\(V_0=R_0-\mathcal T H\), where \(\mathcal T(X^j)=T_j\).
The regularity assumption is that the constant
\[
                         B_0=(JH-HV_0)/M
\]
is nonzero. The divisibility itself follows from the literal
first three reads. The conclusion is that no such fifth row
exists. The first three sites may include the origin.

## 1. The actual fourth must have zero self and a linear clock formula

Define \(U=R_1-\mathcal T(XH)-X V_0\) and
\(W=J(XH)-X JH=-J^2H\). On the first three donors,
\(W=HU\) by the true marked equations.
Also \(JM+H\mathcal T M=0\) there, since \(M\) vanishes
on all three donor columns. Thus
\[
             W-HU=M B_1,\qquad JM+H\mathcal T M=M C_1,
\]
where \(B_1,C_1\in P_1\).
At a separated proposed fourth \(D\), put
\(\eta=(h_D-H(D))/M(D)\) and let \(d\) be its self tap.
The actual scalar hull and two marked equations give
\[
   d=C_1+\eta\mathcal T M,\qquad
   (V_0-d)\eta=B_0,\qquad \eta U=B_1
                       \quad\text{at }D.                   \tag{1}
\]
For example, the two literal marked inputs minus their
representatives \(H,XH\) are zero on the first three donors.
Subtracting the first mark multiplied by \(D\) from the
second therefore cancels the self tap and yields the third
identity in (1).

Let \(\lambda=1+V_0'\). Differentiating and using the
origin constants gives
\(\lambda J^2 H=V_0 JH+B_0 JM\).
The identities above, and three distinct live heights, give
as polynomials
\[
       B_0\mathcal T M=V_0^2+\lambda U,\qquad
       -\lambda B_1=B_0(V_0+C_1).
\]
Substitute these into \(B_0 d\) from (1):
\[
       B_0 d= V_0(\eta V_0-B_0)-\lambda(B_1-\eta U)
             =d\,\eta V_0 .
\]
So \(d^2\eta=0\). In the regular case \(\eta\ne0\), hence
\(d=0\), \(V_0(D)\ne0\), and \(\eta=B_0/V_0(D)\).
A live fourth has \(D\ne0\) even if the origin is not among
the earlier sites: \(h_D=JH(D)/V_0(D)\) gives zero at \(D=0\).

Write \(H=aX^2+bX+c\), \(V_0=w+\ell X\).
The exact polynomial replay below gives the unique nonzero
fourth clock
\[
                          D=\frac{2bc}{b^2-8ac}.             \tag{2}
\]
All guards needed for this formula follow from an actual
regular fourth. In detail, \(B_0\ne0\) forces \(a\ne0\) by
degree; \(c\ne0\) because if an earlier stage is at zero its
height is live, and otherwise the constant term of
\(JH-HV_0=B_0 M\) is live. Thus \(a,c\) are live.
The factor \(3b^2-16ac\) cannot vanish: when \(b\ne0\),
its zero makes \(-4c/b\) a common root of \(H,JH\), hence
of \(H,M\), impossible by the earlier live heights. If
\(b=0\), the same factor is already live. The exact fourth
gate \(V_0 B_1-B_0 U\) is a live constant times
\(X((b^2-8ac)X-2bc)\). Were \(b=0\) or \(b^2-8ac=0\),
it could have no nonzero fourth. Formula (2) therefore
uses only earned divisions. Finally \(b^2-6ac\ne0\) because
\(JH(D)\) is a live multiple of this factor and
\(h_D=JH(D)/V_0(D)\ne0\).

## 2. Universal fifth determinant without a fifth divisor

Set \(H_3=H+\eta M\) and \(N=(X-D)M\).
These are the actual four-height interpolant and four-clock
hull. The actual \(T_4,R_2\) are uniquely determined from
the four paid rows by their degree bounds. At a prospective
fifth, combine the marked reads on \(h,Xh,X^2h\) with
the scalar representatives \(H_3,XH_3\), and the remainder
of \(X^2H_3\) mod \(N\). If
\(X^2H_3=r+q N\), the scalar hull equation removes the
extra self contribution \(qN\) in the last representative.
The two resulting exact linear balances are
\[
                  U_1 h=W_1,\qquad U_2 h=W_2,
\]
with
\[
 \begin{array}{ll}
 V_{\!0}^{\rm new}=R_0-\mathcal T H_3,&
 U_1=R_1-\mathcal T(XH_3)-X V_{\!0}^{\rm new},\\
 W_1=J(XH_3)-XJH_3,&
 U_2=R_2-\mathcal T r-X^2 V_{\!0}^{\rm new}-q\mathcal T N,\\
 W_2=Jr-X^2JH_3+q JN.&
 \end{array}
\]
A necessary determinant test is \(W_1 U_2-W_2 U_1=0\).
This implication never divides by either \(U_i\).

Let \(K\) be the polynomial in \(P_3\) interpolating
\(-J^2 M/H_3\) on the true four clocks. On all four actual
rows the inputs \(M,XM\) have zero output: they vanish at
the first three donors, and the fourth self tap is zero.
Consequently \(K=X\mathcal T M-\mathcal T(XM)\), by its
values and degree. Thus \(U_1=U+\eta K\) and
\(W_1=W-\eta J^2 M\). Put \(W_b=(X-D)W-2J W\).
Polynomial integration and
\(q=\eta(X+D)+a\) give
\[
              W_2=(X+D)W_1+W_b,\qquad
              U_2=(X+D)U_1+V ,
\]
where \(V\in P_3\) interpolates \(W_b/H_3\) on the four
actual clocks. To see the last assertion, the polynomial
expression is
\(V=R_2-\mathcal T(X^2H)-X^2 V_0-(X+D)U\).
On the first three rows it reads the actual old \(h=H\).
At the fourth it may also replace \(h\) by \(H\) in the
inputs, because the only difference is at the zero self
tap. This proves the evaluation identity there directly.
No selected fifth was used to define \(U_1,V\).

Consequently the necessary determinant is \(W_1 V-W_b U_1\).
Here is a compact exact calculation of it. Normalize
\(H=X^2+uX+v\), \(V_0=1+\ell X\).
This is simply height and clock scaling when \(w\ne0\).
Then \(M=(JH-HV_0)/B_0\) with \(B_0=1/3-\ell\), and the
polynomial \(U\) is \(W/H\) computed modulo \(M\); compute
\(K,V\) in the same way modulo \(N\).
These inverses are valid because the earlier and fourth
heights are live at the corresponding distinct hull roots.
In this normalization exact arithmetic in
\(\mathbb Q(u,v,\ell)[X]\) gives
\[
  W_1 V-W_b U_1 =
  \frac{(1/3-\ell)(u^2-8v)^3}
       {80(u^2-6v)(3u^2-16v)(2\ell uv+u^2-8v)}
                     \;X^2(X-D)^2 N.                       \tag{3}
\]
The unnormalized coefficient, obtained by homogeneity, is
\[
       \frac{\eta(b^2-8ac)^2}{80(b^2-6ac)(3b^2-16ac)}.
\]
It has no \(w\) divisor. The unnormalized expressions on
both sides are rational in \(a,b,c,w,\ell\), with only
the nonzero modular, height and column guards just proved.
Their equality for \(w\ne0\) is a polynomial identity
after clearing those denominators, so it also holds when
\(w=0\) wherever the original expressions are defined.
This proves (2) and (3) without losing an early origin branch.

The coefficient is strictly nonzero at every guarded actual
regular fourth. Therefore no separated, nonzero fifth exists,
even at a fifth pole.

## 3. A new origin cannot carry a live mark

If the first three sites already include zero, it is not a
separated fifth. Otherwise \(w\ne0\) follows from
\(-H(0)V_0(0)=B_0M(0)\), so the normalization above is valid.
At zero, \(W_1=W_b=0\). A live height would require both
\(U_1(0)=V(0)=0\). The exact code obtains their numerator
factors, after removing strictly live common factors:
\[
             4\ell(2u^2-11v)-(u^2-8v),\qquad 2u^2-11v.
\]
They cannot both vanish as \(u^2-8v\ne0\); hence a separated
origin must have height zero. Its scalar polynomial reads
through degree four would then force the entire literal row
zero by the five distinct donor columns. The scalar attachment
with all late heights live does not admit it.

A different issue is \(B_0=0\). In that case \(JH=HV_0\)
forces \(H\) to be a monomial of degree zero, one or two,
by differentiating and comparing the order at the origin
and then coefficients. While all subsequent clocks are
nonzero, the true \(h\) and \(Xh\) reads trap that monomial:
at the first departure only the current column is different,
and its self tap would have to be both \(X/(k+1)\)
and \(X/(k+2)\). In a full chart on nonzero late sites this
global trap contradicts \(b_L h\perp BP_7\) for the four-copy
hull \(B\), by testing \(B^2\) and the strict signed-integral
identity \(\int_0^1 X^k B^2>0\). Degenerate monomial entrances
that attempt to depart at an origin, non-live heights, or an
alternative dual flag are not excluded here.

## Replay

With SymPy installed:

    python3 -B replay.py
    sha256sum -c SHA256SUMS

This is a standalone exact rational-function replay, without
interval decisions or executable tableau dependencies.
