# The doubled clock must be a proper fixed failure on the entire late-surplus four/three chart

**Theorem.** In a real nineteen-stage ordinary ERK12 tableau on the
aligned late-surplus full-spread \((f_5,f_6)=(5,7)\) chart with one
adjoint clock escape and head lengths \((r,q)=(4,3)\), the physical
reflected doubled clock \(2t\) is one of the **two proper fixed
failures**. No assumptions on the original 6,7 abscissae, the
secondary adjoint's clock, its stationarity, the early cubic
amplitude or signs of tableau coefficients are imposed.

The [distinct-clock proof](../erk12-nineteen-late-surplus-four-three-regular-distinct-exclusion/README.md)
and [coincident-pair classification](../erk12-nineteen-late-surplus-four-three-regular-coincident-pairs/README.md)
reduce any *regular* double to two physical pairs of equal low-order
profiles on the same abscissa. There are consecutive genuine
pure-six-zero stages 10 and 11. The
[two-honest-stage proof](../erk12-nineteen-late-surplus-four-three-consecutive-honest-late-peer/README.md)
excludes physical 8 and 9 as the remaining early nonmodel peer.
We now exclude **3, 6 and 7**, including every real value of its
amplitude. Consequently the old 57 labeled fifth-score entries
reduce to the 32 exceptional entries (including both fifth roots
where applicable, before interchanging the two intervening labels).
These are not methods; the exceptional-double case and the
unrestricted width-nineteen problem remain open.

## One unused harmonic root encodes the first honest primitive

Retain the physical reflected half \(t\) and the cubic \(\pi\) from
the exact inlet census; write \(\beta=1-2t,\ s=c_3,\ x=c/s\),
\(\rho(X)=\pi(1-X)\), \(D=\beta/s\),
\(P(X)=\rho(sX)/w_3\), \(H(X)=X^2(2-X)\). As in the previous
proof, \(\mathbf V=\mathbf w/w_3\),
\(\mathbf W=(A/s)((\mathbf x-\mathbf1)\mathbf V)\).
Of the three physical stages \(3,6,7\), two are now cubic model
and harmonic at two distinct normalized abscissae \(a,b\);
the third, \(k\), is **nonmodel but still harmonic** at \(D\):
\[
      V_k=H(D)\ne P(D),\qquad W_k=H(D)h(D),\qquad
                h(X)=-X+4/3+1/[3(X-2)] .
\]
For \(k=3\) this says \(D=1,\ V_3=1,\ W_3=0\). For 6 or 7
it is the actual distinct-6/7 identity, independent of their
physical order. One member of the 4,5 pair is scored model
(the entire nondirty accessory vanishes there); the other need
not be 4. We cannot assume \(P(2)\ne-4\) now.

Let \(L\) interpolate \(h(a),h(b)\) and
\(L(2)=-(4+P(2))/(3P(2))\); then
\(\mathbf u_0=\mathbf W-\mathbf V L(\mathbf x)\in U\cap F_5\).
The local vanishing arguments are those of the cited primitive
proof: the genuine \(U\) is nonzero on the nondirty \(2,D\) fibres
only, and the model 4/5 member has zero \(U\)-read, also if 2
represents a fixed failure. Define \(\ell\) by
\[
 \ell(0)=0,\quad \ell(2)=-4/(3P(2)),\quad
 \ell(D)=\frac{H(D)(h(D)-L(D))}{P(D)-H(D)} .                      \tag{1}
\]
At 4,5 this one formula covers **both** possibilities: if 5
is model, the ratio at 4 reduces to \(4L(2)/(P(2)+4)\). If 4
is model, \(P(2)=-4,\ L(2)=0,\ W_5=-(4+V_5)/3\), and the
ratio at 5 is \(1/3=-4/(3P(2))\). The scored model has \(P(2)\ne0\).

The genuine input \((P(\mathbf x)-\mathbf V)\ell(\mathbf x)
-\mathbf u_0+\eta\mathbf d_f\) vanishes on physical 1--9 (choose
\(\eta\) at dirty row 2). In addition to the checked rows above,
8 and 9 are model, nondirty, and off the two accessory fibres.
Let \(e=\epsilon/s,\ e'=\epsilon'/s\) be the two honest abscissae
in physical order; \(\epsilon,\epsilon'\) are the two original
forward proper failure values. Put \(J_j=\int_0^e X^jP(X)\,dX\).
Honesty at 10 implies \(\int_0^e P\ell=0\), equivalently
\[
        2D(J_2-DJ_1)+3P(2)\ell(D)(J_2-2J_1)=0.                  \tag{2}
\]

Set \(G(X)=(X-a)(X-b)\), so \(\Delta=(P-H)/G\) has degree at
most one and is nonzero, since \(P(0)\ne0\). Let \(Z=[Z_1:Z_0]\)
be its zero in the real projective line, using infinity if
\(\Delta\) is constant. This is the unused harmonic root, **not**
a stage and not the invariant adjoint row. Write \(R=P'(2)/P(2)\),
\(K=1/(D-2)-1-R\). Polynomial interpolation in (1),(2) gives the
single homogeneous linear equation
\[
  2D(DZ_0-Z_1)(J_2-DJ_1)
    +H(D)\{(2Z_0-Z_1)K+Z_0\}(J_2-2J_1)=0 .                     \tag{3}
\]
To verify it, first use the affine interpolant of \(h\) at \(a,b\):
\(-X+4/3+[1-G(X)/G(2)]/[3(X-2)]\). To obtain \(L\), add \(cG\)
with \(3c=[1-4/P(2)+G'(2)/G(2)]/G(2)\), as fixed by \(L(2)\).
Since \(G'(2)/G(2)=(P'(2)+4)/P(2)-\Delta'(2)/\Delta(2)\),
\[
 3P(2)\ell(D)
 =H(D)\frac{\Delta(2)}{\Delta(D)}
             \left(K+\frac{\Delta'(2)}{\Delta(2)}\right).
\]
This gives (3) also for a constant \(\Delta\), without assuming a
limiting tableau. All divisions here use \(D\ne0,2\),
\(D\notin\{a,b\}\), and \((P-H)(2)(P-H)(D)\ne0\).

## Recovering the three early locations exhaustively

**Physical 3.** Now \(s=\beta\) is fixed but \(w_3\) is not.
Use \(Q(X)=\rho(sX)\) and replace \(J_j\) by \(\int_0^e X^jQ(X)\,dX\),
which scales (3) homogeneously. Put \(q=Q(2), q'=Q'(2)\). At
\(D=1\), (3) becomes \(A Z_0+B Z_1=0\), where
\[
 A=q(J_2-4J_1)+2q'(J_2-2J_1),\qquad
 B=2qJ_1-q'(J_2-2J_1).
\]
There are 25 labeled regular reverse choices and two choices of
which failure is tenth. In all 50, \(B\ne0\): infinity is impossible
and \(z=-A/B\) is forced. Then \(w_3=Q(z)/H(z)\), with both numerator
and denominator certified nonzero. Divide \(P-H\) by \(X-z\) and
require two distinct real roots. Exactly 23 of the 50 endpoint
choices retain such a pair \(a,b\).

**Physical 6 or 7.** Here \(w_3=\rho(s)\), \(a=1\), and \(s\) is
not prescribed. Remarkably it satisfies just one octic. Write
\(\rho(X)=r_3X^3+r_2X^2+r_1X+r_0\), \(p=2s\), and
\[
 \begin{gathered}
  m=\int_0^\epsilon X\rho(X)\,dX,\qquad
  n=\int_0^\epsilon X^2\rho(X)\,dX,\qquad
  A=r_3s^3+\rho(s),\quad B=r_3s^3+r_2s^2-\rho(s),\\
  L_*=n(p-\beta),\qquad
  U_*=(2pm-n)\rho(p)-p(n-pm)\rho'(p),\qquad
  V_*=\bigl(\beta U_*+L_*\rho(p)\bigr)/2 .
 \end{gathered}
\]
These scalar expressions are not the invariant pure space or
its accessory vector. In (3) substitute \(D=\beta/s\),
\(J_1=m/(s^2\rho(s)),\ J_2=n/(s^3\rho(s))\); clearing the
nonzero factors \(s,p-\beta,\rho(s),\rho(p)\) gives
\(V_* Z_1=\beta U_* Z_0\).
The residual harmonic quadratic \((P-H)/(X-1)\) gives
\(A Z_1^2+B Z_1Z_0-r_0 Z_0^2=0\), including the
degree-drop point at infinity. Thus necessarily
\[
         V_*^2-L_*(4A+B)V_*+A L_*^2\rho(p)=0 .                   \tag{4}
\]
Indeed substitute \(\beta U_*=2V_*-L_*\rho(p)\) and use
\(4A+2B-r_0=\rho(p)\); divide only by \(\rho(p)\ne0\).
At infinity \(A=V_*=0\), so (4) remains necessary there.
It is also necessary if both homogeneous linear coefficients vanish.

On each of the 50 choices (4) has degree exactly eight, and its
334 labeled real roots in total are isolated **over the whole real
line**. At every such root \(A,V_*,s,\rho(s),\rho(2s)\ne0\);
there is therefore no exceptional reconstruction. The normalized
unused root is \(z=\beta U_*/V_*\) and the physical model-harmonic
peer has normalized abscissa \(b=-B/A-z\). This step neither
assumes all roots lie in the numerical stage interval nor chooses
one half of a quadratic arbitrarily.

## Recover model stages 8,9 without assuming their taps

Use the actual path polynomials \(W_0,W_1\) and moments \(M_0,M_1,M_2\)
at \(e\) from the [preceding paper](../erk12-nineteen-late-surplus-four-three-consecutive-honest-late-peer/README.md).
Define
\[
 E(X)\coloneqq
 \frac{W_0(X)+(W_1(X)-L(X))P(X)}{(X-2)G(X)} .
\]
The numerator has degree at most five. It vanishes at \(a,b\)
by the harmonic identity \(W_0+W_1H=Hh\), and at 2 by \(L(2)\);
so \(E\) is a polynomial of degree at most two. All actual driving
inputs through stage 7 vanish, including the nonmodel \(k\) since
it is harmonic. The model row 8 thus gives \(E(x_8)=0\), its
abscissa being distinct from \(2,a,b\).

At 9 the true extra term is \(5(A_0)_{98}g_8/4\), with
\(g_i=(x_i-2)(V_i-H(x_i))\) on a nondirty row. The two direct and
one two-tap moment at 10 give
\[
 (A_0)_{10,9}g_9=(M_1-x_8M_0)/(x_9-x_8),\qquad
 (A_0)_{10,9}(A_0)_{98}g_8=M_2 .
\]
The known \(M_2\ne0\) forces both taps and \(g_8\) to be nonzero.
Substitute these into the model equation at 9 and cancel only
\((x_9-2)G(x_9)(x_9-x_8)\), all nonzero. The result is the
**linear** equation at \(y=x_9\)
\[
       (M_1-x_8M_0)\,\frac{E(y)}{y-x_8}
                    +\frac54 M_2\Delta(y)=0 .                     \tag{5}
\]
No division by \(g_9\) or \(M_1-x_8M_0\) occurs. The checker
separates the leading coefficient of every true candidate quadratic
and (5) from zero and exhausts the real \(x_8\)'s. It also verifies
all root and input guards used in the final calculation.

## The second honest row rejects every candidate

Apply the same two-input determinant as in the previous paper,
now with the five *model* nodes \(2,a,b,x_8,x_9\). More explicitly,
put \(N(X)=(X-2)G(X)(X-x_8)(X-x_9)\). In addition to (1), take
the quadratic \(m_0\) with
\[
  m_0(0)=-N(0)/P(0),\qquad m_0(2)=0,\qquad
  m_0(D)=-N(D)/(P(D)-H(D)).
\]
The input \(N(\mathbf x)+(P(\mathbf x)-\mathbf V)m_0(\mathbf x)
+\eta_2\mathbf d_f\) vanishes through 9 (both same-clock 4,5 reads
vanish regardless of which is nonmodel). Its model is
\(f_2=N+Pm_0\); the first input has model \(f_1=P\ell\).
At the two consecutive honest rows they require, with
\(If(z)=\int_0^z f(X)\,dX\),
\[
                 If_1(e') f_2(e)-If_2(e') f_1(e)=0 .
\]
This is simply elimination of the one actual tap
\((A_0)_{11,10}\); all pure discrepancies vanish on the honest
rows at the grades used. The replay proves:

| Earlier peer | Real eighth-row configurations | Negative determinants | Positive determinants |
| --- | ---: | ---: | ---: |
| 3 | 44 | 21 | 23 |
| 6 or 7 (same necessary equations) | 624 | 288 | 336 |

The replay imports the verified interval primitives. All arithmetic
uses outward 220-bit dyadic rational enclosures; the octic half
clocks are isolated by recursively exhausting all derivative roots,
certifying the sign over each entire critical interval, and
bisecting monotone sign-changing intervals within a Cauchy bound.
Unseparated coefficients, repeated or unresolved roots, ambiguous
divisions, and signs containing zero cause failure rather than
silent omission. The output counts are counts of necessary *clock
configurations*, not methods. This completes the exclusion of
every regular doubled clock.
