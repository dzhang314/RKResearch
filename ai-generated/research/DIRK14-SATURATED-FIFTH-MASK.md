# At t = 18 a saturated fifth space separates the moving column from the cubic mask

In the real width-20 terminal-one \(C(2)\) chart of the
[local-cubic proof](DIRK14-LAST-WEIGHTED-LOCAL-CUBIC.md), use its
eighteen-row prefix, and suppose the forward invariant core has dimension \(z=1\). Then
\[
               \dim F_5=4\quad\Longrightarrow\quad h\odot H=0
               \quad\text{on the prefix}.
\]
This concerns physical rows, not disjoint numerical clocks. It does
not exclude the width-20 case. The point is that genuine fifth-grade
columns supply *three* ninth-grade products with the fourth column;
the only possible extra direction beyond the clock band is already
occupied by the overlap itself.

## The flags and the hypothetical overlap

Use §§1 and 5 of the local-cubic proof. Write \(U=\mathbb R T\).
Indeed, \(h\ne0\) is supported at the first proper clock \(\tau\)
and its square is in \(F_6\), hence in \(U\): the moving multiplier
of degree at most three vanishes at the other at least seven active
labels. Thus \(h\) is a nonzero multiple of the indicator \(T\) of
its support. We have
\[
 \begin{gathered}
 F_4\subset U+H\mathcal P_1,\quad \dim F_4=2,\qquad
 F_j=U+H\mathcal P_{j-3}\quad (j=5,6,7),\\
 M_6=\operatorname{Ann} E_7=V+q\mathcal P_{4-k},\qquad
 0\le k=\dim V\le2,\\
 G(c)=\alpha T+HS(c),\quad \deg S\le4,\qquad
 m=\#\{c_i:H_i\ne0\}\ge10-k .
 \end{gathered}
\]
The equality at grade five uses saturation. Products denote entrywise
multiplication and polynomials act by \(C=\operatorname{diag}(c)\).
The choices \(H,q\) are orthogonal to their respective cores on
each clock block.

Suppose \(f=TH\ne0\). Then \(H\) varies on the mask by orthogonality.
Consequently \(S(\tau)=0\), and \(\alpha=G(\tau)\). For a noncore
fourth column \(HL\), its product with \(T\) is localized in \(F_7\),
and hence belongs to \(U\), by the same degree argument as for the
square. Therefore \(L(\tau)=0\); after scaling,
\[
                  v=(C-\tau I)H\in F_4,\qquad f\in F_8 .
\]

## The overlap spends the only extra direction

Put \(W_j=\sum_{a=0}^{j-7} C^a E_7\). For \(7\le j\le12-k\),
\[
 W_j=\mathcal P_6(c)\oplus U\oplus H\mathcal P_{j-3},\qquad
 \operatorname{Ann} W_j=V\oplus q\mathcal P_{11-k-j},\qquad
 \dim W_j=j+6,
\]
with negative polynomial caps zero. Indeed, the first spanning
statement follows by reducing the seventh scalar power via \(G\).
The annihilator starts with \(M_6\). Intersecting with its inverse
clock shift lowers the moving cap by one at each step: compare the
multipliers on the at least \(6-k\) labels of \(q\), using its local
orthogonality to \(V\). Fewer labels would make \(M_6\) invariant.
The dimensions now prove directness. All nonscalar terms displayed
in \(W_j\) are true pures through grade \(j\).

We claim \(f\notin W_j\) for \(j=8,9,10\). When \(W_{j+1}\) still
has the displayed direct form, write a putative representation as
\(f=p(c)+u+H R(c)\). The pure test by \(w=(I-C)b\) gives
\(\int_0^1(1-x)p(x)\,dx=0\). Multiplication by \(C-\tau I\) kills
\(f\); comparing scalar parts in \(W_{j+1}\) gives
\((x-\tau)p\equiv0\pmod G\). A nonzero \(p\) must be proportional
to \(G/(x-\tau)\) at a root \(\tau\) of \(G\). Its weighted integral
is nonzero by the positive Lobatto rule on those roots and 1:
the only contributing node is \(\tau\), a simple root different from 1.
Thus \(p=0\), and directness now gives \((x-\tau)R=0\), leaving
\(f\in U\), impossible.

In particular, \(E_8=W_8\oplus\mathbb R f\) and
\(E_9=W_9\oplus\mathbb R f\), since \(\dim M_3\ge1\) and strict
reverse growth through \(M_6\) give \(r_j\le j+7\) for \(8\le j\le10\).
The sole remaining claim, \(j=10,k=2\), follows too. Otherwise
\(E_9=W_{10}=\operatorname{Ann}V\) by dimension, hence \(M_4=V\).
The two-detector argument of the local-cubic proof (§4) then forces
\(\dim M_5\ge4\), contradicting \(r_8=15\).
We thus also have \(E_{10}=W_{10}\oplus\mathbb R f\).

## Three products recover a quartic

For \(i=0,1,2\), the genuine ninth-grade pure products have unique
decompositions
\[
       v H c^i=p_i(c)+u_i+H R_i(c)+\gamma_i f,
       \qquad \deg p_i,\deg R_i\le6,\quad u_i\in U .
\]
The origin and weighted tests give \(p_i(0)=0\) and
\(\int_0^1 (1-x)p_i(x)x^a\,dx=0\) for \(0\le a\le3\).
Compare successive decompositions in \(E_{10}\), using
\(Cf=\tau f\). We get \(p_{i+1}\equiv xp_i\pmod G\), so
\(p_0\) is orthogonal to \(\mathcal P_5\) under \((1-x)\,dx\):
the reductions by \(G\) contribute zero since \(G\) itself kills
that space. Testing by \(p_0/x\) gives \(p_0=0\), hence all
three scalar parts vanish. Now \(R_{i+1}=xR_i\) identically by
the direct form in grade ten. Thus \(R=R_0\) has degree at most four.

At every active label off \(\tau\) we have \(v=R(c)\), so \(R\ne0\).
Writing \(S=(x-\tau)S_0\), the polynomial
\[
                         G-S_0 R
\]
has degree at most seven and at least \(m-1\) roots. For
\(k\le1\) this forces the identity. For \(k=2\) use also that
\(f\notin W_{10}=\operatorname{Ann}V\), the full clock closure
whose local trace is \(1,T,H\). Thus \(H\) varies on the unmasked
rows at \(\tau\): if constant there with value \(d\), the local
formula \(TH=H-d(1-T)\) would put \(f\) in that trace (and if
there are no unmasked rows, \(TH=H\) there). At any such row
with \(H\ne0\), the equations for \(G\) and \(vH\) give
\(G(\tau)=R(\tau)=0\). This supplies the eighth root.

So \(R\) is a quartic divisor of \(G\) up to scale. The true
grade-four contrast
\[
                    R(c)-v-R(\tau)T
\]
vanishes on every nonclean row: on an unmasked active row at
\(\tau\) the same product equation always forces \(R(\tau)=0\).
It reads its model on every clean row. Some nonzero clean clock
sees this contrast: otherwise its clock multiple vanishes, but testing
that multiple by \(wR(c)\) gives \(\int_0^1 x(1-x)R(x)^2\,dx>0\)
at weighted grade at most nine. This contradicts the
first-clean test of §2 of the local-cubic proof. That test uses only
the clean clocks, the origin, vanishing of the grade-seven pures there,
and the paid weighted primitive moment; it does not require a nonlocal
cubic. In the quartic case only the primitive of \(xR\) at the first
nonzero clean pivot is used.

This is a written deduction using the earlier fixed first-clean
test, not a new Lean certificate.
