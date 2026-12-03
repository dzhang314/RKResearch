# The ordinary literal offseed exit survives a one-clock weight shift

Let an original strictly explicit 25-stage Runge–Kutta tableau
have ordinary rooted order sixteen over a field of characteristic
zero or \(103\). The grades are rooted sizes minus one. Use its
actual \(F_j,E_j,\ c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\),
\(s=Nb-yb\) and clock mark \(Y\). Assume \(f_8=9\);
the original physical terminal \(t\) has \(b_t\ne0,\ y_t=0\)
and its literal axis \(e_t\in E_8\).
Suppose \(s\) has one clock \(a\), and set \(b^\sharp=b+\lambda s\),
\(d^\sharp=2N(Yb^\sharp)-Y^2b^\sharp\), for a scalar \(\lambda\).
Assume the following **actual** conditions:
\[
 \begin{gathered}
 E_8^\perp=D_6^\sharp+Ks,\qquad
 D_6^\sharp=d^\sharp K[Y]_{\le5}(y),\qquad
 d^\sharp\in E_{13}^\perp,\qquad
 |\{y_i:d^\sharp_i\ne0\}|\ge7;\\
 r_k^\sharp=(k+1)N(y^k b^\sharp)-y^{k+1}b^\sharp
                          \in D_6^\sharp \quad(1\le k\le6),\\
 N\bigl(d^\sharp M(y)\bigr)\in D_6^\sharp
                          \quad(\deg M\le4).
 \end{gathered}
\]
There must also be a nonorigin nonterminal original row \(g\)
with \(s_g\ne0,\ d^\sharp_g=y_g b^\sharp_g=0\).
Under these hypotheses the tableau is impossible.
The argument does not assume a full order-sixteen method for
\(b^\sharp\), or a vanishing extra \(s\)-read on all shifted
live offseed sites.

## 1. Exact replacement of the weighted inputs

Use the [literal offseed argument with a nonzero extra blind read](../erk16-width25-eighth-nine-zero-clock-first-seed-literal-exit/README.md)
as the physical dimension and scalar proof, with the following
checks replacing all its uses of the weight row and quadratic
seed. Here \(S=\{i:d^\sharp_i\ne0\}\),
\(J=\{i\notin S:y_i b^\sharp_i\ne0\}\), and the compensated
carrier uses \(b^\sharp\), not \(b\).

* The pure/numerical flags and the clock do not change. The
  genuine original terminal premise pays the literal double
  jump and both original single clock spans. Also
  \(s_t=0\) by \(e_t\in E_8\) and \(s\in E_8^\perp\), so
  \(b^\sharp_t=b_t\ne0\), and \(d^\sharp_t=0\) by strictness
  and \(y_t=0\). The ordinary original pure test against \(e_t\)
  still gives \(F_7|_t=0\). There is no need to make this test
  with the shifted weight.
* For \(w\in F_5\), the two weighted products
  \(yb^\sharp w,\ y^2b^\sharp w\) are in \(E_8^\perp\).
  Their original \(b\)-parts are paid at sizes \(5+8+2\)
  and \(5+8+3\). Their change when pairing \(v\in E_8\)
  is a multiple of \(s^\top(w\odot v)\), which is zero:
  \(s\) has the single clock and kills \(E_{14}\), and the
  product has grade at most thirteen. The product
  \(d^\sharp w\in E_8^\perp\) follows from
  \(d^\sharp\in E_{13}^\perp\). All three products vanish
  at \(g\); since \(s_g\ne0\), they actually belong to
  \(D_6^\sharp\). This does not require \(s|_J=0\).
  It earns the same pairs of degrees \((5,4)\) and
  genuine zero \(F_7\)-reads on \(J\).
* All pure mass conditions on \(F_5,F_6,F_7\) are unchanged,
  since \(s\) kills \(E_{14}\). The compensated carrier is
  still invariant because every live site in its support has
  reflected clock zero. Its actual intersection with
  \(E_8\) has codimension one within it: \(D_6^\sharp\)
  vanishes there, and \(s(e_g-(b^\sharp_g/b^\sharp_t)e_t)=s_g\ne0\).
  On any column in \(E_8\), the ordinary scalar probes with
  \(b^\sharp\) equal those with \(b\), because
  \(s^\top(P(y)v)=P(a)s^\top v=0\) for \(v\in E_8\).
  Thus the same anchored Cauchy argument gives zero scalar
  model on the intersection. This supplies the same exact
  common image for the four-receiver zero-fit exclusion.
* The stopped primitive calculation on \(J\) uses
  \(N(b^\sharp D(y))-b^\sharp(JD)(y)\) only for
  \(D=YRQ\) of degree at most six. Each such polynomial has
  zero constant, so the displayed \(r_k^\sharp\) hypotheses
  put the discrepancy in \(D_6^\sharp\), not merely
  \(E_8^\perp\). The actual transpose \(N(d^\sharp RP)\)
  lies in the same band by hypothesis. Hence both errors
  vanish at \(J\), even if \(s\) does not. All the scalar
  moments are unchanged by the shift since \(s\) has one
  clock and zero pool; the separate signed \(d^\sharp\)
  moments are paid by \(d^\sharp\in E_{13}^\perp\).
  This earns the exact cubic and weak-four tests for rank
  two, the at-least-five true contrast labels, and all the
  later saturated/eight-pool reverse stops.

The pure fifth fit kernel has rank three and lies in the
same compensated carrier and in \(\ker s\). As in the
reflected-zero extra proof, \(h\ge4,\ m\ge14,\ m+h\le19\)
for \(m=|S|\). The saturated case \(m+h=19\) has five
physical contrasts with a true seed or contrast origin;
its reverse-only scalar argument applies without change.

At \(m=14,h=4\) the seven zero signed \(d^\sharp\)-pools
again give the rank-eight \(W=F_7+YF_7\) and
\(W\) seed kernel of rank at most three. The original
offseed hyperplane is now \(\ker(s|_{S^c})\).
A difference of two \(J\)-reads, or one \(J\)-read
and the physical origin read (zero on offseed
columns if the origin is seed), cannot be a nonzero
multiple of \(s|_{S^c}\): it vanishes at \(g\), which
is in neither \(J\) nor the origin. Thus the same
scalar-model argument earns distinct physical \(J\)-labels
and rules out any nonorigin \(J\)-site of reflected
clock one. This argument replaces any use of \(s|_J=0\).

Consequently there are at least five active seed labels
and at most two nonzero seed-only \(yb^\sharp\)-pools.
Exactly the same physical count forces eight pools
with five or six contrasts; the unchanged stopped
laws and ordinary scalar moments give the same
characteristic-zero/103 arithmetic in Section 3 of
the pinned reflected-zero proof. There is no additional
forward-port or nine-pool assumption. This completes
the shifted literal transfer.
