# No nineteen-stage tableau has the rigid off-clock four/three tail

**Theorem.** Consider the real nineteen-stage ordinary ERK12 aligned
late-surplus full-spread \((f_5,f_6)=(5,7)\) chart with one adjoint
clock escape and head lengths \((r,q)=(4,3)\), as in the
[rigid-tail theorem](../erk12-nineteen-late-surplus-four-three-rigid-two-failure-tail/README.md).
Let \(u,v\) be the two proper fixed failures in the reflected coordinate
\(1-c\), let \(t\) be the physical reflected half clock, and let
\(\alpha=1-c_{18}\) be the clock of the backward quadratic defect.
There is no such tableau with
\[
 c_6\ne c_7,\qquad \alpha\ne 2t,\qquad
                       \{u,v\}\cap\{\alpha,2t\}=\varnothing.       \tag{1}
\]
This excludes all five previously possible placements, not merely one
ordering of the two fixed clocks. It is a real branch exclusion, not
an unrestricted stage bound or a native Lean theorem.

The idea is to build one genuine input of grade at most five which is
zero on physical stages 1 through 9. Its primitive at the clean tenth
stage must therefore vanish. The preceding stages determine its scalar
polynomial, and at **neither** allowable tenth clock does its integral
vanish. Grade means rooted size minus one; all vector products are
coordinatewise.

## What can be seen in the first nine stages?

Let \(\pi\) be the monic cubic on the three interior Lobatto clocks
other than \(u,v\). Use the actual forward cubic head \(\mathbf w\)
scaled to make its square coefficient \(\pi(1-c)\), as in the
[live-square theorem](../erk12-nineteen-late-surplus-four-three-live-square/README.md).
Write
\[
 \begin{split}
 s&\coloneqq c_3,\qquad \beta\coloneqq1-2t,\qquad T\coloneqq-4\pi(t),\\
 \mathbf x&\coloneqq\mathbf c/s,\qquad A_0\coloneqq A/s,\qquad
 \mathbf V\coloneqq\mathbf w/w_3,\qquad
 P(X)\coloneqq\pi(1-sX)/w_3,\\
 D&\coloneqq\beta/s,\qquad v_D\coloneqq T/w_3,\qquad
 \mathbf W\coloneqq A_0((\mathbf x-\mathbf1)\mathbf V).
 \end{split}                                                       \tag{2}
\]
The rigid-tail theorem puts the fixed honest rows at physical 10
and 11 in either order. At the regular double \(1-c=2t\) there are
two nonmodel peers of amplitude \(T\) and a model peer of amplitude
\(\pi(2t)\ne T\). Exactly one nonmodel peer occurs before 10, at
\(k\in\{3,6,7,8,9\}\). Rows \(3,6,7,8,9\) have nonzero third-adjoint
read and, apart from \(k\), are all model rows:
\(V_i=P(x_i)\ne0\). Precisely one of 4 and 5 is a scored model row.
The forward clocks on \(3,4,6,7,8,9\) are pairwise distinct.
In particular \(D\ne2\), and \(V_k=v_D\ne P(D)\).

For clarity, the invariant pure room has no hidden contribution on the
model rows used below. The [actual first-six identities](../erk12-nineteen-nonneutral-four-three-first-six/README.md)
give
\[
 U=\langle\mathbf d_f,\mathbf u_*,C\mathbf u_*\rangle,\qquad
 F_5=\langle\mathbf d_f,\mathbf u_*\rangle+\mathbf V\mathcal P_2(\mathbf x),
 \qquad \mathbf d_f=A\mathbf c-\mathbf c^{\odot2}/2 .               \tag{3}
\]
Here \(\mathcal P_2\) consists of scalar polynomials of degree at most
two. The only dirty row (\((d_f)_i\ne0\)) before 10 is row 2: this
holds through 7 by the true prefix, and at 8,9 the nonzero cubic
amplitude precludes dirt. On nondirty rows the restriction of \(U\)
is clock invariant and of dimension at most two (the projection
kills \(\mathbf d_f\)). It is nonzero on \(x=2\) because \(\mathbf W\)
and \(\mathbf V\) are independent on 4,5. It is also nonzero on
\(x=D\): the genuine fixed marker, off its zeros and the literal
terminal, puts \(\pi(1-c)-w\) in the localized \(U\); the early
nonmodel value there is nonzero and \(2t\) is regular. These two
distinct abscissae exhaust the nondirty support of \(U\).

Furthermore \(\mathbf u_*\) vanishes at the **model member of 4,5**.
If the marker coefficient is nonzero there, compare its two nondirty
reads: the other member has a different amplitude, so the coefficient
of this one local accessory is nonzero, and the zero marker discrepancy
at the model member forces its accessory to be zero. The literal
terminal correction is absent on both rows, also if their numerical
clock is \(c=1\). A zero marker coefficient there can only be a proper
fixed failure (\(2s\ne0\)). By (1) its local adjoint invariant room
is zero, and its scored model member has nonzero ordinary weight
(the compensated weight equals the ordinary weight off \(\alpha\)).
Then \(\operatorname{diag}(\mathbf b)U\subset K\) gives the same
conclusion.

Set \(S=x_6,\ R=x_7,\ H(X)=X^2(2-X)\).
The [seventh-row calculation](../erk12-nineteen-nonneutral-four-three-seventh-row/README.md)
gives \(S,R\notin\{0,1,2\}\), \(S\ne R\), and
\[
 \begin{gathered}
 V_3=1,\quad V_4=-4,\quad V_5\ne-4,\quad
 V_6=H(S),\quad V_7=H(R),\\
 W_3=W_4=0,\qquad W_5=-(4+V_5)/3,\qquad
 W_i/V_i=h(x_i)\quad(i=6,7),\\
 h(X)\coloneqq -X+4/3+1/[3(X-2)].
 \end{gathered}                                                     \tag{4}
\]
The equality for row 7 uses the actual \(A_{76}=0\) when \(R\ne S\);
it does not exchange the physical order.

## The vanishing input

At three distinct model rows where \(U\) vanishes, interpolate the
quadratic \(L\) with values \(W_i/V_i\). Then
\(\mathbf u_0\coloneqq\mathbf W-\mathbf V L(\mathbf x)\) belongs
to \(F_5\cap U\): (3) provides such a polynomial, and the three
nonzero model evaluations make it unique. At the scored member of
4,5 its value gives
\[
                 L(2)=-(4+P(2))/(3P(2)).                           \tag{5}
\]
Indeed this is (4) if 5 is the model; if 4 is the model then
\(P(2)=-4\) and both sides are zero. In particular (5) can be used
*before* knowing which member is scored. After finitely restricting
\(s\) as below, the exact real replay shows \(P(2)\ne0,-4\) on
every candidate that has the required harmonic peers. Thus 5 is
the model member and 4 the nonmodel one in every remaining calculation.

Let \(\ell\) be the unique quadratic specified by
\[
 \ell(0)\coloneqq0,\qquad
 \ell(2)\coloneqq\frac{4L(2)}{P(2)+4},\qquad
 \ell(D)\coloneqq\frac{W_k-v_D L(D)}{P(D)-v_D}.                    \tag{6}
\]
Here \(D\ne0,2\) and all displayed denominators are nonzero. The
following is a genuine grade-at-most-five input with scalar model
\(P\ell\):
\[
 \mathbf z\coloneqq
 (P(\mathbf x)-\mathbf V)\ell(\mathbf x)-\mathbf u_0+\eta\mathbf d_f .
                                                                         \tag{7}
\]
It vanishes on all original stages through 9. At the origin use
\(\ell(0)=0\) and the zero pure reads. At row 2 choose \(\eta\) using
\((d_f)_2\ne0\). At nondirty abscissae different from \(2,D\) the
tableau is model and \(U\) is zero. At the scored member of 4,5
both discrepancies are zero; at 4 and \(k\) (6) cancels the two
remaining reads exactly. Concretely (7) consists of scalar bush
polynomials of degree at most five plus true pure columns of grade
at most five; its scalar primitive differs from its actual primitive
only by \(F_6\). Since 10 is pure-six-zero and \(A_0\) is strictly
lower triangular, it follows that
\[
            0=(A_0\mathbf z)_{10}=\int_0^e P(X)\ell(X)\,dX,
          \qquad e=x_{10}\in\{(1-u)/s,(1-v)/s\}.                   \tag{8}
\]
We now determine exactly the quantities needed to disprove (8).

## The five possible earlier locations

From the regular doubled-fibre computation,
\(t\pi'(2t)+\pi(2t)=0\), and the two subsequent distinct reverse
harmonic clocks exist. There are 25 labeled choices of \((\pi,t)\)
passing those necessities, by the
[real inlet census](../erk12-nineteen-late-surplus-four-three-real-inlet-census/README.md).
In particular \(0<2t<1\).

* **\(k=3\).** Here \(s=\beta,\ w_3=T,\ D=1,\ W_k=0\).
  Both \(S,R\) are distinct roots of \(P-H\). Use the model rows
  \(5,6,7\) for \(L\), at \(2,S,R\) with values \(L(2),h(S),h(R)\).
  There are 18 unordered harmonic pairs over all regular reverse choices.
* **\(k=6\) or \(7\).** Now \(w_3=\pi(1-s)\). One harmonic
  clock is \(D\) with amplitude \(v_D=H(D)\), so
  \[
                    T s^3=\beta^2(2s-\beta)\pi(1-s).
  \]
  The other is a root \(Y\) of \((P-H)/(X-1)\), since \(P(1)=1\).
  Use \(1,2,Y\) with values \(0,L(2),h(Y)\). Here
  \(W_k=v_D h(D)\) for either physical order. There are 40 resulting
  \((s,Y)\) choices; both tenth-clock possibilities are tested for each.
* **\(k=8\) or \(9\).** Here \(w_3=\pi(1-s)\), and \(1,S,R\)
  are the three distinct roots of \(P-H\). Its constant term never
  vanishes. Interpolate \(L\) at \(1,S,R\) with values
  \(0,h(S),h(R)\). The cubic or lower
  \((X-2)(L(X)+X-4/3)-1/3\) vanishes at all three roots; evaluating
  at 2 makes it exactly \(-(P-H)/(3P(2))\). Differentiating at 2
  and using (5) gives \(P'(2)+P(2)=0\). Equivalently, with
  \(\rho(X)=\pi(1-X)\),
  \[
                          s\rho'(2s)+\rho(2s)=0 .
  \]
  Thus \(2s\) is one of the three critical roots from
  \((X^2\rho(X))'/X\); the three intervals between successive
  members of \(\{0\}\cup Z(\rho)\) exhaust its roots. Require also
  the two distinct nontrivial real roots \(S,R\) of \(P-H\).
  These conditions give 61 pairs of reverse and forward configurations.

For the last two locations it remains to compute \(W_k\), not
to assign it by a scalar model. Put
\[
 W_0(X)\coloneqq-X^3(3X^2-15X+20)/12,\qquad
 W_1(X)\coloneqq(14-3X^2-3X)/12 .
\]
The [actual corrected primitive](../erk12-nineteen-nonneutral-four-three-pure-six-zero-path/README.md)
on a nondirty receiver is \(W_i=W_0(x_i)+W_1(x_i)V_i\) **plus**
\(5/4\) times the sum of lower taps of \(A_0\) against the genuine
driving reads \((x_j-2)(V_j-H(x_j))\) on nondirty predecessors.
All drivers through 7 are zero, hence for \(k=8\),
\(W_k=W_0(D)+W_1(D)v_D\).

For \(k=9\), original 8 is model and \(U\) vanishes there. Thus
\(W_0(x_8)+(W_1(x_8)-L(x_8))P(x_8)=0\). The expression on the left
as a function of \(X\) equals
\[
 \frac{(P(X)-H(X))[\,4P(X)-P(2)X(3X^2-15X+20)\,]}
      {12P(2)(X-2)} .
\]
The first factor only vanishes at \(1,S,R\), all different from
\(x_8\); and \(x_8\ne2\). The bracket has a double root at 2 by
\(P'(2)+P(2)=0\). With \(P_3=[X^3]P\) its last root is therefore
\[
                      x_8=-P(0)/(4P_3-3P(2)).
\]
The leading coefficient is checked nonzero on every viable finite
choice. Set \(g_9=(D-2)(v_D-H(D))\) and
\[
 \begin{split}
 M_0(e)&\coloneqq e^5/5-e^4+4e^3/3,\\
 M_1(e)&\coloneqq e^6/6-4e^5/5+e^4,\\
 M_2(e)&\coloneqq e^4((e-3)^2+1)/30 .
 \end{split}
\]
Writing \(r_9=(A_0)_{10,9}\), the three genuine
[clean-stage driving moments](../erk12-nineteen-nonneutral-four-three-driving-clock-mean/README.md)
give \(r_9g_9=(M_1-x_8M_0)/(D-x_8)\) and
\(r_9(A_0)_{98}g_8=M_2\ne0\). Neither the identity nor this
division assumes \(g_9\ne0\): the denominator below is independently
separated on all finite candidates. Hence the actual value is
\[
 W_k=W_0(D)+W_1(D)v_D+
        \frac54\,\frac{M_2(e)(D-x_8)g_9}{M_1(e)-x_8M_0(e)} .       \tag{9}
\]
Here \(e\) is retained in (9) for each choice of which failure is
tenth. No sign of an individual tableau coefficient was used.

## Complete real sign certificate

`python3 -B check.py` verifies all isolations with outward dyadic
rational arithmetic (220 fractional bits). The fixed Lobatto
roots are obtained from the pinned census; each half-clock cubic
is exhausted by three disjoint sign-changing intervals. For the
quartic and general cubic, recursively isolate all derivative
roots, explicitly verify nonzero values over the *entire* critical
intervals, bracket all roots using a Cauchy bound, and bisect.
All quadratics have certified leading coefficient, discriminant
and root separations. Every possible loss of degree, repeated root
or unknown division in the finite calculation causes the checker
to stop rather than discard a case. Negative or extrapolatory
roots of the quartic are included.

| Earlier nonmodel peer | Negative integrals | Positive integrals |
| --- | ---: | ---: |
| 3 | 28 | 8 |
| 6 or 7 (the same equation) | 44 | 36 |
| 8 | 74 | 48 |
| 9 | 63 | 59 |

Each box excludes zero in (8), finishing the proof of (1).
Equal forward clocks at 6,7, a proper failure on an invariant
adjoint clock, or coincidence of the two invariant adjoint clocks
are not excluded here.
