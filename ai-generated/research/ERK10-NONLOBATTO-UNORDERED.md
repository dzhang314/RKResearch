# The normalized ERK10 eight-zero reduction does not require ordering

**Combined scope.** Over a characteristic-zero field, a strict
fourteen-stage order-ten tableau with exactly eight zero weights,
$f_4=3$, $BF_4=0$, literal $d=d_2e_2\ne0$, and multiclock $h$
is either impossible or admits the existing genuine grade-four
match shear to a normalized seven-zero tableau over the same
field. The non-Lobatto grid is impossible; only the Lobatto
grid can use the shear. The [seven-zero continuation](ERK10-SEVEN-ZERO-UNORDERED.md)
then excludes this same normalized class, not the unrestricted
order-ten tableau.

## Non-Lobatto exclusion

**Theorem.** Over any field of characteristic zero, there is no
fourteen-stage explicit order-ten tableau with exactly eight zero
weights, $f_4=3$, $B F_4=0$, literal quadratic defect $d=d_2e_2\ne0$,
multiclock $h=2b(I-C)A-b(I-C)^2$, and a non-Lobatto live grid.
Here $B=\operatorname{diag}(b)$, $F_j$ is the space of stage vectors
with zero polynomial model through grade $j$, and $f_j=\dim F_j$.
The row $h$ has nonzero entries at more than one clock value. This removes ordering from the
[non-Lobatto eight-zero exit](erk10-eight-zero-nonlobatto-complete/README.md);
it does not modify the other leaves of the order-ten dispatch.

## Keep the actual two cuts

The terminal is live at $1$. The shifted Hilbert Gram
$(\int_0^1 (1-X)X^{i+j}\,dX)_{0\le i,j<5}$ is nonsingular over
characteristic zero and factors through nonterminal live clock
labels. Thus the six live sites have distinct clocks. If one were
zero, anchored orthogonality would make the grid Lobatto. Therefore
actual stage 1 is unscored, and its clock zero is not a live label.
This replaces the sole positivity input to §1 of the old exit.

The rest of §1 gives six distinct rough ghost labels, at all six
unscored stages other than 1 and 2. They have $h_i r_i\ne0$, where
$r=Ae_2$. In particular old 3 and 4 are rough, old 5 is live, and
$t=c_3\ne0$, $p=c_4=c_5=2t$, $r_3\ne0$, $r_4=-4r_3$.
As in old §2 take the true reverse square row
\[
                 \omega=b\odot W(c)+hP_2(c),\qquad
                 W(X)=(1-X)^2(X-q)^2,\quad \deg P_2\le2 .
\]
It is zero on 9–14. Its label $q$ is a true nonterminal live clock
in 10–13, so $q\ne0,1,p$. All of this uses only the tested linear
reverse bank, not reversed rooted order.

Let $L$ be the vector $X(X-t)(X-p)$ at the old clocks with its
physical 2 read cleared using the true pure $e_2$. Put $U=X^2(X-p)^2$.
The actual $AL$ has model $U/4$ and vanishes through 6. In the
normalized clock $x=c/t$, with $k=r/r_3$, old §3 gives
\[
               (AL)_i=t^4 \bigl[x_i^2(x_i-2)^2+(x_i-2)k_i\bigr]/4
                       \qquad (i\ne2).
\]
At old 6, a live read here would require clock $0$ or $p$, both
impossible. A ghost at $t$ or $p$ would repeat a rough label, and at
$0$ the formula would give $k_6=0$. Thus $w=c_6$ is fresh and nonzero,
and old 6 is rough. The old calibrated commutator now applies
unchanged. If $c_7=w$, old 7 is live (distinct rough clocks), and
the existing [exact double resultant](erk10-eight-zero-independent-audit/README.md#a-exact-non-lobatto-double-resultant)
excludes this entirely in characteristic zero.

Otherwise the commutator gives $A_{76}=0$, so $AL=0$ through 7 and
$A^2 L=0$ through 8. The same cubic read at 7 proves that old 7 is
rough at $v=c_7\notin\{0,t,p,w\}$. Pair $4A^2L$ with $\omega$:
the product is zero and the $hP_2$ term is annihilated on the true
$E_5$. This gives $I(JU\,W)=0$, where $I(P)=\int_0^1P$ and $J$
is the lower primitive. There are **two more readings** at the
same cut:
\[
 F=I(UW),\qquad G=I(XUW),\qquad G=c_8 F.                 \tag{1}
\]
Indeed the products of $4AL$ and $4CAL$ with $\omega$ overlap only
at old 8, and their true grades are $4+4$ and $5+4$.
The existing proof used only the vanished degree-nine pairing.

## Arithmetic of the true live grid

Write $Q_5$ for the monic hull of the five nonterminal live clocks.
The quadrature makes it orthogonal against cubics for $1-X$.
Consequently $Q_5$ is proportional to $A_5+\alpha B_4$, where
\[
\begin{split}
 A_5&=462X^5-1050X^4+840X^3-280X^2+35X-1,\\
 B_4&=126X^4-224X^3+126X^2-24X+1 .
\end{split}
\]
These are the same pencil as in the old double resultant. Its two
polynomials are coprime, so $B_4(p)\ne0$. Use the two equations
\[
 D(q)=\frac{A_5(q)B_4(p)-A_5(p)B_4(q)}{q-p}=0,\qquad
 H(p,q)=12600 I(JU W)=0 .
\]
The quotient defining $D$ is polynomial before specialization.
The exact [scalar replay](erk10-nonlobatto-unordered.py) gives:
* The primitive resultant $\mathcal P(p)=\operatorname{Res}_q(D,H)$
  has degree 16 and is irreducible modulo 107. The preceding
  subresultant is $d(p)q+n(p)$, with $\gcd(d,\mathcal P)=1$.
  Thus $K_0=\mathbb Q(p)$ has degree 16 and $q=-n(p)/d(p)\in K_0$.
* There is a simple residue place of $K_0$ at 29 given by
  $p=17$, $q=26$. Specifically $\mathcal P'(17)=21$,
  $B_4(p)=8$, $d(p)=8$ there. The remaining live cubic
  \[
      S(X)=Q_5(X)/[(X-p)(X-q)]
  \]
  reduces to $X^3-13X^2+5X+10$, which has no root modulo 29.
  Hence $S$ is irreducible over $K_0$.
* At that place $F=22,G=10$, so $F\ne0$ in $K_0$. By (1),
  $g=c_8=G/F$ is in $K_0$ and reduces to $11$.

These are arithmetic certificates in an exact number field.
For example the simple root of $\mathcal P$ lifts over
$\mathbb Q_{29}$, giving an embedding of the abstract $K_0$;
the monic cubic reduces without loss of degree and is irreducible
there by its residue cubic. No reduction of a hypothetical full
tableau is assumed. Since $g$ cannot be a root of $S$, and the
physical live $p,q$ are not at 8, old 8 is the fifth rough ghost.

## The actual event is a live 11 followed in reverse by its ghost

For clarity the old §2 reverse event calculation can be sharpened
without adding any tests. The first three nonorigin reverse rows,
old 13,12,11, are distinct and active. Write their reflected labels
$a_0,b_0,c_0$, set $\rho=y\ell/u$ on these nonzero $u$ reads, and
write $z=1-q\ne0$ for the fourth event label. At old 10, either
take its incoming row times the preceding $u$ amplitudes (if
dormant), or the difference of the two normalized repeated rows
(if mixed). It kills $1,y$ on the three preceding labels, so is
a multiple of their highest divided difference $\delta_3$.
The true quadratic, cubic and quartic power tests give
\[
 B_j=\delta_3(y^j\rho)=\lambda z^{j+1}/(j+2),\qquad
                 j=0,1,2,\quad\lambda\ne0 .
\]
The multiple and $\lambda$ are nonzero: in the dormant case the
nonzero label yields a nonzero ordinary quadratic, and in the
mixed case the two ordinary-to-$u$ ratios differ. Since the
normalized strict $\delta_3 M$ is supported on the first two
labelled donors and kills $1$, it is $\xi\delta_2$. Its first two
power tests give
$\xi(B_{j+1}-c_0B_j)=B_{j+1}/(j+2)$, $j=0,1$.
Thus $\xi(2z-3c_0)=\xi(3z-4c_0)=z$, giving $z=c_0$.
The origin has zero for all those inputs and plays no role.
This is the same arithmetic as the
[seven-zero rear contrast](erk10-single-dirty-seven-zero-dense-live/README.md#a-real-reverse-tail-and-true-forward-67-contact-in-both-charts).

Multiplying the three divided-difference moments by the cardinal
quadratics gives
\[
 \rho_{13}=\lambda z^2(2b_0-z)/12,\quad
 \rho_{12}=\lambda z^2(2a_0-z)/12,\quad
 \rho_{11}=\lambda z(3z^2-4z(a_0+b_0)+6a_0b_0)/12 .       \tag{2}
\]
Old 13 is genuinely live. If 12 were a ghost, its zero $\rho$
would force $a_0=z/2$, so that the true live $c_{13}$ lies in $K_0$,
contrary to irreducibility of $S$. Indeed $c_{13}$ is not $p,q,1$
by the established physical clock positions. Thus 12 is live.
If old 11 were a ghost, the last equation of (2) would give
$3z^2-4z(a_0+b_0)+6a_0b_0=0$. The remaining root of the reflected
cubic of $S$ has degree three over $K_0$. Expressing $a_0+b_0$ and
$a_0 b_0$ from the known elementary symmetric functions gives a
nonzero quadratic in that remaining root (leading coefficient 6),
impossible. Hence 11 is the live $q$ and 10 its rough ghost.
All six rough ghosts are accounted for (3,4,6,7,8,10);
the roots of $S$ are the physical clocks at 9,12,13.

## Barycentric reconstruction and the final contradiction

Put $D_G$ for the monic hull of the six rough ghost labels and
$D_L=XQ_5$ for the monic hull of the other six nonterminal regular
labels (old 1 and the five nonterminal live labels). Write
$k_i=r_i/r_3$ as above. The five genuine moments $h C^j k=0$
($0\le j\le4$) imply that the rough $h_i k_i$ are
$\mu_G/D_G'(c_i)$ for a nonzero $\mu_G$. Interpolate the six
rough $k_i$ by a polynomial $R$ of degree at most five.
The genuine moments $h k^2=h Ck^2=0$ lower its degree to three:
with barycentric weights the first kills the degree-five coefficient,
and then the second kills the degree-four coefficient.
Since $h$ kills powers of $C$ through seven, the regular $h_i R(c_i)$
likewise kill powers through four and equal $\mu_L/D_L'(c_i)$.
The scalar $\mu_L$ is nonzero because the true live $q$ has
$h_{11}\ne0$, and its rough peer gives $R(q)\ne0$. In particular
$R$ has no common root with either hull.

The first two ghost calibrations give $R(t)=1$ and $R(p)=-4$.
The two actual zero cubic outputs at 6 and 7 give
\[
 K(X)=R(X)+X^2(X-p)/t^3,\quad K(t)=K(w)=K(v)=0,\quad K(p)=-4 .
\]
So $K$ has degree three, with leading coefficient $\gamma\ne0$,
and
\[
            D_G=(X-g)(X-p)(X-q)K/\gamma,\qquad
            D_L=X(X-p)(X-q)S .
\]
Use the rational formal identity
\[
 \frac{\mu_G}{D_G}+\frac{\mu_L}{D_L}
       =\sum_i\frac{h_i R(c_i)}{X-c_i}
       =R(X)\sum_i\frac{h_i}{X-c_i}.
\]
The first equality is partial fractions on each hull; the second
uses the vanishing low moments of $h$ on the polynomial difference.
Here the actual $h_2=h_{14}=0$. The rightmost sum is $O(X^{-9})$
formally at infinity. Thus $N=\mu_G D_L+\mu_L D_G$ is divisible
by $R$ and has degree at most $\deg R+3$. Divide $N$ by
$(X-p)(X-q)$, subtract $\mu_L(X-g)R/\gamma$, and divide by $X$.
All removed factors are coprime to $R$. The result
\[
      \mu_G S+\frac{\mu_L}{\gamma t^3}X(X-p)(X-g)
\]
is divisible by $R$, is nonzero at $p$, and has degree at most
$\deg R$. Hence $R$ belongs to this two-polynomial pencil,
**even if its degree drops**. Its two actual values at $p,t$ give
\[
 R(X)=aS(X)+b X(X-p)(X-g),\qquad
 a=-4/S(p),\quad b=\bigl(1-aS(t)\bigr)/[t(t-p)(t-g)] .
\]
Thus $R\in K_0[X]$: the ghosts $w,v$ were not required to lie
in $K_0$.

At a nonterminal live clock $x$, the barycentric regular formula
and genuine scalar quadrature give
\[
 \rho(x)=\frac{2}{\mu_L}xR(x) M(x),\qquad
 M(X)=I_T\left[(1-T)\frac{Q_5(T)-Q_5(X)}{T-X}\right].
\]
Indeed $I[(1-T)Q_5(T)/(T-x)]=(1-x)b_i Q_5'(x)$ by the actual
quadrature at that root. This does not use the signs of any weights.

By the first two equations of (2),
\[
             \Psi(X)=(1+q-2X)X R(X)M(X)
\]
has equal values at the two distinct roots $c_{13},c_{12}$ of $S$.
For an irreducible cubic over $K_0$, two equal conjugate values
of a polynomial over $K_0$ force its residue in $K_0[X]/S$ to be
constant: a nonconstant element of a cubic field has degree three
and three distinct conjugates in characteristic zero.
But at the same good place modulo 29 the exact remainder is
\[
                     \Psi\bmod S=9X^2-9X+6 .
\]
All denominators used for this residue are units (the replay
checks the divisions, and $p,t,g=17,23,11$ there).
This contradiction finishes the noncollision case and the leaf.

### What the scalar gate did not prove by itself

The two equations $D(q)=H(p,q)=0$ alone really have solutions
with six distinct live clocks and all six weights nonzero in
characteristic zero. Take the generic root of $\mathcal P$ and its
linear subresultant value of $q$, then all roots of $Q_5$ and $1$.
Lagrange cardinal weights give precision nine by the pencil
orthogonality. The nonterminal weights cannot vanish by the
shifted Gram rank five, and the terminal numerator
$I(Q_5)$ is $23\bmod29$, so the terminal weight is nonzero.
The replay also gives a nonsquare cubic discriminant at 37,
so this scalar relaxation has a degree-96 clock splitting
field. It is not a Runge–Kutta tableau; the new argument uses the
extra actual seam readings and the genuine cubic response.

The revised exclusion is a written mathematical proof with an
exact scalar replay, not a new Lean theorem or a field-wide
order-ten stage floor.

## Lobatto companion: reduction to seven zeros

Use the same premises, now with a Lobatto live grid. Reuse the
two seam cuts, rear contrast and barycentric reconstruction above.
The change in the reconstruction is a virtual compensation at
one ghost label; it is not a new stage or a tableau operation.

### The Lobatto ingress and the two ordered gates

Apply the same [shifted Hilbert support count](#keep-the-actual-two-cuts).
If physical 1 is unscored, the old grade-four match shear with
the live origin gives seven zeros. Otherwise [the old Lobatto
§§1–2](erk10-eight-zero-lobatto-complete/README.md) give $BF_5=0$
and the actual right square $\omega=b\odot W(c)+hP_2(c)$ zero on
9–14. Its event label $q$ is live among the first four retained
nonorigin reverse sites, hence an interior Lobatto label. Let
$\mathcal L$ be the splitting field of $L_4=42X^4-84X^3+56X^2-14X+1$
inside the coefficient field; all live clocks lie there.

Use the old §3 notation: $r=Ae_2$, $k=r/r_3$, $t=c_3\ne0$,
$p=c_4=c_5=2t$, and $\widetilde f$ the ghost-cleared cubic
$X(X-t)(X-p)$. Old 3, 4 and 5 are ghosts; $k_3=1,k_4=-4$ and
$k_4\ne k_5$. The old virtual Simpson calibration of the
commutator uses no ordering. Let $U=X^2(X-p)^2$.

If old 6 is fresh and old 7 repeats it at $w$, then either old 7
is a ghost, giving the two repeated ghost labels $p,w$, or it is
live. In the latter case the true quartic $Q=X(X-t)(X-p)(X-w)$,
cleared at 2, vanishes through 7. Its true advance at live 7 gives
$JQ(w)=0$, hence $10p^2-15pw+6w^2=0$. Pair that advance with
$\omega$ to obtain $I(JQ\,W)=0$ (grades $5+4$). Both $w,q$ are
interior Lobatto labels. The two polynomials in $p$ have no common
root for any such assignment, including $w=q$: the complete
resultant product is **176 modulo 251**. This replaces the old
positive quadratic gate at row 7.

In the remaining cases $A\widetilde f=0$ through 7: either the
clock at 6 is old ($0,t,p$), or it is fresh and the true commutator
gives $A_{76}=0$. The [same three seam readings](#keep-the-actual-two-cuts)
then apply:
\[
 I(JU W)=0,\qquad F=I(UW),\qquad G=I(X UW)=c_8 F .
\]
For every Lobatto $q$, the quadratic $12600 I(JU W)$ in $p$ is
irreducible over $\mathcal L$. At the simple split modulo 251 its
four discriminants, in order of $q=15,94,158,237$, are
$170,46,95,184$, all nonsquares. In the quotient by this quadratic
the linear remainders of $2520F$ and $2520G$ are independent (the
product including their quadratic leading guards is **13** modulo
251). Thus $p$ is not in $\mathcal L$, $F$ is nonzero, and
$g=c_8=G/F$ is not in $\mathcal L$. In particular 8 is a ghost
and neither $t$ nor $p$ can be live.

This already forces two ghost repetitions in several cases:
* A repeated $t$ or $p$ at either 6 or 7 supplies a second repetition
  in addition to 4/5 (a triple at $p$ also counts as two).
* If old 6 is zero, old 7 in $\{0,t,p\}$ supplies a second repetition
  (two ghosts at zero, or the previous case). If old 7 is fresh,
  the same commutator is calibrated with the first fresh row 7:
  old 6 has $k_6=0$ by the cubic and both corrected inputs vanish
  there. Now $A\widetilde f$ at 8 is nonzero since $F\ne0$ and the
  seam has only that overlap. Its only possible donor is 7; the
  commutator at 8 therefore gives $c_7=g$. Both 7 and 8 are ghosts
  since $g\notin\mathcal L$.

With two repetitions among the seven ghosts other than 2, the number
$q_G$ of $h$-active ghost labels is at most four. Indeed at most
five labels exist, so the first five moments of $h\odot r$ force
its pools zero. If $q_G=5$, all labels are $h$-active. At least
three labels carry $r$: the first fresh clock outside $0,t,p$
has zero cubic advance and hence a forced nonzero $r$. At least
one such label is a singleton, since there are at most two repeated labels.
That singleton has $h_i r_i\ne0$, a contradiction. The unchanged
old §§4–5 now either exclude the case or give the actual
grade-four revival to seven zeros.

### Six ghost labels: a virtual compensation at the repeated clock

Only the fresh old 6, different old 7 case without further ghost
repetitions can remain. Old 6 is rough, with new $w=c_6\ne0,t,p$;
old 7 is a ghost because its zero cubic advance would otherwise
force $0$ or $p$, neither live there. If $q_G=5$, the five
moments force all $h r$ pools zero, yet the two $r$-active singleton
labels $t,w$ cannot both be $h$-inactive (six labels total).
Thus after the old $q_G\le4$ exit take $q_G=6$. The $h r$ pools
are a nonzero barycentric row on these six labels, so every
singleton has $r_i\ne0$ and $h_i\ne0$. In particular old
$v=c_7$ is nonzero.

The first four nonorigin reverse rows are actual old 13–10:
the possible compressed ghost copies or dormant ghosts at $p$
are much earlier. The [same rear contrast](#the-actual-event-is-a-live-11-followed-in-reverse-by-its-ghost)
puts $q$ at the reflected event 11/10. A ghost at 12
would give $2(1-c_{13})=1-q$; its full product over distinct
Lobatto assignments is **232 modulo 251**. Thus 12 is live.
A ghost at 11 would then give
$3z^2-4z(a_0+b_0)+6a_0 b_0=0$, with
$a_0=1-c_{13}$, $b_0=1-c_{12}$, $z=1-q$ and all three
distinct reflected interior Lobatto marks.
The full product is **105 modulo 251**. So 11 is live and
10 its only rough ghost peer. The ghosts other than 2 are
3,4,5,6,7,8,10.

Let $D_G$ be the six-label rough hull. The pooled $h k$ on that
hull is $\mu_G/D_G'$; its pooled $h k^2$ divided by that
nonzero row defines the response $R$ on each label. At the five
singleton labels $R=k$; the [same two $h k^2$ moments](#barycentric-reconstruction-and-the-final-contradiction)
give $\deg R\le3$. At $p$ this is
a *pooled* response, not individual equality. To compensate,
put on $p$ the virtual regular weight
\[
              \Delta=(h_4+h_5)R(p)-(h_4 k_4+h_5 k_5).
\]
Together with $h_iR(c_i)$ on the five nonterminal true live
labels this defines a regular measure annihilating powers
through four. Indeed adding it to the rough barycentric measure
is exactly the grouped $h_iR(c_i)$ row. It is nonzero since the
live $q$ has active $h$ and its ghost peer has $R(q)=k\ne0$.
Hence it is $\mu_L/D_L'$ on the virtual regular hull
$D_L=(X-p)D_0$, $D_0=XL_4/42$. In particular $R(0)\ne0$.

As before put $K(X)=R(X)+X^2(X-p)/t^3$. The actual cubic reads
give its three different zeros $t,w,v$. If $R(p)=0$, $K$ also
vanishes at $p$ and is identically zero, contradicting $R(0)\ne0$.
Thus $\deg K=3$ and $R$ is coprime to both hulls. With
$S=D_0/[X(X-q)]$ and $\gamma$ the leading coefficient of $K$,
\[
          D_G=(X-g)(X-p)(X-q)K/\gamma,\qquad
          D_L=X(X-p)(X-q)S .
\]
Apply the [same rational reconstruction](#barycentric-reconstruction-and-the-final-contradiction)
to these hulls and the compensated read. The numerator after
the common factors is nonzero at $p$ since $\mu_G S(p)\ne0$,
so again $R=A_*S+B_* X(X-p)(X-g)$, with no need to determine
the two constants.

Indeed let $a=c_{13},b=c_{12}$; both are roots of $S$.
For a live interior $x$, quadrature now gives
\[
 \rho(x)=\frac{2}{\mu_L}(x-p)R(x)M_x,\qquad
 M_x=I_T[(1-T)D_0(T)/(T-x)].
\]
Here $B_*\ne0$, since $R(a)\ne0$. Equating the first two genuine
rear readings by their divided-difference relation, cancel
$B_*$ and multiply by $F$ to obtain
\[
 M_a a(1+q-2a)(a-p)^2(aF-G)
   =M_b b(1+q-2b)(b-p)^2(bF-G).
\]
This polynomial and the mixed quadratic have no common root:
the complete resultant product over the **24 ordered** Lobatto
assignments is **232 modulo 251**. This closes the six-label case.

The [one-place replay](erk10-lobatto-unordered.py) verifies every
stated finite product. All four Lobatto roots reduce simply at
251, and every assignment is included; the splitting field
embeds into the local field there. The respective first
polynomials in $p$ (the contact quadratic and the mixed quadratic)
have unit leading coefficients. A hypothetical common $p$ root
is therefore integral there and would give a common residue root
even if the other polynomial drops degree. The tests are on
fixed algebraic scalars, not a reduction of unknown tableau
coefficients.
