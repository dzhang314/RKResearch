# The normalized eight-zero non-Lobatto case does not require ordering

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
