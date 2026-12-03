# The nonorigin singleton extra row cannot be physical stage eleven

Consider an original strictly explicit width-25 order-sixteen tableau
with original pure ranks \((f_5,f_6,f_7,f_8)=(5,6,8,10)\)
(grade is size minus one), actual zero fifth fit, and fifteen
numerical reflected seed labels on exactly fifteen physical singleton
seed rows. In characteristic zero or \(103\), its unique extra
nonseed/nonblind/nonterminal row \(e\), **if nonorigin**, cannot
be at physical stage **11**. In conjunction with the previously
checked stage-10 exit and chronology this gives
**\(12\le e\le18\)** in these two domains only.
It does not exclude any of those remaining positions.

## 1. One original singleton is earlier, one is immediately later

The
[nonorigin lower chronology](../erk16-width25-zero-fifth-fifteen-nonorigin-extra-lower/README.md)
puts all eight blind stages earlier than \(e\). At \(e=11\)
this leaves exactly one earlier nonorigin singleton seed,
besides the actual origin. It may be physically anywhere in
stages 2–10. Stage 12 is likewise a genuine singleton seed;
the terminal is physically 25 and no further extra row exists.
Let \(r=c_{\rm earlier}/u,\ s=c_{12}/u\), where \(u=c_e=1-\xi\ne0\)
and \(\xi=y_e\) is the fixed internal beta Jacobi root from the
[singleton-extra structure](../erk16-width25-zero-fifth-fifteen-singleton-extra/README.md).
Both ratios are nonzero and \(s\ne r\) because the three
actual singleton seed rows, including the origin, have
distinct numerical labels. An individual seed may initially
share the numerical clock of \(e\).

At \(e\) the full \(F_8\) pure read is zero, so it has true
monomial stage order eight. On the two genuine seed rows
\(F_6\) vanishes, giving monomial stage order six.
Let \(\tau_e\ell\), \(\tau_e\ne0\), be the extra row's literal
blind restriction. The actual blind polynomials \(P_1,P_2\)
of the respective seed rows are normalized by \(\tau_e\) and
the scale \(u\), as in the
[stage-10 proof](../erk16-width25-zero-fifth-fifteen-extra-not10/README.md).
Existence and degree at most two follow because
\(A F_5\subset F_6\) and \(F_5\) is the common blind kernel
of \(\ell,\ell C,\ell C^2\). This is a formula on all actual
blind coordinates, even if some lie after the earlier seed;
their unavailable taps are zero by strictness.

For \(f(0)=0,\ \deg f\le5\), let \(I_h(f)\) denote the
coefficientwise integral from zero to \(h\).
Let \(\lambda\) be the actual tap into \(e\) from the earlier
seed, scaled by \(u\). The extra row's reference blind moments
are \(I_1(f)-\lambda f(r)\) through degree seven:
there is no other earlier nonzero seed input.
Thus the two true chronological equations are
\[
 \begin{split}
 I_r(f)&=I_1(P_1 f)-\lambda P_1(r)f(r),\\
 I_s(f)&=I_1(P_2 f)+\nu f(1)+\mu' f(r),\qquad
                  \mu'=\mu-\lambda P_2(r).
 \end{split}                                                \tag{1}
\]
The scaled actual taps into the second seed from \(e\) and from
the earlier seed are \(\nu,\mu\). In particular \(\mu'\) is the
effective moment coefficient, **not** a substitute claim about
an actual tap. The first equation has no tap from \(e\) or from
the earlier seed itself; the \(-\lambda P_1(r)\) term comes
entirely from the first-output comparison.

## 2. A true quartic opening fixes the determining systems

Testing the first row with \(f=X(X-r)X^j\), \(0\le j\le3\),
kills every tap term. There are three blind coefficients;
the augmented determinant must vanish. The exact polynomial
is
\[
        \frac{r^3(r-1)^2
                 (98r^4-224r^3+189r^2-70r+10)}{127008000}.
\]
If \(r=1\) the signed beta Gram yields \(P_1=1\), then the
same first-row equation gives \(\lambda=0\) using \(f=X\).
The seed and the extra row therefore have identical actual
blind rows, and the extra row does not read that seed.
Equal row sums fix their only remaining possible difference,
the origin column, to zero. Identical \(A\)-rows give
identical rooted reads, contradicting the seed \(w=Q(\xi)\ne0\)
and the extra \(w=0\). Since \(r\ne0\), the quartic
\(98r^4-224r^3+189r^2-70r+10=0\) is the genuine remaining
opening.

For such an \(r\), the moments \(X(X-r)X^j\), \(0\le j\le2\),
determine \(P_1\). The scalar \(h_1=\lambda P_1(r)\)
is recovered from \(f=X\) by division by \(r\), not by
\(P_1(r)\). The moments \(X(X-1)(X-r)X^j\), \(0\le j\le2\),
determine \(P_2\) as a polynomial function of the formal
second clock \(s\). The two effective taps \(\nu,\mu'\) are
then recovered by \(f=X,X^2\) because \(r^2-r\ne0\).
Both signed moment matrices are checked to be units
over every geometric pair used below.

## 3. The two deflated compatibility polynomials

Scale \(w\) to give \(Q(Y)=(1-Y)J_7(Y)/(Y-\xi)\) on the
singleton seeds, and put \(q(Z)=Q(1-uZ)\). Write
\(z_j=[X^2]P_j\).
As in the stage-10 argument, choose an actual \(v\in F_6\)
with \(\ell C^2v\ne0\). The true \(Av\in F_7\) reads show
\(z_j\) is proportional across rows to \(q(r),q(s)\).
Separately, the actual exponent-six primitive defect
\(A(c^6)-c^7/7\) lies in \(F_7\), and its normalized seed
read is also a common scalar times these same values.
The only possibly missing extra-row blind moment in this
test is the degree-eight scalar. If \(\Delta\) denotes its
difference from the exact formal moment including the
earlier seed reference, it contributes \(z_j\Delta\)
to each row. Therefore
\[
 \begin{split}
 D_1&=I_r(X^6)-I_1(P_1X^6)+h_1 r^6,\\
 D_2(s)&=I_s(X^6)-I_1(P_2X^6)-\nu-\mu'r^6
 \end{split}
\]
are proportional to \(q(r),q(s)\) as well. These are the
actual triangular degree-six tests with the right signs
on the reference terms. In particular
\[
                 z_2(s)q(r)-z_1q(s)=0,\qquad
                 D_2(s)q(r)-D_1q(s)=0.                      \tag{2}
\]

The two left polynomials in (2) have exact factors
\(s(s-r)\) before any finite-place reduction. At \(s=0\),
the second quadratic and recovered taps are zero, and
\(q(0)=Q(1)=0\) because the origin is an actual seed.
At \(s=r\) the first-row identity in (1) supplies the
virtual second-row solution \(P_1,\nu=0,\mu'=-h_1\);
the determining systems are unique, so both conditions
vanish there. The original second physical seed can
neither be the origin label nor repeat the earlier
singleton label, so it must solve both deflated polynomials.

The companion exact replay computes the augmented quartic
determinant over the rationals and checks all seven Jacobi
roots and all four quartic openings in the splitting field
\(\mathbb F_{103^{12}}\). In all 28 geometric pairs the
deflated polynomials have degree five with unit leading
coefficients and gcd one. The monic root polynomials are
integral at \(103\) with simple reduction, and all determining
determinants and deflated leaders are units at every tested
geometric place. The fixed-degree resultant therefore
also forbids a characteristic-zero common root. This
argument never reduces the tableau or any unknown physical tap.

The original interval now follows from the
[nonorigin lower cut](../erk16-width25-zero-fifth-fifteen-nonorigin-extra-lower/README.md),
the
[stage-10 exit](../erk16-width25-zero-fifth-fifteen-extra-not10/README.md),
and the
[all-paid stage-18 cut](../erk16-width25-zero-fifth-fifteen-extra-by18/README.md),
only in the nonorigin characteristic-zero/103 branch.

Run the exact scalar replay with Python and python-flint:

    python3 replay.py
