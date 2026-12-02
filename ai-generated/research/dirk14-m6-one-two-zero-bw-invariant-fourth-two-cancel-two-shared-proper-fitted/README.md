# Real DIRK14 M6 (1,2): two proper shared heads cannot both be fitted

**Scope.** An original real ordinary order-14 lower triangular RK
tableau on 19 physical stages, full \(E_{11}\), actual M6 double
gain \(E_7\to E_8\), \((k,z)=(1,2)\), zero numerical \(bw\) pools
and \(F_4=U_f\). The actual terminal equation is
\(e_s=G(c)+S(c)w+g_s,\ g_s\in U_f,\ G=xD,\ D=L_7'/56\);
\(K\) is the simple actual eight-head hull. Assume \(h=e=2\),
i.e. \(J=\gcd(G,S)=\gcd(G,K)\) is a monic quadratic, and that
its two roots \(a,\rho\) are both proper (neither 0 nor 1).
At each shared clock require the local trace of \(1,w,U_f\) to
be a coordinate-class algebra. This is automatic outside the
actual reverse-core clock \(\theta\), and allows \(\theta=a\)
or \(\theta=\rho\) if it is a class algebra there.
There is no global class quotient.

Each shared block has its own true ordinary clean class
and a unique class with nonzero signed head read. They
cannot both be *fitted*, meaning that both ordinary clean
classes have signed \(d\)-pool zero. We also give a necessary
chronology if the true fifth multiplier is proportional to \(S/J\),
and an exact signed square identity for the other multipliers.
No exclusion is claimed for both mismatched heads, a truly nonclass
shared \(\theta\), an origin cancellation, or the unrestricted width.

## 1. Original flags and the local raw meaning of fitted

Use the [zero ordinary-head join](../dirk14-m6-one-two-zero-bw-escaping-fourth-complete/README.md)
and the [original Gram and signed fit](../dirk14-m6-one-two-live-q-gram-single-exception/README.md),
particularly its §§3–4. The true \(d\) is nonlocal, so in this
original branch \(f_5=3\) and the true bands used below are
\[
  F_5=U_f+\mathbb R(wL(c)),\quad
  F_6=U_f+wP_2,\quad F_7=U_f+wP_3,\quad
  d\in\operatorname{Ann}E_{10},\quad
  U_r=\mathbb R\ell .
\]
Here \(0\ne L\in P_1\). Also \(bU_f=0\) raw, \(bw\in U_r\),
and the ordinary numerical pools are the fixed positive
eight-point Lobatto masses. The actual \(U_f\) is
clock invariant and is true \(F_4\); in particular every
localized \(U_f\) vector is itself genuine grade four.
Put \(f=G/J,\ u=S/J\), rescaling both by the same nonzero
constant to make \(f\) monic. Then \(f=xR_4\), with \(R_4\)
monic on the four other proper roots of \(D\), \(0\ne u\in P_1\),
and \(\gcd(f,u)=1\). The original simple signed hull is \(fK\).
Its actual pooled moments, with a common \(\eta\ne0\), are
\[
       \mu_{dw}(t)=\frac{\eta}{K'(t)}\quad(K(t)=0),\qquad
       \mu_d(t)=-\frac{\eta\,u(t)}{(fK)'(t)}
                        \quad(fK(t)=0).
\]
In particular \(f(a),f(\rho)\ne0\), and both head pools are
nonzero. None of these statements divides by \(u\) at a
shared root.

Fix a shared clock \(t\). On its actual trace classes,
the restrictions of \(1,w,U_f\) span all class functions,
by the stated algebra hypothesis. If \(t=\theta\), \(\ell\)
annihilates the indicator of each such class, so its total
on each class is zero. Thus \(bw\in\mathbb R\ell\) gives
\(w_C\sum_{i\in C}b_i=0\) on each class \(C\), and
\(bU_f=0\) gives the same identity for every core profile.
The nonzero ordinary pool \(\beta_t\) must therefore occur
on the unique class where \(w\) and every core profile
vanish: there cannot be two distinct such classes,
because their generating profiles would agree. Its class
sum is \(\beta_t\); individual ordinary weights need not
be positive.

For each genuine localized \(g\in U_f\),
\(d(g),d(g^2),d(gw)=0\) by grades four, eight, and ten,
respectively. Products of two different core vectors
are also paid at grade eight. Thus the class totals of
the covector \(dg\) are zero since this covector kills
the complete span \(1,w,U_f\) on that block. There is
at most one other class on which all core profiles vanish.
To see this, write \(m=\dim U_f|_t\). The total class count
is \(m+2\) by independence of \(1,w,U_f\) in this block,
and at least \(m\) classes are needed to carry the rank
\(m\) of the core restrictions. The nonzero \(\mu_{dw}(t)\)
therefore comes from exactly one headed class, where all
core entries vanish and \(w=W_t\ne0\). On any other class
with nonzero core profile the \(d\) total is zero.
The \(m\) remaining class coordinates, if any, are a basis
of evaluation for the core: dimensions agree and the core
restriction to these coordinates is injective. This permits
a genuine core correction on every such class without
affecting the clean or headed class. In the case \(t=\theta\)
the argument uses only class sums, never asserted equality
of raw \(d\) or \(b\) entries.

The signed pool of the **ordinary clean class** is
\[
     d_{\rm cl}(t)=\mu_d(t)-\frac{\mu_{dw}(t)}{W_t}
         =-\frac{\mu_{dw}(t)}{f(t)W_t}\,[f(t)+u(t)W_t].
\]
Thus \(d_{\rm cl}(t)=0\) is exactly \(f(t)+u(t)W_t=0\).
A shared affine pole \(u(t)=0\) is never fitted in this
sense.

## 2. A genuine square and the simultaneous-fit consequence

At every exterior head \(s\notin\{a,\rho\}\) one must have
\(u(s)\ne0\). If not, \(S(s)=0\) and \(G(s)\ne0\).
The localized original terminal equation places its
nonterminal unit in the true localized \(U_f\); if \(s=1\)
subtract the literal terminal coordinate before taking
that unit, whose \(w\)-value is zero there. Multiplication
by \(w\in F_6\) now costs grade ten and contradicts
\(\mu_{dw}(s)\ne0\). With \(u(s)\ne0\), multiply the
localized terminal equation by \(w\) and pair with \(d\),
again at grade ten for the core cross term. It gives
\(\mu_{dw^2}(s)=-(f(s)/u(s))\mu_{dw}(s)\), even if \(s\)
is the actual reverse-core clock and nonclass.
At a shared clock the class computation above gives
\(\mu_{dw^2}(t)=W_t\mu_{dw}(t)\).

The genuine zeroth moment \(d((wL)^2)=0\) costs grade ten
because \(wL\in F_5\). At unheaded clocks \(w=0\). After
canceling \(\eta\), the true signed read is therefore
\[
   0=-\sum_{K(s)=0,\ s\notin\{a,\rho\}}
          \frac{L(s)^2 f(s)}{u(s)K'(s)}
       +\sum_{t\in\{a,\rho\}}\frac{L(t)^2 W_t}{K'(t)}.        \tag{1}
\]
This formula has no division at a possibly active shared pole.
No clock-shifted head-square read is used.

If both heads are fitted, \(u\) is nonzero on all heads,
and (1) reads \(\sum_{K(t)=0} L(t)^2 f(t)/(u(t)K'(t))=0\).
If \(u\) is constant, this sum is the leading coefficient
of the degree-at-most-seven polynomial \(L^2f/u\) interpolated
on eight distinct roots. It equals \(([x]L)^2/u\), so \(L\)
is constant. If \(u\) is affine, its simple real root \(r\)
is distinct from every head. The rational function \(L^2f/(uK)\)
is \(O(x^{-2})\) and has only these nine possible simple poles.
Its head residues already sum to zero; the remaining
coefficient \(L(r)^2 f(r)/(u'(r)K(r))\) must vanish from the
coefficient of \(1/x\) at infinity. Its factors other than
\(L(r)\) are nonzero by the stated guards and coprimality.
Thus \(L(r)=0\). In both cases \(L\) is proportional to \(u\),
so \(wu(c)\) is a genuine grade-five vector.

## 3. Earliest actual clean read and its fixed primitive

Whenever \(L\) is proportional to \(u\), consider
\(R=f(c)+wu(c)+g,\ g\in U_f\) in the true \(E_5\).
Choose \(g\) separately by clock invariance: at each
noncanceled clock divide the original localized terminal
equation by the nonzero \(J(t)\) (and the common scale) to
erase the entire nonterminal part. This uses no division by
\(u\); numeric one leaves only the literal terminal.
At each canceled block erase the remaining core coordinates
by §1. On its clean class the value is \(f(t)\), and on
its headed class it is \(f(t)+u(t)W_t\).

If the first actual support of \(R\) is a clean raw, say
row \(i\) at \(t\in\{a,\rho\}\), then \(R_i=f(t)\ne0\),
\(R\) vanishes strictly before \(i\), and every true \(F_7\)
vector is zero at this raw. The genuine pure grade-seven
commutator \(K_A R=(CA-AC-A^2)R\) has raw value
\(-A_{ii}^2 f(t)\) there by triangularity; hence \(A_{ii}=0\).
Then \(AR_i=0\), while its literal scalar model is
\((I f)(t)\), \(I f(x)=\int_0^x f(y)\,dy\), since the
true grade-six error is also zero at this clean raw.
The [fixed proper-pair primitive](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-disjoint-grade-five/README.md)
§3 proves \((I f)(t)\ne0\) at every ordered choice of the two
distinct canceled proper roots. It uses only the fixed
quintic \(xR_4\); its old *chronological* hypotheses are not
transferred. This contradicts a first clean support.

If both heads are fitted the first support must be a
clean raw, before the literal terminal, since both clean
classes have positive total ordinary masses. Repeated raws
in a class do not change this argument: take its literal
earliest member, with no pooling, deletion, or reordering.
This proves simultaneous-fit impossibility.

## 4. Necessary chronology when the true fifth is proportional

Write \(L=\kappa u,\ \kappa\ne0\). For any shared pole where
\(u=0\), both \(L^2W_t\) and \(u(t)f(t)\) are zero.
At every other head the fitted reference for \(L^2 W_t\)
is \(-\kappa^2 u(t)f(t)\). This is a polynomial of degree
at most six, so its Lagrange sum against \(1/K'\) is zero
including at the pole. Subtracting it in (1) gives the
division-free identity
\[
   \sum_{t\in\{a,\rho\}}
           \frac{u(t)[\,f(t)+u(t)W_t\,]}{K'(t)}=0.         \tag{2}
\]
Hence if \(u\) is nonzero at both shared heads, either both
are fitted or both are mismatched. The first alternative
is excluded above. At least one mismatched headed class
must debut strictly before both clean classes by §3.
If \(u(a)=0\) (or, symmetrically, \(u(\rho)=0\)), (2) forces
the other shared head fitted. The one active pole class
is mismatched, and its first true headed raw must precede
both clean-class debuts. These are *necessary* restrictions,
not exclusions of either surviving chronology. Nonproportional
\(L\) retains the original paid equation (1).

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Both arithmetic modes verify the three pinned original
inputs and replay all 30 ordered fixed proper-pair primitive
tests at four complete split primes. The new grade, class,
and rational-residue arguments are mathematical, not
inferred from a finite specialization. No compiler is used.
