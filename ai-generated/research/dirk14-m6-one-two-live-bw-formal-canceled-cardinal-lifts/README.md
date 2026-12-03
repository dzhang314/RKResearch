# Original real DIRK14 M6 (1,2): a grade-six lift at every canceled fixed root

**Exact scope.** Original real ordinary DIRK order 14, width 19, full
\(E_{11}\), genuine M6 double gain \(E_7\to E_8\), actual core ranks
\((k,z)=(1,2)\), nonzero numerical pools of the actual \(q,bw\).
There is no locality, saturation, sign or class-algebra premise.
At every actual root of \(J=\gcd(G,S)\) in the
[sharp pooled profile](../dirk14-m6-one-two-live-bw-all-head-count-profiles/README.md)
there is a localized ordinary-positive representative with a genuine
grade-six cardinal lift. It also works at a root of the ordinary
multiplier \(R\). The optional headless \(q\)-live label \(a\), if
present, is distinct from \(J\) and is not covered. This is a
necessary structural result, not a new stage bound.

## 1. A genuine localized representative, including zero signed norms

Use that profile's \(G=xD,\ S=Ju,\ G=Jf\), head hull \(K\), optional
factor \(H=1\) or \(x-a\), nonzero constant \(M\), and fixed positive
Lobatto masses \(\beta_t\). The original trace and bands are those of
the [one-dimensional Gram reduction](../dirk14-m6-one-two-live-q-gram-single-exception/README.md).
Write \(w_t\) for the actual localization of \(w\) to the raw rows at
numeric \(t\), and \(1_t\) for the unit of that same block. Work in the
clock-invariant numerical trace \(V=\operatorname{Ann}U_r\), not a
coordinate algebra or a new tableau. A root \(t\) of \(J\) is
nonterminal and \(f(t)\ne0\), since \(G\) has simple roots. Define
\[
              Z_t\coloneqq 1_t+\frac{u(t)}{f(t)}w_t.                    \tag{1}
\]
If \(t\) is unheaded, both \(\mu_q(t)=0\) (it is not \(a\)) and
\(\mu_b(t)=\beta_t\) by the profile. Otherwise the profile gives
\[
 \mu_q(t)=\frac{u(t)M}{H(t)K'(t)},\qquad
 \mu_{qw}(t)=-\frac{f(t)M}{H(t)K'(t)},\qquad
 \mu_b(t)-\beta_t=-\frac{u(t)^2R(t)M}{H(t)f(t)K'(t)} .
\]
Here \(H(t)K'(t)\ne0\) even at a canceled fixed head, and the ordinary
formula uses \((fK)'(t)=f(t)K'(t)\). The actual \(bw=Rq+\ell\),
\(\ell\in U_r\), gives
\(B(1_t,w_t)=R(t)\mu_q(t)\) and
\(B(w_t,w_t)=R(t)\mu_{qw}(t)\), without dividing by \(R(t)\).
In both cases
\[
       q(Z_t)=0,\quad B(Z_t,w_t)=0,\quad
       B(Z_t,1)=B(Z_t,Z_t)=\beta_t.                               \tag{2}
\]
Everything in (2) remains true when \(R(t)=0\) or \(u(t)=0\).
It uses the exact signed ordinary difference, not individual sign
assumptions, and does not assign a grade to \(1_t\) or \(w_t\).

## 2. True grade six and its exact head polynomial

As an actual vector \(Z_t\in V\) supported at this one numeric label,
it annihilates \(U_r+qP_4=M_7^0\): the \(q\) pairing in (2)
automatically gives all its local clock multiples. Hence
\(Z_t\in E_6+\mathbb R e_s\). This does not use the
whole \(F_7^\perp\) as if it were \(E_6+\mathbb R e_s\);
that perpendicular has one excess direction in this cell.

Set \(P_t(x)=G(x)/[(x-t)G'(t)]\), the degree-six cardinal on
the true nonterminal Lobatto grid. In the split
\(E_6+\mathbb R e_s=S_0+F_6\),
\(S_0=P_6(c)+\mathbb R e_s\) is ordinary positive and
\(F_6\) is orthogonal to it by the true grades and terminal zero.
The \(B\) pairings of \(Z_t\) on \(S_0\) are \(\beta_t\)
times scalar evaluation at \(t\), and zero against \(e_s\).
True scalar exactness (degrees at most twelve here), the fixed
cardinals and \(b_s=\beta_1\) give its \(S_0\) part as
\(P_t(c)-P_t(1)e_s\). Thus
\[
 \Psi_t:= Z_t+P_t(1)e_s=P_t(c)+u_t+w Q_t(c)\in E_6,\quad
 u_t\in U_f,\quad\deg Q_t\le2.                                    \tag{3}
\]
Every actual numeric localization of \(\Psi_t\) pairs to zero
against \(q\), by (2), \(q_s=0\), and its literal support.
Pair the right-hand side of (3) at each head and use the two
sharp signed numerators to obtain \(uP_t-fQ_t=0\) there.
This polynomial has degree at most \(9-\deg J<m\), with
\(m=15-\deg J-\deg H\); it is identically zero. Exact polynomial
division, before evaluation at \(t\), gives
\[
             Q_t(x)=\frac{S(x)}{(x-t)G'(t)}.                      \tag{4}
\]
In particular \(t=0\) is permitted if in \(J\), with \(P_0=D\)
and \(Q_0=S/x\). No statement is made for optional \(a=0\).
Any local change of \(Z_t\) by \(U_f\) keeps (2) and the same
scalar model \(P_t\).

## 3. A causal consequence for two proper roots

The \(Z_t\) lifts are orthogonal to \(F_7=U_f+wP_3\) by
(2) and the ordinary radical property of \(U_f\).
For two distinct proper \(t,r\in J^{-1}(0)\),
\[
         B(Z_t,A\Psi_r)=\beta_t\int_0^t P_r(x)\,dx .
\]
Here \(A\Psi_r\) has actual grade seven and the displayed scalar
primitive; it does not need an extrapolated higher numerical band.
The primitive is nonzero at every distinct ordered proper fixed pair
by [the fixed cross-cardinal replay](../dirk14-m6-two-two-live-bw-gram-formal-clean-profile/README.md)
§5. If the actual support of \(Z_t\) were strictly before the
actual support of \(Z_r\) then the left side would be zero by
causality and the literal terminal position, impossible.
Exchanging the roles proves that their physical support intervals
overlap. This also applies to actual representatives
changed by localized \(U_f\); it does not equate raw stages
at the same numeric label.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

Both exact standard-library modes pin the original grade/Gram/profile
inputs and run the existing independent fixed cross-cardinal replay.
The local signed computations are also tested by literal reduced
residues or by an independent degree-two moment form, including
a zero-\(R\) and zero-\(u\) fixture. These arithmetic fixtures are not
claimed to be RK tableaux. No Lean is run.
