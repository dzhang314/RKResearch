# Original real DIRK14 M6 (1,2): three true clean lifts and sharp signed pools at eleven heads

**Scope.** An original real ordinary width-19 order-14 lower-triangular
RK tableau with full \(E_{11}\), actual \(E_7\to E_8\) double gain,
\((k,z)=(1,2)\), live numerical \(q,bw\) pools, and exactly eleven
head labels is assumed. Both fifth ranks and either actual cubic
type are allowed. This is a necessary rational pooled profile,
not an eleven-head exclusion or an unrestricted new stage bound.

## 1. Three actual grade-six clean cardinals

The [one-defect Gram proof](../dirk14-m6-one-two-live-q-gram-single-exception/README.md)
gives \(V=\operatorname{Ann}U_r,\ D_0=E_6+\mathbb R e_s\),
and \(\mathcal W=F_7^\perp\cap V\) with \(\dim(\mathcal W/D_0)=1\).
At eleven heads there is exactly one headless label \(a\) with
nonzero \(q\) pool, \(G(a)=0\) for \(G=xD,\ D=L_7'/56\).
Every local head norm is therefore nonzero and all eleven
headed \(qw\) pools are nonzero. There are five formal clean
labels: the two literal endpoints and three proper ones. The
headless \(a\) is formally clean (else \(1_a\in U_f\) locally,
contrary to \(q(1_a)\ne0\)) and is not \(1\). In particular \(a\)
may be zero.

Both \(q,Cq\) kill \(D_0\) by the actual terminal-zero \(M_7^0\).
Since \(1_a\in\mathcal W\) and \(q(1_a)\ne0\), the kernel of
\(q|_{\mathcal W}\) is precisely \(D_0\) and
\[
             (Cq)|_{\mathcal W}=a\,q|_{\mathcal W}.
\]
For any formally clean nonterminal \(\rho\ne a\), set \(Z_\rho=1_\rho\)
if headless; otherwise put
\[
 Z_\rho=1_\rho-\frac{B(1_\rho,w_\rho)}{B(w_\rho,w_\rho)}w_\rho .
\]
The local head denominator is nonzero, \(U_f\) is \(B\)-radical,
and \(Z_\rho\in\mathcal W,\ CZ_\rho=\rho Z_\rho\). The displayed
functional identity gives \(q(Z_\rho)=0\), hence \(Z_\rho\in D_0\).
There are exactly three such nonterminal formal labels: all three
proper if \(a=0\), otherwise zero and two proper. We do not infer
\(1_a\in D_0\) or assume its ordinary mass.

Write \(\beta_\rho>0\) for the fixed eight-node Lobatto masses and
\(P_\rho=G/[(x-\rho)G'(\rho)]\). The genuine eight-space
\(S_0=\mathcal P_6(c)+\mathbb R e_s\) models the full weighted
scalar form on those nodes: the degree-six polynomial products
have true integrals, and \(e_s\) is the literal terminal selector
of weight \(b_s=\beta_1=1/56\).
Its unit cardinal at \(\rho\ne1\) is \(P_\rho(c)-P_\rho(1)e_s\),
of norm \(\beta_\rho\). For \(m_\rho=B(Z_\rho,1)\) the construction
gives \(B(Z_\rho,Z_\rho)=m_\rho\). In \(D_0=S_0+F_6\) its \(S_0\)
part is \(m_\rho/\beta_\rho\) times that cardinal by the exact
scalar and terminal tests. \(F_6\) is isotropic and orthogonal
to \(S_0\). Hence \(m_\rho=m_\rho^2/\beta_\rho\). Zero would put
\(Z_\rho\) in \(F_6\), contrary to its formal independence on its
own block from \(U_f+\mathbb R w_\rho\).
Thus \(m_\rho=\beta_\rho\), and the *actual* lift is
\[
 Z_\rho+P_\rho(1)e_s=P_\rho(c)+u_\rho+wR_\rho(c)\in E_6,
              \qquad u_\rho\in U_f,\quad \deg R_\rho\le2.
\]

## 2. The complete signed numerical profile

Pair each block of the true terminal and the three lifted
cardinals with the raw \(q\). Each local \(U_f\) is killed,
\(q_s=0\), and the entire supported \(Z_\rho\) has \(q\)-read
zero. Thus
\[
 G\mu_q+S\mu_{qw}=0,\qquad P_\rho\mu_q+R_\rho\mu_{qw}=0 .
\]
Elimination gives \(GR_\rho-P_\rho S=0\) as a polynomial:
degree at most nine and eleven distinct headed zeros with
nonzero \(\mu_{qw}\). Therefore \((x-\rho)G'(\rho)R_\rho=S\).
Let \(J\) be the monic hull of the three earned nonterminal
labels. It divides \(G,S\) and has degree three. The case \(S=0\)
would confine \(\mu_q\) to seven roots, impossible with eleven
true zero moments. Thus \(S=\sigma J,\ \sigma\ne0\); set \(F=G/J\)
of degree four. The local earned equation at each shared root
is \(\mu_q(\rho)+\sigma J'(\rho)\mu_{qw}(\rho)/G'(\rho)=0\).
Since \(G'(\rho)=J'(\rho)F(\rho)\ne0\), this supplies the canceled
relation \(F\mu_q+\sigma\mu_{qw}=0\) there. Away from \(J\) divide
normally. In particular \(F(a)=0\) and no root of \(F\) is a head.

Every one of the eleven heads now has nonzero \(q\) pool, and
the only other nonzero \(q\) pool is at \(a\). Let \(K\) be the
simple monic hull of the eleven heads. For \(\kappa\ne0\), their
exact twelve-site Vandermonde kernel is
\[
 \mu_q(t)=\frac{\kappa}{[(x-a)K]'(t)}
       \ (t=a\text{ or a head}),\qquad
 \mu_{qw}(t)=-\frac{\kappa}{\sigma}\,
                      \frac{(F/(x-a))(t)}{K'(t)}\ (t\text{ a head}).
\]
The latter division is an exact polynomial quotient
before evaluation. Numeric terminal repetitions remain allowed.

## 3. Sharp ordinary difference and the rank-two/three split

Write \(\Delta=\mu_b-\mu_{\rm Lobatto}\) on the union of actual
and fixed clocks, and \(bw=\ell+qR,\ \ell\in U_r,\ \deg R\le3\)
as in the original Gram proof. Pairing the same terminal and
cardinals with \(b\) gives
\[
 G\Delta+S R\mu_q=0,\qquad
 P_\rho\Delta+R_\rho R\mu_q=0.
\]
Indeed the masses of the actual \(Z_\rho\) equal the fixed
\(\beta_\rho\); the \(e_s\) term has exactly the fixed \(\beta_1\).
The local \(bU_f\) and \(\ell\) pools are zero. Cancellation at
the three shared roots uses the second equation just as before,
so \(F\Delta+\sigma R\mu_q=0\) at every clock. Also \(R(a)=0\),
since \(\mu_{bw}(a)=0\) but \(\mu_q(a)\ne0\).

Thus \(\Delta\) is supported on the fifteen simple roots of \(FK\).
Its true ordinary zero moments through degree thirteen give
\[
              \Delta(t)=\eta/(FK)'(t)
                    \quad(t\in (FK)^{-1}(0)).
\]
There are three roots of \(F\) other than \(a\). They are headless
and not formally clean, hence their ordinary pool is zero
(if the label occurs, its unit is in local \(U_f\)). The fixed
Lobatto mass is positive, so \(\eta\ne0\) and all fifteen
difference masses are nonzero. In particular \(\mu_b(a)\ne\beta_a\).
At eleven heads compare the two formulas for \(\Delta\) to get
\(\eta=-\sigma\kappa (R/(x-a))(t)\). This latter polynomial has
degree at most two, hence is constant. **The actual pooled
ordinary-head multiplier is \(R=r(x-a)\), \(r\ne0\).**

Finally, off \(a\) every formal clean block has a nonzero positive
adjusted norm: at the three earned lifts it is \(\beta_\rho\),
and at clock \(1\) use the literal \(e_s\), which is orthogonal
to \(w_1\) and the radical. Every head has nonzero norm and the
local adjusted clean and head are orthogonal. These span the
entire local trace modulo \(U_f\), so the local radical there is
exactly local \(U_f\); the same is immediate at a headless
nonformal block. At \(a\), the only extra local direction is
\(1_a\), of norm \(\mu_b(a)\). Consequently
\(\dim\operatorname{rad}B|_V=3\) iff \(\mu_b(a)=0\), else it
is two. The argument assigns neither a sign nor an ordering
to any individual physical pair.

This provides three true nonterminal cardinal lifts and a
one-pole numerically supported signed fit, not a replacement
for actual chronological advance. The headless \(a=0\) case,
nonzero \(\mu_b(a)\) case and all remaining head counts remain
possible by the scope of this proof.


## Replay

`bash replay.sh` and `bash replay.sh direct` pin the marked
Gram and rank inputs and check the signed residue algebra and
moment budgets at independent rational model supports, including
a headed shared root in both possible placements of \(a\).
These arithmetic tests do not replace the characteristic-zero
mathematical proof or assert any such support is realized by
a tableau. No native compiler is used.
