# No late dead row with a live reflected sixth cubic and nonzero diagonal

**Scope.** Real ordinary DIRK14 of width twenty, with twelve dead positions, a live literal forward origin, the eight pinned Lobatto live clocks \(\{0,1\}\cup S\), and all dead clocks among \(\{0\}\cup S\). Let \(a\) be the first proper weighted forward row, and \(\delta_a\) its actual diagonal. Suppose \(f_5^-=3\) and the reflected cubic \(v\) is nonzero at **each of the six weighted proper rows**. If \(\delta_a\ne0\), then \(i_a\ne14\). There can be dead rows at forward numerical zero; no upper bound on their individual reflected cubic reads is used. Neither the zero-diagonal case nor any unconditional stage bound is claimed.

## Three paid comparisons on the actual cut

Suppose \(i_a=14\). There are no later dead rows. In reflection the literal zero seed, five proper seeds at \(I=1-(S\setminus\{a\})\), and \(r=1-a\) occur consecutively, with no interposed raw. Use \(g_-=b\), \(Y=1-C\), and \(N=A^\mathsf T\) in reflected chronological order. Let \(c\ne0\) be the first normalized cubic scale \(i_1^3/6\), and use \(H_t=v_{i(t)}/(c b_t)\) at proper forward \(t\). In reflected coordinates let \(h\) be the degree-five fit on \(0,I\) with \(h(0)=0,\ h(i)=H_{1-i}\). Denote the free last value among the five by \(H\). All six actual \(H_t\)'s are nonzero. The cyclic sixth has the basis \(v\mathcal P_3(Y)+\mathbb Rw\), by dimension five and the four distinct active advances.

**Pay a scalar-strict seventh.** Put \(P_S=\prod_{t\in S}(X-t)\), and let \(p_j\), \(j=0,1\), have degree at most six, zero at \(0\), and
\[
              p_j(t)=\frac{t^j}{b_t H_t P_S'(t)}\quad(t\in S).
\]
On the dead sites put \(f=p(C)\mathbf1\) for \(p=\alpha p_0+\beta p_1\), and on the weighted sites put \(f=0\). The four \(v\mathcal P_3\) tests vanish by true block zero totals (§15.1) and the constant/affine cofactor on the six proper labels. At numerical zero the imposed read is zero. Choose \((\alpha,\beta)\ne(0,0)\) also giving the one \(w\)-pairing. The live-origin dead seam (§1) makes this \(f\) a genuine seventh. Thus \(e=f-p(C)\mathbf1\) is a true \(E_7^+\), zero strictly before \(a\) and with current read \(-p(a)\).

The genuinely pure eighth \(\psi=Ae+(Jp)(C)\mathbf1\) is scalar \(Jp\) on the entire strict cut. Its weighted line is \(G=J(XP_S)\): the eight scalar nodes, the literal forward origin and the six paid moments leave just one dimension, and the genuine \(-\Delta^+(XP_S)=G(C)\mathbf1\) supplies it since \(XP_S(C)\mathbf1\) is supported on the literal terminal and \(Ae_{20}=0\). The checked \(G(a)\) is nonzero.

If \(p(a)=0\), then \(\alpha+\beta a=0\), and \(p(t)\) is a nonzero multiple of \(1/[b_t H_tP_{S\setminus\{a\}}'(t)]\) off \(a\). Also \(\psi(a)=Jp(a)\); hence the compensated weighted difference \((Jp)(t)-G(t)(Jp)(a)/G(a)\) is zero at \(a\). Its \(v\) and \(Cv\) tests use only the five off-\(a\) proper labels. These are exactly §18.59's **second** no-late norm (constant column with \(p(a)=0\)); the old projected two-column determinant is then zero. It needs neither a zero cubic at weighted \(a\) nor the old first norm in this case. The existing 720-role unit \(65374\) excludes it. Thus \(p(a)\ne0\).

**Pay the reflected sixth commutator.** Set \(P_I^0=Y\prod_{i\in I}(Y-i)\), \(A_5=[Y^5]h\), \(B_4=[Y^4]h+A_5\sum_{i\in I}i\), and \(Q=A_5Y-B_4\). The fit \(p_Q=Qh-A_5^2P_I^0\) has degree at most four. If \(A_5=B_4=0\), then \(h\) is anchored cubic. The genuine fourth \(Nv/c-\Delta^-(h)\) has seed-divided reads \(Jh\) on the five matching proper rows, so \(Jh=(\lambda+\mu Y)h\) on five distinct nonzero nodes and identically. Its lowest coefficient forces \(\lambda=0\) and \(h\) is a nonzero monomial. For a normalized monomial \(h_0\) of degree \(m=1,2,3\) matching the first four proper seeds, put \(u=h_0(Y)g_- -v/c\). The genuine fourth \(Nu-Yu/(m+1)\) and fifth \(N(Yu)-Y^2u/(m+2)\) already vanish on those matching rows by causality. The first two/three active labels detect their entire respective cyclic bands, hence both vanish globally. Some dead \(v\)-read is nonzero by block zero totals and a nonzero weighted read. Thus \(u\ne0\); its first nonzero row has nonzero reflected clock (the literal reflected origin is the only zero). Its one diagonal cannot have both prescribed values. This also excludes the removed monomial profiles of §18.59 using their exact first-four recoveries.

For \(Q\ne0\), \(Q(Y)v/c-p_Q(Y)g_-\) is true \(E_4^-\) and vanishes through the five proper seeds and literal zero. The true sixth commutator \((YN-NY-N^2)\) on it pairs with \(e\) only at the current physical row, giving
\[
 \delta_a^2 p(a) \big[Q(r)H_a-p_Q(r)\big]=0.
\]
Here \(b_a\ne0\) is an omitted common scalar factor; the diagonal of the commutator is \(-\delta_a^2\). Hence \(H_a=T/D\), where \(D=Q(r)\), \(T=D h(r)-A_5^2 P_I^0(r)\). If \(A_5\ne0\), \(D=0\) would make \(p_Q(r)\ne0\) since \(r\notin\{0\}\cup I\); if \(A_5=0\), then \(B_4\ne0\) so \(D\ne0\) directly. Also \(T\ne0\) by the actual nonzero \(H_a\). Their degrees in \(H\) are at most one and two.

**Use the eighth without throwing away the actual diagonal.** Write the actual weighted read of \(\psi\) as \(\gamma G\), without conflating it with \(Jp(a)\). Its three paid pairings with \(v\mathcal P_2\) now force
\[
  \det\left[
    \sum_{t\in S} b_t H_t t^j\,\big((Jp_0)(t),(Jp_1)(t),G(t)\big)
       \right]_{j=0,1,2}=0.
\]
Indeed at each proper \(t\) the sum of the dead reads of \(v\) is \(-v_{i(t)}\) and \(\psi\) is strictly \(Jp(t)\) on all those dead rows. Numerical zero is invisible to both readings; the literal reflected zero has \(v=0\). A nonzero \((\alpha,\beta,\gamma)\) therefore gives a column dependence. Expanding on three distinct observation sites and two distinct interpolation labels shows that the exponents \(e_H,e_a\) of \(H,H_a\) are each in \(\{-1,0,1\}\). Substitute \(H_a=T/D\) and clear the common nonzero \(HTD\); each summand now has a factor \(H^{1+e_H}T^{1+e_a}D^{1-e_a}\), of degree at most six. Only the four already recovered nonzero seed cubes occur as remaining parameter denominators.

## Exact arithmetic

Use the monic first-four profile, exact monomial deflation and actual dense fifth of §§18.24, 18.44 and 18.59, in the same 720 ordered proper-seed roles. The accompanying in-memory replay imports the historical §18.59 runner rather than duplicating these bodies, and leaves its original stdout lines unchanged. It checks the leading coefficient of the actual fifth quadratic in the degree-six finite-free algebra, then reduces the degree-six determinant in the resulting monic quadratic. The norm of a linear remainder \(u+vH\) for \(H^2+c_1H+c_0\) is \(u^2-c_1uv+c_0v^2\), followed by the old degree-six norm. At the pinned split \(100931\) the products for leader, \(D,T,H\), and the determinant are \([95113,66115,81964,97244,41319]\). The inherited monomial products are \([13439,37925]\); the old second no-late norm is \(65374\). The split unit lift of §13 proves the contradiction in the real coefficient algebra. The \(D,T,H\) norm checks are surplus guards: the proof already showed all three are nonzero at every actual candidate.

This does not exclude an active weighted sixth with actual \(\delta_a=0\). In that case the commutator cannot supply \(H_a=T/D\).


For six forward active labels in the fully shared live-origin case, the [position-free proof](DIRK14-SEVEN-SHARED-BOTH-SIX.md) is stronger. This determinant is retained for its other forward-support and shared-label scopes.

From the repository root, run `python3 -B ai-generated/research/dirk14-no-late-six-weighted-nonzero-diagonal-replay.py ai-generated/research/dirk14-six-proper-current-repeat-replay.py`.
