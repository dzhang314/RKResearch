# Original real DIRK14 M6 (2,2): the headed reverse-core origin at twelve/thirteen heads

**Exact scope.** The setting is real ordinary order 14, width 19, full \(E_{11}\), actual \(M_6\) double gain \(E_7\to E_8\), actual \((k,z)=(2,2)\), nonzero numerical pools of both \(q,bw\), saturated \(f_5=4\), and genuine \(w\in F_4\). Let \(m\in\{12,13\}\) be the number of distinct head labels. This note gives necessary actual profiles for the residual headed origin with the second reverse axis \(e\) at clock zero. Its polynomial residual formulas hold even if the true \(d\) shares clock zero. The literal three-row classification further assumes \(d\) is supported at a different clock. No residual or width exclusion is claimed.

## 1. A measured nonzero origin anomaly and an exact residual polynomial

Use the [higher-head cube test](../dirk14-m6-two-two-live-bw-twelve-thirteen-head-anomaly/README.md), in particular the version of its denominator-free localization **before** proving zero anomaly at the origin. By the [true common-root result](../dirk14-m6-two-two-live-bw-no-extra-common-roots/README.md), \(t=13-m\) and \(J\) the monic hull of the \(t\) proper formal cleans give coprime \(f=D/J,g=P/J\), with \(\deg f=6-t,\ \deg g\le2-t\). The head hull \(K\) is monic simple and every actual head has \(\sigma(\{r\})=U/K'(r)\ne0,\ U\ne0\). Here \(\sigma\) is the original sharp signed numerical measure; \(\mu_{bw}=\lambda g\sigma,\ \mu_{bw^2}=-\lambda f\sigma,\ \lambda\ne0\). The actual cube anomaly
\[
     \Psi=g\mu_{bw^3}-\lambda f^2\sigma
\]
is supported only on 0 and the formal proper label \(a\) when \(t=1\), or just 0 when \(t=0\). This is the literal \(bU_f\subset\mathbb Rd\) origin-lift argument of that proof with no assumption on the reverse core at origin.

Necessarily \(\Psi(\{0\})\ne0\). For \(t=0\), otherwise the global \(\Psi=0\) would make the proved rational interpolation contradiction apply. For \(t=1\), the zeroth moment of \(\Psi\) is zero from the actual cube moments \(0,1\) and \(\deg f^2=10=m-2,\ \deg g\le1\), so vanishing at origin would also force vanishing at \(a\), giving that same contradiction. In this case \(\Psi(\{a\})=-\Psi(\{0\})\ne0\), so the actual proper formal \(a\) is headed as well. At either exceptional label the calculated anomaly thus cannot be supplied by an unheaded placeholder.

For each actual head \(r\), define \(V_*(r)=\mu_{bw^3}(\{r\})/(\lambda\sigma(\{r\}))\), with no division by \(g(r)\). The unique interpolant \(V_*\) of degree at most \(m-1\) has degree at most \(m-3\) by the two actual cube moments and the sharp leading Lagrange identity. Put \(K_*=K/(xJ)\), which is now an exact monic division because all labeled exceptional points are actually headed. We have
\[
  g V_*-f^2=A K_*,\quad A\ne0,\qquad
  \Psi(\{r\})=\frac{\lambda U A}{(xJ)'(r)}
  \quad(r \text{ a root of }xJ).
\]
Indeed outside \(xJ\) the actual anomaly is zero and all \(\sigma\) weights are nonzero, so the polynomial \(gV_*-f^2\) has all the \(12-2t\) actual roots of \(K_*\). Its degree is at most \(12-2t=2\deg f\); it is nonzero by the actual measured origin term. The derivative formula follows from \(K=xJ K_*\) at each of the exceptional roots. It includes \(g(0)=0\) or \(g(a)=0\), and does not assume a finite division at such a clock.

At each root \(r\) of the missing fixed \(f\), the [actual weighted numerator](../dirk14-m6-two-two-live-bw-no-extra-common-roots/README.md) pays
\[
        K_*(r)=\frac{\lambda U\,g(r)^2}{rJ(r)\,\beta_r f'(r)}\ne0 ,
\]
where \(r\) is distinct from 0 and from every \(J\) root. If \(\deg g\le1-t\), comparing the leading degree already gives \(A=-(\operatorname{lc}f)^2\). In the subcase \(t=0\) and \(g\) constant, comparison also gives \(\sum_{K_*(x)=0}x=6\) because \(f=D\) has leading two coefficients \(429,-1287\), and \(\deg gV_*\le10\). These are actual nonzero polynomial and numerical clock restrictions, not an assertion that the reconstructed head roots all have to lie in \([0,1]\).

## 2. The isolated origin axis has exactly three physical coordinates

Assume the original \(d\) is **off** numeric origin. The local trace at 0 is \(\operatorname{Ann}e|_0\) on the entire genuine raw block, because \(e\) is the only reverse axis there. Since \(bU_f\subset\mathbb Rd\), all \(U_f\) entries are zero on each actual \(b\)-live raw at 0. Let \(L\) be the actual raw set with \(b_i\ne0\) in the block and \(G_0\) the remaining raw set with \(b_i=0\). In that block the local pure \(U_f\) is exactly the local trace vectors supported on \(G_0\): each such vector is radical for the true ordinary form on \(V\), and its radical is precisely \(U_f\). Thus its local dimension is \(|G_0|-\epsilon\) where \(\epsilon=1\) if \(e\) is nonzero on \(G_0\) and 0 otherwise. This equality is about actual raw support, not about a numerical pool.

The actual local unit is independent of the local \(U_f,w\) at origin (test the literal first row) and the origin is genuinely headed. Thus the whole local trace has dimension \(|G_0|-\epsilon+2\). It also has dimension \(|G_0|+|L|-1\) as an actual single hyperplane. Consequently \(|L|=3-\epsilon\). On these \(b\)-live rows its trace is spanned by the actual \(1,w\); the restriction has rank two because its kernel is precisely that local \(U_f\). Write \(B_k=\sum_{c_i=0}b_i w_i^k\). Always
\[
     (\lambda\sigma(\{0\}))\Psi(\{0\})=B_1B_3-B_2^2\ne0.
\]
To see this without dividing by \(B_1\), use \(B_1=\lambda g(0)\sigma(\{0\})\) and \(B_2=-\lambda f(0)\sigma(\{0\})\). If the nonzero-amplitude raw contributions are all from one common \(w\)-value, then \(B_1B_3-B_2^2=0\); repeated numerical zeros in the residue sum cannot manufacture a nonzero moment.

* If \(\epsilon=1\), there are exactly two actual ordinary-live raw rows at zero, at distinct amplitudes by rank two. The literal raw origin has \(w=0\), so it cannot itself be live: otherwise there is just one nonzero amplitude contributing above, contrary to the determinant. The actual \(e\) coefficient at the literal raw origin is nonzero, because otherwise its axis would belong to the trace supported on \(G_0\), hence to \(U_f\), and would violate vanishing of every \(U_f\) at the literal origin. Moreover \(e\) restricted to \(G_0\) is **supported only at literal raw1**: its kernel is exactly the local \(U_f\) on \(G_0\), contained in the kernel of evaluation at raw1, so the two nonzero functionals are proportional. The other two ordinary-live raw amplitudes must be both nonzero as well as distinct by the same determinant. Since \(e\) annihilates their real \(1,w\) traces together with raw1 of amplitude zero, both of their \(e\) entries are nonzero.
* If \(\epsilon=0\), all the actual ghost-coordinate axes of the block belong to \(U_f\), so the literal origin is one of three ordinary-live rows (its axis cannot be in \(U_f\)). Its amplitude is zero. Among the two others, a zero or equal amplitude again would make the determinant zero. Thus the three true amplitudes are distinct \(0,u,v\), with the latter two nonzero, and the actual \(e\) annihilator of their two independent \(1,w\) columns has all three coefficients nonzero.

In both cases the exact support of \(e\) is a genuine three-raw-row numeric-zero block including literal raw1, with distinct amplitudes \(0,u,v\); the two later rows are ordinary-live and the raw1 weight is allowed to vanish. \(U_f\) vanishes on all three raw coordinates (either they are live or the coordinate is literally raw1). Also \(e(w^2)\ne0\) by the Vandermonde determinant on the three distinct amplitudes. Any additional zero-clock raw positions are true ordinary-zero axes with \(e=0\) and so are genuine \(U_f\) axes; \(w=0\) there by its original Euclidean gauge. No claim is made that this original clock block has an actual coordinate algebra.

Consequently the true \(w^2\in E_8\) lies outside \(V=\operatorname{Ann}U_r\). It furnishes the original new direction \(E_8=B_8+\mathbb R w^2\), since the genuine spine \(B_8=E_7+C E_7\) is dimension 15 in \(V\) while actual \(E_8\) is 16. This statement requires the verified isolated origin case; \(E_8=B_8\) was never assumed.

## 3. At twelve heads the proper companion is also a genuine live pair

If \(m=12\), the one proper formal label \(a\) has nonzero anomaly from §1 and lies off \(e\), so its actual local trace is full or is the genuine \(d\)-only doubled class of the saturated proof. Its two actual live ordinary **classes** have different head amplitudes because \(U_f\) is zero on live classes. Both are nonzero: using the same denominator-free identity
\[
     (\lambda\sigma(\{a\}))\Psi(\{a\})=B_1B_3-B_2^2
\]
at this block gives the product of its two nonzero ordinary class masses, the two amplitudes and the squared amplitude difference. Thus this companion is not a literal clean class just from being a formally clean label. One class may have two true physical copies if \(a\) is the actual \(d\) clock.

## 4. Exact replay and scope

Both stdlib modes verify the two pinned original mathematical parents and check the completeness of the exceptional residue quotient/cancellation, and the exact two-class determinant identity on rational controls. The universal identities and the physical hyperplane counts are proved above; no check of finite approximations substitutes for them. The next missing issue is actual original chronological compatibility of the three-row origin with the ordinary missing-weight samples. If \(d\) shares numeric origin, the literal three-row support argument does not apply; the polynomial residue and proper companion assertions still do.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~
