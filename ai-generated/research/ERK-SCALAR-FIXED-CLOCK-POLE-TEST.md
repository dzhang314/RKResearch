# The scalar homogeneous RK pole test and a six-stage exclusion

**Fixed-clock theorem.** Let \(p\ge2\) and work over a field with \(p!\ne0\). Interpret order as equality of formal scalar jet coefficients. Fix \(p\) distinct abscissae in chronological order, with \(c_1=0\). Every \(p\)-stage explicit tableau of scalar homogeneous order at least \(p\) on these abscissae is among the finite candidates reconstructed below. The test does not decide feasibility for unspecified or repeated abscissae.

For the scalar rate \(a(t)=\tau/(1-\theta t)\), absorb the step size into \(\tau,\theta\), and define
\[
  P(\theta)\coloneqq\prod_{j=1}^p(1-\theta c_j),\qquad
  R(\tau,\theta)\coloneqq1+\tau\mathbf b^{\mathsf T}(I-\theta C-\tau A)^{-1}\mathbf1.
  \tag{1}
\]
The adjugate formula makes \(PR\) a polynomial of total degree at most \(p\), so order \(p\) determines it exactly:
\[
  PR=\left[P(\theta)\left(1+\sum_{\ell=1}^p
    \frac{\tau\prod_{k=1}^{\ell-1}(\tau+k\theta)}{\ell!}\right)\right]_{\deg\le p}.
  \tag{2}
\]
The series in parentheses is the exact response through degree \(p\).

For each \(i\ge2\) put \(\theta_i\coloneqq1/c_i\) and \(E_i(z)\coloneqq\prod_{j\ne i}(1-zc_j)\). Substituting \((\tau,\theta)=(\theta_i u,\theta_i)\) into (2) gives \(\theta_i^p u(u+1)Q_i(u)\), where
\[
 Q_i(u)\coloneqq \sum_{\ell=2}^{p}
    \frac{[z^{p-\ell}]E_i(z)}{\ell!}\prod_{k=2}^{\ell-1}(u+k).
 \tag{3}
\]
Indeed, the partial sum of \(P=(1-c_i z)E_i\) through degree \(d\), evaluated at \(\theta_i\), telescopes to \(\theta_i^d[z^d]E_i(z)\). There is no \(\ell=1\) term because \(\deg E_i\le p-2\), using \(c_1=0\).

At this pole the earlier stages have polynomial responses \(w_j=(1+\theta_i u\sum_{k<j}a_{jk}w_k)/(1-\theta_i c_j)\) for \(j<i\). The numerator of stage \(i\) is \(F_i=1+\theta_i u\sum_{j<i}a_{ij}w_j\). The paths through \(i\) split into this factor and a later-stage factor \(G_i\), so
\[
 (PR)(\theta_i u,\theta_i)=\theta_i u E_i(\theta_i) F_i(u)G_i(u).
 \tag{4}
\]
The tall equation makes all adjacent subdiagonal entries and \(b_p\) nonzero; the unique full paths then give \(\deg F_i=i-1,\ \deg G_i=p-i\). The earlier stages equal \(1\) at \(u=-1\) by the row sums. Thus \(F_i(-1)=0,\ F_i(0)=1\), so \(H_i=F_i/(1+u)\) is a degree-\((i-2)\) divisor of \(Q_i\) with \(H_i(0)=1\).

Try those divisors in chronological order: expand \(((1+u)H_i-1)/(\theta_i u)\) in the earlier \(w_j\), whose distinct degrees \(j-1\) make the row unique. Its leading coefficient supplies the next adjacent nonzero entry; evaluation at \(-1\) gives the row sum. Quadrature fixes \(\mathbf b\). Check the full scalar jets, not just (2): give \(X_k\) weight \(k+1\), truncate at weight \(p\), and compare
\[
 1+\sum_i b_i K_i\quad\text{with}\quad
 \exp\!\left(\sum_{k=0}^{p-1}\frac{X_k}{k+1}\right),\qquad
 K_i=\left(\sum_{k=0}^{p-1} X_kc_i^k\right)\left(1+\sum_{j<i}a_{ij}K_j\right).
 \tag{5}
\]
This exact check works with any width or repeated abscissae. The pole reconstruction does not: at larger width the numerator has undetermined terms, and at repeated clocks poles can coalesce.

## Six closed Newton–Cotes clocks cannot have homogeneous order six

No six-stage real explicit tableau of scalar homogeneous order at least six can use \(\{0,1/5,2/5,3/5,4/5,1\}\), in any chronological order. The exclusion holds in an open neighborhood of these five nonorigin abscissae, even if the clock near \(1\) moves.

**A nonzero row rules out terminal clock \(1\) at distinct clocks.** Write
\[
 B_i\coloneqq\mathbf b^{\mathsf T}A^i,\qquad
 Y\coloneqq I-C,\qquad \mathbf r^{\mathsf T}\coloneqq B_1-B_0Y,\qquad
 \mathbf d\coloneqq A\mathbf c,\quad \mathbf e\coloneqq AC^2\mathbf1,\quad
 \mathbf f\coloneqq A\mathbf d.
 \tag{6}
\]
Ordinary quadrature is exact through degree five. The row \(B_1\) integrates the weight \(1-t\) through degree four: for \(1\le k\le4\), the coefficient of \(X_0X_k\) is \(B_1C^k\mathbf1+B_0C^{k+1}\mathbf1=1/(k+1)\). Subtract the quadrature moment; \(k=0\) follows from \(A\mathbf1=\mathbf c\).

To prove \(\mathbf r\ne0\), suppose \(B_1=B_0Y\). On expanding (5), an ordered sequence of jet indices \((i_1,\ldots,i_m)\) contributes the tableau weight \(\mathbf b^{\mathsf T}\!C^{i_1}A\cdots AC^{i_m}\mathbf1\) minus its exact iterated integral. Call this difference the sequence's residual. For each terminal index \(j\ge1\), collect these residuals against the prefix monomials \(X_{i_1}\cdots X_{i_{m-1}}\) into a polynomial \(P_j\). A sequence ending in \(j-1,0\) has the same residual as its compression ending in \(j\), by \(A\mathbf1=\mathbf c\) and the corresponding identity \(\int_0^x 1\,dt=x\). These account for every sequence ending in zero except the single index zero, whose residual vanishes. Thus the total residual is \(\sum_j P_jW_j\), where \(W_j\coloneqq X_j+X_{j-1}X_0\). This change of variables fixes \(X_0\) and is triangular and invertible. At weight five only \(W_1W_2\) has two distinct positive terminal factors, and at weight six only \(X_0W_1W_2,\ W_1W_3\) do. Consequently the possible nonzero \(P_j\) at these two weights are
\[
 (P_1,P_2)=(-\epsilon W_2,\epsilon W_1),\qquad
 (P_1,P_2,P_3)=(\alpha X_0W_2+\beta W_3,-\alpha X_0W_1,-\beta W_1).
 \tag{7}
\]
At lower weights all \(P_j\) vanish. Reading the coefficients in (7) gives
\[
 (B_1-B_0Y)\mathbf e=2\epsilon,\qquad
 (B_1-B_0Y)AC^3\mathbf1=-2\beta.
\]
Thus \(\epsilon=\beta=0\). The terminal-two pair \(B_1C\mathbf e+B_0CA\mathbf e\) is \(1/40-\alpha\). But \(B_1=B_0Y\) gives its terms as \(1/90\) and \(B_2C^2\mathbf1-B_3C^2\mathbf1=1/72+\alpha\), yielding \(\alpha=0\).

All commutative prefix residuals now vanish, giving the palm moments \(B_iC^k\mathbf1=k!/(i+k+1)!\) for \(i+k\le5\). The pairs \(B_1C\mathbf d+B_0C\mathbf f=7/120\) and \(B_1C^2\mathbf d+B_0C^2\mathbf f=2/45\) split using \(B_1=B_0Y\): \(B_1C\mathbf d=1/40,\ B_1C^2\mathbf d=1/60,\ B_0C\mathbf f=1/30,\ B_0C^2\mathbf f=1/36\). Then \(B_1C\mathbf f=1/180\) and \(B_0CA\mathbf f=1/144\). The triple \(B_2C\mathbf d+B_1C\mathbf f+B_0CA\mathbf f=1/60\) gives \(B_2C\mathbf d=1/240\).

On the first five coordinates, \(\mathbf1,\mathbf c,C^2\mathbf1,\mathbf d,\mathbf e_5\) form a basis. The rows \(B_2,B_3,B_4\) on the middle three columns are \((1/24,1/60,1/120),(1/120,1/360,1/720),(1/720,c_2/720,0)\), with determinant \(c_2/62{,}208{,}000\ne0\); they vanish on \(\mathbf e_5\), and the first coordinate separates \(\mathbf1\). The rows \(g=B_2Y-3B_3,\ \rho=B_2-\tfrac12 B_1Y,\ \rho C\) kill the first four basis vectors by these moments. Since \(g\mathbf e_5=0\), its fourth entry \((B_2)_4(1-c_4)\), with \((B_2)_4=b_6a_{65}a_{54}\ne0\), gives \(c_4=1\) and \(\rho_4\ne0\). The row \(\rho(C-c_5I)\) kills the full basis, forcing \(c_5=1\). Then \(\rho_5=0\) forces \(\rho=0\), a contradiction.

Thus \(\mathbf r\ne0\). It annihilates all degree-four clock polynomials by the initial \(B_1,B_0\) moments, so \(r_6\ne0\) when the clocks are distinct: otherwise interpolate on the first five clocks to obtain \(\mathbf r=0\). Since \(r_6=-b_6(1-c_6)\), the last clock cannot be \(1\).

**Check the terminal pair.** Put \(x=c_5,\ y=c_6\), and define
\[
 F(t)\coloneqq\prod_{z\ne x,y}(t-z),\qquad
 I_0\coloneqq\int_0^1 F,\quad I_1\coloneqq\int_0^1 tF,\quad
 D\coloneqq I_0-I_1,\quad N\coloneqq yI_0-I_1.
 \tag{8}
\]
The exact quadrature moments give \(D=(B_1)_5F(x)\ne0\) and \(-N=b_5(x-y)F(x)\). The linear tail factor in (4) is \(b_5+(B_1)_5u/(x-y)\), so \(U=N/D\) is a root of \(Q_x\). In particular the polynomial
\[
  V(x,y)\coloneqq\sum_{k=0}^4 [u^k](720Q_x(u))\,N^kD^{4-k}
  \tag{9}
\]
must vanish. The exact script below checks the 16 ordered pairs with \(y\) interior at the Newton–Cotes knots; every value is nonzero. The two zero-denominator pairs already fail the tall guard and also have \(V=N^4\ne0\). The endpoint quartic also satisfies \(720Q_1(u)=v^4+\frac72 v^2+\frac{1773}{2000}>0\), \(v=u+\frac12\).

For openness the 16 nonzero evaluations persist. For the other four pairs, \(y\) is near \(1\). At \(y=1\), \(N=D\) and \((720Q_x)(1)=360 E_x(1)\), which contains the factor \(1-y\). Therefore \(V\) is polynomially divisible by \(y-1\). At the Newton–Cotes knots the four values of \(\partial_y V/D^4\), ordered by \(x=1/5,2/5,3/5,4/5\), are \(-88/5,-48/5,-48,76/5\). They prove the quotient stays nonzero nearby. Since \(y=1\) is independently excluded, the perturbed clocks are excluded as well. In fact, every distinct-clock width-six candidate lies on the proper algebraic hypersurface \(V/(y-1)=0\), since the quotient is not the zero polynomial. This does not exclude every six-stage tableau or every symmetric node set.

## Exact arithmetic replay

```python
from fractions import Fraction as F
from functools import reduce
from math import factorial

def mul(a,b):
    c = [F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c

def prod(fs):
    return reduce(mul, fs, [F(1)])

def integral(poly, shift=0):
    return sum((x/F(i+shift+1) for i,x in enumerate(poly)), F(0))

def quartic(clocks, x):
    e = prod(([F(1),-c] for c in clocks if c != x))
    q = [F(0)]*5
    for n in range(2,7):
        for k,v in enumerate(prod(([F(j),F(1)] for j in range(2,n)))):
            q[k] += F(720,factorial(n))*e[6-n]*v
    return q

c = [F(k,5) for k in range(6)]
assert quartic(c,F(1)) == [F(228,125), F(4), F(5), F(2), F(1)]
for x in c[1:]:
    out = []
    for y in c[1:-1]:
        if y == x: continue
        f = prod(([-z,F(1)] for z in c if z not in (x,y)))
        I,J = integral(f),integral(f,1)
        D,N = I-J, y*I-J
        q = quartic(c,x)
        v = sum(q[k]*N**k*D**(4-k) for k in range(5))
        assert v != 0
        out.append((str(y), str(N/D) if D else 'pole-at-infinity',
                    '+' if v>0 else '-'))
    print(str(x),out)

# The four limits for V/(y-1), divided by D**4 at y=1.
base = c[:-1]
want = [F(-88,5), F(-48,5), F(-48), F(76,5)]
for x,value in zip(base[1:], want):
    f = prod(([-z,F(1)] for z in base if z != x))
    I,J = integral(f),integral(f,1)
    D = I-J
    assert D != 0
    du = sum(k*qk for k,qk in enumerate(quartic(c,x)))
    dy = -F(360)*prod(((F(1)-z,) for z in base if z != x))[0]
    assert dy + I/D*du == value != 0
print('16 nonzero terminal evaluations and 4 nonzero derivative limits')
```

## Repeated clocks: excluding multiplicity three or more at order six

**Result.** A six-stage explicit RK tableau of scalar homogeneous order at least six over a characteristic-zero field has no abscissa of multiplicity three or more. This is a written reduction with an exact rational-polynomial replay. It does not exclude two doubled clocks, one doubled clock, or six distinct clocks.

### Confluent pole condition

Retain \(P\) and \(R\) from (1). The numerator has the path expansion
\[
 PR=P+\sum_{\varnothing\ne S\subseteq\{1,\ldots,p\}}
 W_S\tau^{|S|}\prod_{j\notin S}(1-\theta c_j),\qquad
 W_S=b_{i_k}a_{i_k i_{k-1}}\cdots a_{i_2 i_1}\quad(S=\{i_1<\cdots<i_k\}).
 \tag{10}
\]
In width \(p\), order \(p\) determines this numerator by the degree-\(p\) truncation of the exact rational-rate response times \(P\).

For a nonzero clock \(c\) occurring \(m\) times, evaluate (10) at \(\theta_c=1/c,\ \tau=\theta_c u\). Only paths visiting every occurrence of \(c\) survive, so \(u^m\) divides the value. The same coefficient telescoping as in the simple-pole case still gives \(\theta_c^p u(u+1)Q_c(u)\) with
\[
 Q_c(u)\coloneqq\sum_{\ell=2}^{p}
 \frac{[z^{p-\ell}]E_c(z)}{\ell!}\prod_{j=2}^{\ell-1}(u+j),\qquad
 E_c(z)\coloneqq P(z)/(1-cz).
 \tag{11}
\]
Only one factor is removed from \(P\), even if it repeats. Thus \(u^{m-1}\) divides \(Q_c(u)\).

For a zero clock of multiplicity \(m\ge2\), take \([\theta^p](PR)(\theta u,\theta)\) instead. A path omitting any zero stage loses a power of \(\theta\), so the same divisibility holds, with \(E_0=P\) in (2). The \(\ell=1\) term is absent because now \(\deg P\le p-2\).

### A tripled clock fixes an algebraic list of abscissae

Quadrature is exact through degree five. There must be at least four distinct clocks: with at most three including \(0\), a nonzero \(tP_2(t)\), \(\deg P_2\le2\), would vanish on the support. Testing it against \(1,t,t^2\) contradicts the shifted moment determinant \(1/43200\). Thus multiplicity at least four is impossible, and a tripled clock leaves exactly three other singleton clocks.

**Nonzero tripled clock.** Write the distinct clocks as \(0,a,b,c\) with \(c\ne0\) tripled, \(s=a+b,\ d=ab\). The vanishing polynomial \(t(t-c)(t^2-st+d)\) and its product by \(t\) have zero integrals. These two linear equations give
\[
 \Delta=10c^2-12c+3,\qquad
 s=s_N/\Delta,\quad d=d_N/(5\Delta),\qquad
 s_N=12c^2-15c+4,\quad d_N=15c^2-20c+6.
 \tag{12}
\]
Indeed if \(\Delta=0\), Cramer gives \(s_N=0\), then \(5s_N-6\Delta=2-3c\) gives \(c=2/3\), contradicting \(\Delta=-5/9\). Substitute \(E_c=(1-cz)^2(1-sz+dz^2)\) into (11). The constant term vanishes by quadrature, and
\[
 (720Q_c)'(0)
 =154+156[z]E_c+150[z^2]E_c+120[z^3]E_c
 = \frac{2T(c)}{\Delta},\qquad
 T(c)\coloneqq30c^4-120c^3+146c^2-66c+9 .
 \tag{13}
\]
Since \(u^2\mid Q_c\), \(T(c)=0\). If any clock equals \(1\), quadrature at \(\{0,1,a',b'\}\) gives \(a'+b'=1,\ a'b'=1/5\) by integrating \(t(1-t)(t-a')(t-b')\) and its product by \(t\). If \(c=1\), (13) is nonzero. If \(c\) is one of the interior clocks, reducing \(T(c)\) modulo \(c^2-c+1/5\) gives \(2c-1\), also nonzero. So no clock is \(1\).

**Zero tripled clock.** Let \(s,d,h\) be the three elementary symmetric sums of the nonzero clocks. Integrating \(t(t^3-st^2+dt-h)\) and its product by \(t\) gives zero. The condition \((720Q_0)'(0)=154-156s+150d-120h=0\) supplies a third linear equation. Their determinant is \(-1/6\); the solution is \(s=11/6,\ d=1,\ h=3/20\). Thus the three nonzero clocks are roots of
\[
 H(x)\coloneqq60x^3-110x^2+60x-9.
 \tag{14}
\]
Since \(H(1)=1\), no clock is \(1\) in this case either.

### The terminal run determines the first tail coefficient

Let \(B_i=\mathbf b^{\mathsf T}A^i\), \(r=B_1-B_0(I-C)\). From scalar quadrature and the \(X_0X_j\) coefficient, \(B_1\) integrates weight \(1-t\) through degree four. Consequently \(r\) annihilates all clock functions for these four distinct clocks. In particular \(r_i=0\) at every singleton. If the final stage were a singleton, \(r_6=-b_6(1-c_6)=0\) and the tall condition \(b_6\ne0\) would force clock \(1\), already excluded. The final stage therefore has the tripled clock \(c\), including the possibility \(c=0\).

Let \(k\in\{1,2,3\}\) be the terminal run of copies of \(c\), and let \(x\) be the preceding singleton clock (stage \(i=6-k\)). It is nonzero because stage one is the unique origin in the nonzero-tripled case, and all singletons are nonzero in the zero-tripled case. Also \(b_i\ne0\): otherwise the effective quadrature support has at most two nonzero clocks, so the same shifted degree-five Gram argument applied to \(tP_2(t)\) contradicts quadrature. This includes the case that the aggregate weight of the origin vanishes.

Use the simple pole at \(x\) and rescale \(u=(x-c)v\). Every later stage has clock \(c\), so its rational factor is \(\tau/(1-\theta_x c)=v\). Therefore the tail is a degree-\(k\) polynomial with coefficients \((B_j)_i\) at \(v^j\). It has nonzero leading coefficient by the tall path. After dividing by \(b_i\), the constant term is \(1\) and the linear coefficient is \(w=1-x\) because \(r_i=0\). Thus the quartic \(Q_x((x-c)v)\) must have a degree-\(k\) divisor with these first two coefficients.

### Three exact factor checks

Write the scaled quartic as \(\sum_{j=0}^4q_jv^j\). In the nonzero-tripled case use the scale \(720\Delta\); multiply \(E_x\) by \(\Delta\) before applying (11), giving \((1-cz)^3(\Delta-z(s_N-\Delta x))\). The singleton \(x\) satisfies \(5\Delta x^2-5s_Nx+d_N=0\). In the zero-tripled case the scaled quartic from (11) is directly
\[
 (xv+2)(xv+3)\big((xv)^2+(6x-2)xv+30x^2-31x+6\big).
\]
Put \(h_1=q_1-wq_0,\ d_2=q_2-wh_1,\ L=h_1-wq_0,\ K=q_3-wd_2\).

- \(k=1\): the divisor \(1+w v\) requires \(\sum_jq_j(-1)^jw^{4-j}=0\).
- \(k=2\): write the divisor \(1+w v+m v^2\). Its quadratic quotient starts with \(q_0,h_1,d_2-mq_0\). The last two product coefficients give \(K=mL\) and \(q_4=m(d_2-mq_0)\). Thus \(q_4L^2-d_2KL+q_0K^2=0\), without dividing by \(L\).
- \(k=3\): the linear quotient is \(q_0+h_1v\), so \(\sum_jq_j(-q_0)^j h_1^{4-j}=0\). Here \(q_0\ne0\) because the singleton weight is nonzero, and \(h_1\ne0\) since the quotient has degree one.

The following exact check finds the unit ideal on adjoining each of the three polynomials, both to (13) and the singleton quadratic, and to (14). This excludes all six tail cases over characteristic-zero fields. Positive characteristic is not part of the result. For doubled clocks the analogous highest-pole condition \(Q_c(0)=0\) is already an ordinary quadrature identity; more than this leading confluent term would be needed to address them.

```python
# Exact polynomial reduction and ideal-membership checks (SymPy, over QQ).
import sympy as S

c, x, z, v = S.symbols("c x z v")
D = 10*c*c - 12*c + 3
sN = 12*c*c - 15*c + 4
dN = 15*c*c - 20*c + 6
T = 30*c**4 - 120*c**3 + 146*c*c - 66*c + 9
xrel = 5*D*x*x - 5*sN*x + dN

# Nonzero tripled clock: D times E_x(z), hence D times the scaled quartic.
E = S.Poly((1-c*z)**3 * (D-z*(sN-D*x)), z)
Q = S.Poly(sum(E.nth(6-l) * S.prod((x-c)*v+j for j in range(2,l))
               * 720/S.factorial(l) for l in range(2,7)), v)

# Zero tripled clock: 720 times Q_x(x v).
H = 60*x**3 - 110*x*x + 60*x - 9
Q0 = S.Poly((x*v+2)*(x*v+3)*((x*v)**2 + (6*x-2)*x*v +
                               30*x*x - 31*x + 6), v)

def verify(base, Q, *variables):
    def gb(polys):
        return S.groebner(polys, *variables, domain=S.QQ, order="lex")
    G = gb(base)
    def red(F):
        return G.reduce(S.expand(F))[1]
    q = [red(Q.nth(k)) for k in range(5)]
    w = 1-x
    h = red(q[1]-w*q[0])
    d = red(q[2]-w*h)
    L = red(h-w*q[0])
    K = red(q[3]-w*d)
    tests = [
        sum(q[k]*(-1)**k*w**(4-k) for k in range(5)),
        q[4]*L**2-d*K*L+q[0]*K**2,
        sum(q[k]*(-q[0])**k*h**(4-k) for k in range(5))
    ]
    for k, test in enumerate(tests, 1):
        assert list(gb(base+[red(test)])) == [1]
        print("terminal run", k, "excluded")

verify([T,xrel], Q, x,c)
verify([H], Q0, x)
```

## Two nonzero doubled clocks with a terminal singleton

Over an ordered field, a six-stage explicit tableau of scalar homogeneous
order six cannot have two nonzero doubled clocks and a terminal singleton.
This does not rule out the case where the last clock is one of the doubles.

Keep \(\mathbf r^{\mathsf T}\), \(\epsilon,\beta\) from (6)–(7), and put
\[
 T\coloneqq A+C,\qquad \mathbf q\coloneqq A\mathbf c-\tfrac12C^2\mathbf1.
 \tag{15}
\]
In particular \(\mathbf r\ne0\). It kills scalar clock evaluations, so
its entries at singleton clocks vanish. The terminal singleton must be
\(1\) because \(r_6=-b_6(1-c_6)\) and \(b_6\ne0\). The other singleton
is \(0\). The doubled clocks \(x,y\) satisfy \(x+y=1,\ xy=1/5\) by
integrating \(t(1-t)(t-x)(t-y)\) and its product by \(t\).

Write \(x=c_5\), and let \(i<5\) be its other occurrence. At the pole
for \(x\), every surviving path visits both stages \(i,5\). Splitting
those paths at these two stages factors the numerator into a leading
\(u\), a prefix factor, a transfer factor, and a linear tail. The prefix
vanishes at \(-1\) by the same row-sum argument as in (4); the transfer
uses at least one edge, so it is divisible by \(u\). Hence the tail
divides \(Q_x(u)/u\). Substitution of \((1-z)(1-xz)(1-yz)^2\) in (11)
gives
\[
 720Q_x(u)/u=(u-1)\bigl(u^2+(6x-3)u+2\bigr).
\]
The quadratic discriminant is \(-31/5\), so the sole root in the
ordered field is \(1\). The tail is \(b_5+(B_1)_5u/(x-1)\), with
\((B_1)_5=b_6a_{65}\ne0\). Its root gives \(r_5=0\), and the clock-pool
sum gives \(r_i=0\) too. Thus \(\mathbf r\) is supported only at clock \(y\).

Reading coefficients in (7) yields
\[
 \begin{gathered}
 B_0\mathbf q=B_0C\mathbf q=0,\qquad
 B_0C^2\mathbf q=-\epsilon,\qquad B_0C^3\mathbf q=\beta,\\
 \mathbf r^{\mathsf T}\!T\mathbf1=\mathbf r^{\mathsf T}\!T\mathbf c=0,\qquad
 \mathbf r^{\mathsf T}\!TC^2\mathbf1=2\epsilon,\qquad
 \mathbf r^{\mathsf T}\!TC^3\mathbf1=-2\beta,\qquad
 \mathbf r^{\mathsf T}\!T\mathbf q=-3\epsilon .
 \tag{16}
 \end{gathered}
\]
For the two high clock powers, the new terms in \(B_2C^2\mathbf1\)
and \(B_0CAC^2\mathbf1\) are both \(\epsilon\); those in
\(B_2C^3\mathbf1\) and \(B_0CAC^3\mathbf1\) are both \(-\beta\).
The order-five pair gives \(\mathbf r^{\mathsf T}\!TA\mathbf c=-2\epsilon\).

The row \(\mathbf r^{\mathsf T}\!T\) is supported before stage 6.
On those clocks \(t^3=t^2-t/5\), so (16) gives \(\beta=-\epsilon\).
But the origin is a singleton with \(q_1=0\). On the other clocks
\(t^3=2t^2-(6/5)t+1/5\), so the \(\mathbf q\) moments give
\(\beta=-2\epsilon\). Hence \(\epsilon=\beta=0\).
Now \(\mathbf q\) is not the evaluation of a cubic: that cubic would
vanish at zero and its first three moments would vanish, contrary
to \(q_2=-c_2^2/2\ne0\) by the shifted moment matrix. The cubic clock
columns together with \(\mathbf q\) therefore span \(\ker\mathbf r^{\mathsf T}\).
Equation (16) makes this kernel \(T\)-invariant. It is also \(C\)-invariant
because \(\mathbf r\) has only one clock in its support. Thus it is
\(A\)-invariant. As it is five-dimensional and contains \(\mathbf1\),
nilpotence there gives \(A^5\mathbf1=0\), contradicting the tall condition.

## Equal-clock similarity for explicit affine Runge–Kutta tests

**Proposition.** Let \(A\) be strictly lower triangular and \(\mathbf c=A\mathbf1\). If \(S\) is an invertible lower-triangular matrix such that \(S\mathbf1=\mathbf1\) and \(S_{ij}=0\) whenever \(c_i\ne c_j\), then
\[
 A'\coloneqq S A S^{-1},\qquad
 \mathbf b'^\mathsf T\coloneqq\mathbf b^\mathsf T\!S^{-1}
\]
defines an explicit tableau with the same clocks and identical one-step maps on every time-dependent affine system. The system may be vector-valued, with arbitrary noncommuting coefficient matrices at different clocks.

Strict lower triangularity is preserved by lower-triangular conjugation. Clock support and row sums give \(S\mathbf c=\mathbf c\), hence \(A'\mathbf1=\mathbf c\). For \(y'=M(t)y+g(t)\), stack the stage evaluations in \(\mathbf K\), let \(\mathcal M\) be block diagonal with \(M(t_n+h c_i)\) at stage \(i\), and let \(\mathbf g\) stack the vectors \(g(t_n+h c_i)\). Acting on stages, \(\mathcal S=S\otimes I\) commutes with \(\mathcal M\) because its mixing is only among equal clocks. Also \(\mathcal S\mathbf g=\mathbf g\): on each mixed fiber the forcing vector is the same, and the mixing coefficients sum to 1. The same row-sum identity fixes the repeated initial value \(y_n\). Consequently, applying \(\mathcal S\) to the old affine stage equations gives the new equations with stage evaluations \(\mathbf K'=\mathcal S\mathbf K\). The step outputs agree because \(\mathbf b'^\mathsf T\mathbf K'=\mathbf b^\mathsf T\mathbf K\), with rows understood to act on stage blocks. Strict triangularity uniquely solves both sets of stage equations.

On a two-stage fiber \(i<j\), take the identity matrix except for the new row \(j\), \((1-t)e_i^\mathsf T+t e_j^\mathsf T\), with \(t\ne0\) over a field (or \(t\) a unit over a ring). It sends \(a_{ji}\) to \(t a_{ji}\) and \(b_j\) to \(b_j/t\), even if the two stages are not consecutive. Thus one can normalize either nonzero quantity to 1 over a field, but not independently normalize both: their product is invariant. Transformations on disjoint equal-clock fibers can be made together.

This is an invariant of affine test-system order, not of ordinary nonlinear rooted order. For example let \(a_{21}=a_{32}=1\) be the only nonzero taps and let \(\mathbf b=e_3\), so the second and third clocks equal 1. Using \(t=2\) gives rows \(a'_{21}=1\), \((a'_{31},a'_{32})=(-1,2)\), and \(\mathbf b'=(0,1/2,1/2)^\mathsf T\). The elementary weight of the tree with two order-two branches at its root is \(\mathbf b^\mathsf T((A\mathbf c)\odot(A\mathbf c))\), which changes from 1 to 2. Thus the affine preservation does not assert preservation of general nonlinear Butcher weights.

## Verification with several independent rate poles

The one-pole reconstruction above uses the width-\(p\) degree bound and distinct clocks. The following test is separate: it verifies scalar order for arbitrary width and clocks. It does not reconstruct a tableau or improve a stage bound.

### A substitution lemma

Let \(m\ge1\), and give \(X_j\) weight \(j+1\). Over any commutative unital ring, define
\[
 X_j\longmapsto \sum_{\ell=1}^m \tau_\ell\theta_\ell^j,\qquad
 h\coloneqq(m+1)^2.
 \tag{17}
\]
This substitution is injective in every weight \(r<h\). In weight \(h\) its kernel is generated by
\[
 D_m\coloneqq\det[X_{i+j}]_{0\le i,j\le m}.
 \tag{18}
\]

For injectivity, choose a monomial with nonzero coefficient whose multiset of indices has maximal sum of squares. Group its indices greedily: take the smallest unused \(j\) and group all copies of \(j,j+1\). If \(m+1\) groups are needed, their first indices are at least \(0,2,\ldots,2m\), already costing weight \(h\). Otherwise assign one pole label per group. The resulting output monomial specifies each group's cardinality and sum. The original group is the unique multiset minimizing the sum of squares for those data: two entries differing by at least two can be balanced to lower it. Any different source monomial contributing to this output therefore has larger sum of squares. Each index value belongs to just one group, so the selected output receives the chosen coefficient with factor \(1\), even over a ring.

At weight \(h\) the only monomial requiring too many groups is \(X_0X_2\cdots X_{2m}\). It occurs in \(D_m\) with coefficient \(1\): the identity permutation uniquely maximizes \(\sum_i(i+\sigma(i))^2\). After (17) the determinant vanishes, since the substituted Hankel matrix is a sum of \(m\) outer products (in the column expansion some pole label must repeat). Subtract the coefficient of the exceptional monomial times \(D_m\). The same support argument detects any nonzero remainder, proving (18).

### Scalar homogeneous and affine order

Apply (17) by taking the independent rate poles \(a(t)=\sum_\ell\tau_\ell/(1-\theta_\ell t)\). Over a ring with the required factorial invertible, these are formal Taylor tests; over the reals one may equivalently test parameters from an open neighborhood where the rates are regular at the starting point.

For the homogeneous problem, the tests are complete through order \(h-1\). At order \(h\), \(D_m\) is an actual direction in the abstract residual space: by canonical terminal compression that space in each weight at least two is the corresponding part of the ideal generated by \(W_j=X_j+X_{j-1}X_0\), \(j\ge1\). Setting all \(W_j=0\) gives \(X_j=(-1)^jX_0^{j+1}\), making (18) a rank-one determinant and hence zero. The one extra rate \(a(t)=t^m\) detects \(D_m\) at this grade, since it makes its Hankel matrix an antidiagonal identity.

For the affine problem, take initial value zero to test the forcing part, and use one independent forcing pole \(g(t)=\omega/(1-\psi t)\). After consistency, the weight-\(r\) forcing residual is
\[
 \sum_{j\ge1}(G_j+X_{j-1}G_0)P_j(X),\qquad \mathrm{wt}\,P_j=r-j-1,
 \tag{19}
\]
where \(G_j\) are the forcing jets. Substituting \(G_j=\omega\psi^j\), each positive power \(\psi^j\) separates the substituted \(P_j\). The greatest prefix weight is \(r-2\), so these tests detect all forcing residual coefficients through \(h+1\). This also gives the homogeneous response: shifting \(y\) by its initial value \(1\) identifies the homogeneous increment with the zero-initial-value forcing problem \(g=a\). Thus the formal affine test is complete through \(h+1\). The first blind forcing direction is \((G_1+X_0G_0)D_m\) at order \(h+2\); an arbitrary initial value also contributes the corresponding homogeneous part. The extra test \(a(t)=t^m,\ g(t)=t,\ y(0)=0\) detects it. The next section realizes these blind residuals with actual tableaux; neither assertion is a minimal-stage result.

In particular, **two rate poles verify homogeneous order through eight**, or affine order through ten with one forcing pole. Two poles plus \(a(t)=t^2\) also verify homogeneous order nine. By contrast one pole sees rank \(r-1\) at homogeneous weight \(r\ge2\): its image is exactly the degree-\(r\) polynomials in \(\tau,\theta\) divisible by \(\tau(\tau+\theta)\), spanned by the images of \(X_0^{r-j-1}W_j\).

## Realizing the blind directions with one fixed integer stage matrix

Use every rooted unordered tree of order at most \(p\) as a stage, ordered by size, with one stage per shape. Set \(A_{tu}\) to the multiplicity of \(u\) among the immediate branches of \(t\). This is a fixed nonnegative-integer strictly lower-triangular matrix. The output weights may vary.

The stage profile \(H_{v,t}\coloneqq(\Phi_v(A))_t\) counts root-preserving directed tree homomorphisms \(v\to t\): each child of the source root independently chooses an actual child of the target root, with multiplicities exactly as in the Butcher weight recursion. The image of any such map is a concrete ancestor-closed subtree of \(t\) containing the root. Let \(I_{u,t}\) count those concrete subtrees of shape \(u\), and let \(S_{v,u}\) count surjections onto a fixed representative of shape \(u\). Grouping by the image gives \(H=SI\). The matrix \(I\) is integer upper unitriangular because an image of the same order as the target is the whole target.

Postcomposition by \(\operatorname{Aut}(u)\) acts freely on the surjections onto \(u\): a permutation fixing the values of a surjection fixes every vertex. Thus the quotient by the size of this group is integral. At equal source and target orders a surjection is a rooted isomorphism, so the resulting matrix is lower unitriangular. In particular
\[
 H=TDI,\qquad T_{v,u}\coloneqq S_{v,u}/|\operatorname{Aut}(u)|,\quad
 D\coloneqq \operatorname{diag}_{u}|\operatorname{Aut}(u)|.
 \tag{1}
\]
This is an integral diagonal equivalence; the diagonal is not necessarily in invariant-factor order.

For any commutative unital ring \(R\), a prescribed list \(w\) is attained exactly when \((T^{-1}w)_u\) belongs to \(|\operatorname{Aut}(u)|R\) for every \(u\). Solve the coordinatewise divisibility equations and then back-substitute through \(I\); the kernel in those intermediate coordinates is the direct sum of the corresponding annihilator ideals. Equivalently, the cokernel is a direct sum of \(R/|\operatorname{Aut}(u)|R\). All lists are attained uniquely if and only if \((p-1)!\) is a unit: each automorphism group order divides \((|u|-1)!\) since the root is fixed, and the \(p\)-vertex bush has automorphism group order \((p-1)!\). Over a nonzero ring no fixed stage matrix with fewer stages can be universal for lists of this length, since a surjective linear output map remains surjective after reduction to a maximal residue field. This compares **fixed stage matrices for all lists**, not minimal realizations of one full series and not the ordinary ERK stage minimum. The exact-flow list itself may additionally require \(p!\) invertible.

### Actual tableaux for the pole tests

A canonical word with positive terminal index corresponds to a distinct rooted caterpillar: each prefix index counts the extra leaves at its spine vertex, and a positive terminal index makes the final spine vertex nonleaf. Choose one such word for each monomial in a desired prefix polynomial and prescribe the corresponding elementary-weight defect. All other rooted weights can be the exact-flow weights. Thus the formal first-blind directions in the existing pole proof are actually realized by explicit tableaux of unrestricted width. For the homogeneous direction, use \(D_m\) written in the terminal-compression ideal. For the affine direction prescribe the prefix \(D_m\) on terminal index \(1\); the forcing residual is \((G_1+X_0G_0)D_m\), and the homogeneous part is \((X_1+X_0^2)D_m\). Both vanish on the specified pole family. Formal realization at a paid grade uses the factorial for that grade. This proves sharpness for actual tableaux, without a fixed-width assertion.

For the one-pole fixture, the eight stages have branch lists `[], [0], [0,0], [1], [0,0,0], [0,1], [2], [3]` in zero-based indices. With \(\mathbf b^\mathsf T=(9,1,20,6,1,-25,11,1)/24\), the eight elementary weights scaled by \(24\) are \((24,12,8,4,6,-21,26,1)\). Only the two fourth-grade caterpillar weights have defects, \(-1\) and \(+1\). The scalar jet through order four has just \(X_0X_2-X_1^2\) at order four. It vanishes with one rate pole, becomes \(\tau_0\tau_1(\theta_0-\theta_1)^2\) with two, and equals \(-1\) for \(a(t)=t\). The tableau has ordinary and scalar homogeneous order exactly three; it has order exactly four **on the one-pole family**, since its constant-rate fifth coefficient is zero rather than \(1/120\) in characteristic zero.

The [exact replay](erk5-scalar-homogeneous-replay.py) checks these identities using the same scalar jet recurrence as the earlier example and reuses the [canonical tree generator](canonical-rk-realization/minimal_check.py).
