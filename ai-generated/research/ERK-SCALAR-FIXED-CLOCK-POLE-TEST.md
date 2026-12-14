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
