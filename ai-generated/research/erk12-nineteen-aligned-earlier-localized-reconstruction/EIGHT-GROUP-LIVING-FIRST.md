# ERK12: three primitive columns rule out the eight-group living-first chart

**Scope.** In the real ordinary order-twelve width-19 earlier-localized aligned chart, retain the hypotheses of the [invariant-third raw-head ledger](INVARIANT-THIRD.md):
\[
 (f_3,f_4,f_5,f_6)=(2,4,5,7),\quad
 F_3\subset U,\quad \dim U=3,\quad F_4=U+\mathbb Rw,\quad
 F_5=U+wP_1(C).
\]
Here \(U\) is clock invariant, \(F_5,F_6\) are wholly raw, there is no clock-local sixth spill (\(U_{\rm loc}=U\)), and there are seven distinct living stages including the literal origin. Thus the living clocks are the Lobatto nodes. Use \(Y=I-C,\ bA=bY,\ h=2bYA-bY^2\) and the genuine localized \(\sigma\in L_3\), with \(L_5=hP_3(C)+\mathbb R\sigma=\operatorname{Ann}(E_6)\), \(hE_9=0,\ \sigma E_8=0\). The latest supported site \(p\in\{16,17\}\) is raw at a clock other than one, with \(h_p\ne0\).

This proof covers **eight effective head labels (none missing)** and the **two active nonliving missing-label charts** of the [adjoint-cut note](NONLIVING-ADJOINT-CUTS.md), whether the missing label is the numerical pole or not. It uses the living-first prefix; the missing-first case was excluded separately. No unrestricted stage bound is asserted.

**Strategy.** Three advances supply \(T,CT,C^2T\) already in \(E_6\), all vanishing through position ten. Their first subsequent nonzero read forces a repeated zero clock, fixing a quartic from the terminal profile. Two further advances then leave just one raw class to cancel a living moment matrix of rank two.

## Common ingress

Count the literal opposite pair \(q,p\) once, with common reads and aggregate coefficients. A living \(q\) keeps its copied raw \(p\) in the living group. The shared ledger gives three raw core indicator groups spanning \(U\) and eight further raw groups of distinct numerical labels with nonzero aggregate \(h\). They are either all regular (\(w\ne0\)), or seven regulars and the active omitted group (\(w=0\)). Use the gauge \(w=0\) on the core. The literal origin and the other living groups also have zero head read.

For clarity, in the no-missing case the shared literal-pole proof applies since there is no exceptional label. After grouping there are eleven raw groups. The shared one-contributing-class proof gives exactly one with nonzero \(h\)-sum at each of the eight effective labels. There is no other eligible label by the head count. The other three groups thus have zero \(h\)-sum; their indicators lie in \(U_{\rm loc}=U\) and form its basis. This does not presume any polynomial fit for the eight head values.

In both cases the first proper living receiver is at 8, with three regular predecessors besides the origin and three core representatives. In the active missing cases this is the shared first-receiver conclusion. In the no-missing case the receiver has an order-six normalized predecessor, hence at least seven predecessors. It is before \(p\) since it has five later living stages. The [fourth-regular factor](MISSING-PROPER-CLOCK.md) rules out four preceding regulars: its three-row identity and factor use only their actual nonzero head reads and the affine core taps from \(AU\subset F_5\), not a global polynomial fit. One may interpolate the four distinct reads for the notation of that proof. Thus seven predecessors are necessary and sufficient in this count. The three core taps vanish by \(AU\subset F_5\); the three regular clocks are nonzero and all three taps are nonzero, since otherwise the degree-five rule would use at most the origin and two proper labels (test \(X\) times a squared quadratic hull). The restricted \(E_4\) is full on the seven predecessors by the three indicators and scalar interpolation on the other four labels. The order-six predecessor is therefore aligned: its first reflected residual kills \(E_4\). Its last regular is at the receiver clock by alignment and strictness.

Divide the matrix and the clocks by the first proper living clock \(x\); write \(A,C,c\) for the normalized quantities below but keep the **original** \(b,h\). Scaling does not change the true profile spaces. The first three regular labels are \(a,b_*,1\) with \(a+b_*=1,\ ab_*=1/5\); the first living quadrature on \(0,a,b_*,1\) has taps \((1,5,5,1)/12\), by the degree-five scalar rule.

Positions 9 and 10 are new raw representatives, and the four later proper living groups have nonzero aggregate \(h\). Indeed the shared second adjoint cut uses only distinct active raw groups and their zero \(\sigma\)-sums. If a proper living group from the second onward had zero \(h\)-sum, that group alone would give the forbidden degree-four reflected rule on at most four later living donors. If four of the five new raw groups were later than the second proper receiver, their labels could interpolate away that receiver's four \(h\)-moments, giving the same contradiction. This uses neither the tight 9/10 elimination nor the late raw deletions.

## Eight-node coordinates

Let \(H\) be the monic hull of the eight raw labels outside the core. At these groups write
\[
                    m_s=\frac1{\bar h_s H'(s)}
\]
using the aggregate \(\bar h_s\). Set \(m_s=0\) on living groups even where the numerical label repeats. At noncore positions
\[
  w_s=m_s R(s),\quad \deg R\le1;\qquad
  w_s^2=m_s P(s),\quad \deg P\le5;\qquad
  f_s=m_s G(s),\quad \deg G\le3\quad(f\in F_6).
\]
These follow directly by barycentric interpolation: \(h\) kills the marks of \(w,w^{\odot2},f\) through degrees \(5,1,3\), respectively, and core sums vanish. In particular \(P(s)=R(s)w_s\) on the eight groups. We may rescale \(m\) by a common nonzero factor, rescaling all the multipliers inversely.

Put \(p_*(X)=X^2(X-1)(2X-1)\). Scale \(w\) so \(w_a=p_*(a)\). The first living rule has zero reads of \(Aw,ACw\), hence \(w_{b_*}=-(b_*/a)w_a=p_*(b_*)\), and the regular read at 1 is \(5(b_*/a-1)w_a=1/5\).

## Three simultaneous primitives

Put \(J(X)=X^2(X-1)^2,\ V(X)=(1,X,X^2)\) and \(E=(1,1/2,1/5)\). Form a three-column input \(D\), zero on the core and elsewhere
\[
                   D_s=(JV)'(s)+10(s-1)w_s E .
\]
Its columns have grade at most five and scalar models \((JV)'\); clearing the core subtracts pure columns from \(U\subset F_4\). When \(w_s=p_*(s)\), differentiation gives
\[
       D_s=2s(s-1)(5s^2-5s+1)\,(2s-1,s,s).              \tag{1}
\]
Thus \(D\) vanishes through position 8, including both stages at 1. Write \(T_j=AD_j\), \(j=0,1,2\). Off the core their actual reads are
\[
                  (T_j)_s=J(s)s^j-m_s G_j(s),\qquad \deg G_j\le3.
\]
The input \(D_1-D_0/2\) has grade at most four because the head term cancels. Its advance has an affine error multiplier on \(w\), determined by its zero reads at \(a,b_*\):
\[
          (T_1-T_0/2)_s=J(s)(s-1/2)-w_s(s-1)/2 .
\]
Equality on the eight raw groups therefore gives
\[
                         G_1-G_0/2=(X-1)R(X)/2.         \tag{2}
\]

Let \(t,u\) be the raw labels at 9,10. Strictness gives zero advances through 9. Thus \(G_2-G_1/2-X(G_1-G_0/2)\), of degree at most three by (2), vanishes at \(a,b_*,1,t\) and is zero. Hence \(T_2-T_1/2=s(T_1-T_0/2)\) off the core. The zero first difference at \(t\ne1\) gives \(w_t=p_*(t)\). At \(u\) the three advances are a multiple of \((2t-1,t,t)\) by strictness and (1). On this vector the two differences are \(t/2,1/2\), so \(u\ne t\) forces the multiple to vanish.

Now \(G_1-XG_0,\ G_2-XG_1\) have degree at most four and vanish at \(a,b_*,1,t,u\). Thus \(G_j=X^jG_0,\ \deg G_0\le1\). Equation (2) forces \(R\) to be a nonzero multiple of \(X-1/2\). Rescale \(m\) as above to get
\[
                    R=X-1/2,\qquad G_0=(X-1)/2 .
\]
After clearing their core reads the advances are exactly \(T,CT,C^2T\), with \(T_s=J(s)-m_s(s-1)/2\) off the core. All three lie in \(E_6\), have models \(J,XJ,X^2J\), and vanish through 10.

## A repeated zero determines the quartic

The second proper living stage has \(T_s=J(s)\ne0\). At every prior noncore stage where \(T_s=0\), the first difference gives \(w_s=p_*(s)\) unless \(s=1\); at 1 the input \(D\) is zero anyway. Thus \(D_1=D_2\) on all predecessors of the first nonzero \(T\)-read, by (1) and core clearing. At that read strictness gives \(sT_s=s^2T_s\). The groups at 1 already have zero read. A new raw group at zero is therefore forced.

Let \(D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1\) and \(F(X)=XD_5(xX)\). The terminal model gives \(F(c)-e_{19}/x\in F_6\), so \(F(s)=m_s B(s)\) at the eight raw groups for a cubic-or-lower \(B\). The raw groups at zero and 1 force \(B(0)=B(1)=0\).

At \(a,b_*,t,u\), the zero \(T\)-reads give \(m_s=2s^2(s-1)\ne0\). Thus
\[
              K(X)=\frac{F(X)}{X(X-1)}-2X B(X)
\]
has these four roots and degree at most four. From \(K(0)=1,\ K'(0)=1-20x,\ K(1)=xD_5'(x)\) and the factor \(X^2-X+1/5\),
\[
 K(X)=(X^2-X+1/5)\bigl(5+dX+(5xD_5'(x)-5-d)X^2\bigr),\qquad d=30-100x .
\]
No further new raw at a nonzero label can have \(T_s=0\), since it would add a fifth root. Consequently the forced zero group occurs at position 11.

On the same four roots of \(K\), \(w_s=p_*(s)\), so \(P-Rp_*\) vanishes there. At 1 the regular value gives \(P(1)=1/10\). Hence
\[
        P=P_0+\lambda(X-1)K,\qquad
        P_0=(X-1/2)p_*+\frac{K}{10xD_5'(x)}
                                                               \tag{3}
\]
for a scalar \(\lambda\), with no division by \(P\) or by a potentially vanishing head read.

## Two advances leave only one raw class

The columns \(AC^jT\), \(j=1,2\), are in \(E_7\) and vanish through position 12: \(T\) vanishes through 10 and position 11 is at zero. At a living clock \(s\) their actual reads are
\[
 M_j(s)=J_j(s)-J_j(1)\frac{sL(xs)}{L(x)},\qquad
 J_j(X)=\frac{X^{j+5}}{j+5}-\frac{2X^{j+4}}{j+4}+\frac{X^{j+3}}{j+3},
\]
with \(L(X)=1-42X+420X^2-1680X^3+3150X^4-2772X^5+924X^6\). Indeed \(J_j\) integrates \(X^jJ\), and the pure grade-seven living trace is a multiple of \(sL(xs)\): it vanishes at the origin and kills the first five output moments, whose kernel on the other six living nodes is one-dimensional. Lobatto exactness verifies the generator, and the zero read at 8 fixes its multiple. Position 12 cannot be a proper living stage: \(J_2(s)/J_1(s)\) is strictly increasing for \(s>0\), as the weighted mean on \([0,s]\) with density \(XJ(X)\). Thus \(M_1,M_2\) cannot both vanish at a positive \(s\ne1\).

Seven of the eight raw groups outside the core therefore have a representative through 12. In the identities \(hC^i AC^jT=0\), \(0\le i\le2,\ j=1,2\), the two columns have equal reads on the literal pair and the core sums vanish. The raw contribution has rank at most one. So some nontrivial combination of \(M_1,M_2\) kills the three living \(h\)-moments. Only the four proper groups after the first contribute.

The column \(s(s-1)P(s)\) kills these same three moments: the discrepancy \(h(P(C)-R(C)\operatorname{diag}w)\) has zero scalar moments through degree four, vanishes in raw group sums and has zero terminal read. The factors \(s(s-1)\) remove the origin and first proper node. On the four later proper nodes the three moment rows have rank three since the aggregate \(h\)-sums are nonzero. Thus \(M_1,M_2,s(s-1)P(s)\) are linearly dependent on those nodes: one nontrivial combination of the first two and the third both lie in the same one-dimensional kernel.

Dividing by the nonzero \(s(s-1)\) and using (3), this contradicts the nonsingularity of
\[
 \left[\,\frac{M_1(s)}{s(s-1)},\quad
          \frac{M_2(s)}{s(s-1)},\quad P_0(s),\quad(s-1)K(s)\,\right]_
 {s=r/x,\ D_5(r)=0,\ r\ne x}.                            \tag{4}
\]
At 113 the five roots split simply. The following residue check uses only units in denominators and verifies nonvanishing over characteristic zero for every first proper clock. It is not a finite-characteristic bound or a Lean proof.

```python
from itertools import permutations
def strong(p):
    def inv(z): return pow(z, -1, p)
    def at(v, z): return sum(c*pow(z, i, p) for i,c in enumerate(v)) % p
    D5 = [-1,20,-120,300,-330,132]
    L6 = [1,-42,420,-1680,3150,-2772,924]
    d = [i*c for i,c in enumerate(D5)][1:]
    roots = [r for r in range(p) if at(D5, r) == 0]
    assert roots == [7,21,57,93,107]
    half=inv(2)
    def det(M):
        ans=0
        for s in permutations(range(4)):
            sign=(-1)**sum(s[i]>s[j] for i in range(4) for j in range(i+1,4))
            for i in range(4):sign=sign*M[i][s[i]]%p
            ans+=sign
        return ans%p
    def J(j, z):return (pow(z,j+5,p)*inv(j+5)-2*pow(z,j+4,p)*inv(j+4)+pow(z,j+3,p)*inv(j+3))%p
    prod=1
    for x in roots:
        d1 = x*at(d,x)%p
        a = 30-100*x
        def K(z):return (z*z-z+inv(5))*at([5,a,5*d1-5-a],z)%p
        M=[]
        for r in roots:
            if r==x: continue
            z = r*inv(x)%p
            base=(z-half)*z*z*(z-1)*(2*z-1)+K(z)*inv(10*d1)
            M.append([(J(j,z)-J(j,1)*z*at(L6,r)*inv(at(L6,x)))*inv(z*(z-1))%p for j in (1,2)]+[base%p,(z-1)*K(z)%p])
        prod=prod*det(M)%p
    return prod
assert strong(113) == 99
```

The same three primitive inputs also treat a literal opposite pair
with one clock-local sixth spill, split into the [nonsingular raw Gram](LOCAL-SPILL-TWO-ACTIVE.md)
and [singular raw Gram](LOCAL-SPILL-SILENT-COMPRESSION.md) alternatives.
