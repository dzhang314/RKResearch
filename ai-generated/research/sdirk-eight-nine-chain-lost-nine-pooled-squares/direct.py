"""Literal fixed-algebra check. No solver, polynomial gcd, quotient inversion, or suffix fit."""
from pathlib import Path
from itertools import combinations,permutations
from math import factorial,comb,prod
import hashlib,json,lzma,sys
from flint import fmpq as Q,fmpq_poly as P
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
r=Path(__file__).resolve().parent
tab=json.loads((r.parent/'sdirk-eight-depth-eight-adjacent-singleton-rank-pencils/original.json').read_text())
raw=lzma.decompress((r/'witness.json.xz').read_bytes());cases=json.loads(raw)
assert [(s['x'],len(s['G'])-1,len(s['h'])-1)for s in cases]==[(1,3,2),(1,12,1),(2,3,2),(2,12,1)]
weights=[Q(v,28350)for v in (989,5888,-928,10496,-4540,10496,-928,5888,989)]
ab=[Q(i,8)for i in range(9)]
assert all(sum(w*t**k for w,t in zip(weights,ab))==Q(1,k+1)for k in range(9))
def scalar(v):
    den,n=v;assert den>0;return P(n)/den
def evalp(p,t):
    z=0
    for a in reversed(p):z=t*z+a
    return z
def check(data):
    x=data['x'];G=P(data['G']);h=list(map(scalar,data['h']))
    assert len(h)==(3 if G.degree()==3 else 2) and h[-1]==1
    def section(j):
        t=tab['forms'][j][0];n=max(i for (i,_,_),v in t)
        return [P([sum(a*x**j for (i,j,z),a in t if i==k and z==l)for k in range(n+1)])%G for l in range(4)]
    m,L=section(0),section(2);q=[(m[3]*L[j]-L[3]*m[j])%G for j in range(3)]
    inv=[scalar(i)for i in data['baseInv']];assert len(inv)==(1 if len(h)==3 else 2)
    assert q[2]*inv[0]%G==1;q=[v*inv[0]%G for v in q]
    if len(h)==3:assert q==h
    else:
        w=(m[2]-m[3]*q[1])%G
        c=(m[0]-w*q[0])%G;t=(m[1]-m[3]*q[0]-w*q[1])%G
        assert t*inv[1]%G==1 and (t*h[0]-c)%G==0
    class E:
        def __init__(self,a=0,b=0):
            if isinstance(a,E):self.a,self.b=a.a,a.b
            else:
                self.a=(a if isinstance(a,P)else P([a]))%G;self.b=(b if isinstance(b,P)else P([b]))%G
                if len(h)==2:self.a=(self.a-self.b*h[0])%G;self.b=P()
        def __add__(self,w):w=E(w);return E(self.a+w.a,self.b+w.b)
        __radd__=__add__
        def __neg__(self):return E(-self.a,-self.b)
        def __sub__(self,w):return self+(-E(w))
        def __rsub__(self,w):return E(w)+(-self)
        def __mul__(self,w):
            w=E(w);t=self.b*w.b
            return E(self.a*w.a-h[0]*t,self.a*w.b+self.b*w.a-h[1]*t)
        __rmul__=__mul__
        def __pow__(self,n):
            z=E(1)
            for _ in range(n):z*=self
            return z
        def __eq__(self,w):w=E(w);return self.a==w.a and self.b==w.b
    def dec(v):
        a,b=map(scalar,v);assert a.degree()<G.degree() and b.degree()<G.degree()
        if len(h)==2:assert b==0
        return E(a,b)
    def vec(v):return list(map(dec,v))
    g=E(P([0,1]));y=E(0,1);one=E(1);zero=E(0)
    assert evalp(list(map(E,m)),y)==0 and evalp(list(map(E,L)),y)==0
    def step(p,n=1):
        # (J-g)^n in the monomial basis by the binomial theorem.
        v=[zero]*(n+len(p))
        for j,b in enumerate(p):
            for k in range(n+1):v[j+k]+=b*comb(n,k)*(-g)**(n-k)*Q(factorial(j),factorial(j+k))
        return v
    def mark(p,a=0):return [v-a*w for v,w in zip([zero]+p,p+[zero])]
    def bal(t):
        n=step([one]);a=mark(n,g+t);b=step(n)
        return [g**2*(3*t-2*g)*v-(4*t*g*g-(g*g+2*g*t-t*t)*(2*g-t))*w for v,w in zip(a,b)]
    def integrate(p,q):
        return sum((w*evalp(p,E(t))*evalp(q,E(1-t))for t,w in zip(ab,weights)),zero)
    f=bal(g*x);v=bal(g*y);f1=step(f);f2=step(f,2);D=integrate(f2,v)
    assert 4*D*dec(data['stampInv'])==g**6 and integrate(step(f,3),v)==zero
    s=step([one]);t=mark(s,g*(1+y));rr=[step(s,2),step(t),mark(t,g*(1+2*y))]
    mat=[[integrate(p,q)for p in (f1,f2,mark(f1))]for q in rr]
    assert sum(((-1)**sum(p[i]>p[j]for i in range(3)for j in range(i+1,3))*prod(mat[i][j]for i,j in enumerate(p))for p in permutations(range(3))),zero)==0
    ten=vec(data['clock']);rep=2-x;assert len(ten)==10 and ten[4]==ten[rep]
    assert ten[:4]==[g*(1+j*x)for j in range(4)] and ten[7:]==[1-g*(1+2*y),1-g*(1+y),1-g]
    assert [q*D for q in ten[4:7]]==[integrate(p,v)for p in (step(mark(f),2),step(mark(f1)),mark(f2))]
    cs=ten[:4]+ten[5:];e=[i for i in range(4)if i!=rep];u=list(range(4,9));sel=[rep]+u
    assert prod(cs[i]-cs[j]for j,i in combinations(range(9),2))*dec(data['vandInv'])==one
    den=[prod(ci-c for j,c in enumerate(cs)if j!=i)for i,ci in enumerate(cs)]
    cof=[prod(v for j,v in enumerate(den)if j!=i)for i in range(9)];allD=prod(den)
    # Eight-factor cardinal integrals by exact closed Newton-Cotes, not symbolic expansion.
    masses=[sum((w*prod(E(t)-c for j,c in enumerate(cs)if j!=i)for t,w in zip(ab,weights)),zero)for i in range(9)]
    assert masses==vec(data['mass'])
    # Absolute offsets are arbitrary up to translation; the two opposite singletons cannot both be silent.
    assert (masses[-2]-masses[-1])*dec(data['offsetInv'])==1
    assert g*g*(1+2*y-y*y)*dec(data['betaInv'])==1
    # Literal 4x4 lower equal-tap block: calculate 2Ac-c^2, not the simplified formula.
    di={i:2*(g*cs[i]+sum((g*x*cs[j]for j in range(i)),zero))-cs[i]**2 for i in e}
    H=list(map(vec,data['H']));assert len(H)==9 and all(len(t)==2 for t in H)
    for z in (0,1):
        W=[t+z for t in masses];V=[evalp(t,E(z))for t in H]
        for i in e:assert V[i]==di[i]*W[i]
        # Six independent quintic cardinal moment tests recover all other weighted defect numerators.
        for i in sel:
            def at(j):return prod(cs[j]-cs[l]for l in sel if l!=i)
            assert V[i]*at(i)*cof[i]+sum((di[j]*W[j]*at(j)*cof[j]for j in e),zero)==0
    qs=list(map(vec,data['square']));bz=list(map(vec,data['bez']))
    assert list(map(len,qs))==[6,6] and list(map(len,bz))==[5,5]
    assert all(t[-1]!=0 for t in qs+bz)
    # Original expressions have degree at most six, not assumed five before checking.
    # No inversion of W_i: all terms are formed with the relevant missing factor omitted.
    for theta in range(7):
        W=[t+theta for t in masses];V=[evalp(t,E(theta))for t in H];wu=prod(W[i]for i in u)
        for k in (0,1):
            def fac(i):return (cs[i]-cs[rep])*cs[i]**k*cof[i]
            val=sum((fac(i)*di[i]**2*W[i]*wu for i in e),zero)
            val+=sum((fac(i)*V[i]**2*prod(W[j]for j in u if j!=i)for i in u),zero)
            assert allD*evalp(qs[k],E(theta))==val
    # At data-dependent theta all identities still hold. Verify all 10 cofactor-product coefficients.
    for n in range(10):
        assert sum((f[i]*q[j]for f,q in zip(bz,qs)for i in range(5)for j in range(6)if i+j==n),zero)==(1 if n==0 else 0)
    print('shift',x,'deg',G.degree(),': original cubics and three undivided reflected-head clock reads; 36 clock differences, 9 nodal masses, 6 cardinal defect rows, 2 original square quintics and all 10 Bezout coefficients checked.')
    print('Both opposite singleton guards independently checked; comparisons used no calculated algebra inverse, root selection or positive-weight hypothesis.')
for x in (1,2):
    t=tab['projections'][1][0];b=P([sum(v*x**j for (i,j,k),v in t if i==n)for n in range(43)])
    f,g=[P(v['G'])for v in cases if v['x']==x]
    c=P([0,1])**({1:12,2:24}[x])*f**2*g;assert c*b.leading_coefficient()==b*c.leading_coefficient()
for case in cases:check(case)
print('All characteristic-zero cases passed by independent products; all nine labels and both original orientations are accounted for.')
print('Decompressed SHA256:',hashlib.sha256(raw).hexdigest())
