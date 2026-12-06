"""Exact degree-bounded projection in the Lobatto splitting field, then checked inverse products at every good-place conjugate."""
from flint import fmpq_poly as QP, fmpq, nmod_poly
from itertools import permutations
from math import factorial
from collections import Counter
p=10000019
mod=QP([30625,0,-2689500,0,3314190,0,-1197900,0,131769])
assert [f.degree() for f,e in mod.factor()[1] for _ in range(e)]==[8]
assert all(p%i for i in range(2,3163))
m_p=nmod_poly([int(c)%p for c in mod],p); root=min(int(s)for s,n in m_p.roots())
assert m_p.degree()==8 and m_p.gcd(m_p.derivative()).degree()==0
def ev(p,z):
    v=0
    for a in reversed(p):v=v*z+a
    return v
class E:
    __slots__=('v',)
    def __init__(self,a=0):
        self.v=a if isinstance(a,QP) else (a.v if isinstance(a,E) else QP([a]))
    def __eq__(self,b):return self.v==(b.v if isinstance(b,E) else b)
    def __add__(self,b):return E(self.v+(b.v if isinstance(b,E) else b))
    __radd__=__add__
    def __sub__(self,b):return E(self.v-(b.v if isinstance(b,E) else b))
    def __rsub__(self,b):return E((b.v if isinstance(b,E) else b)-self.v)
    def __neg__(self):return E(-self.v)
    def __mul__(self,b):
        if not isinstance(b,E):return E(self.v*b)
        v=self.v*b.v
        return E(v%mod if v.degree()>=8 else v)
    __rmul__=__mul__
    def __truediv__(self,b):
        if not isinstance(b,E):return self*fmpq(1,b)
        g,s,t=b.v.xgcd(mod);assert g==1
        return self*E(s)
    def __pow__(self,n):
        v=E(1);b=self
        while n:
            if n&1:v=v*b
            n>>=1
            if n:b=b*b
        return v
    def red(self):
        v=0
        for c in reversed(self.v.coeffs()):
            v=(v*root+int(c.p)*pow(int(c.q)%p,-1,p))%p
        return v
a=E(QP([0,1]));sq=-(11*a*a-25)*(363*a**4-1650*a*a+455)/2800
up=11*a*(1089*a**6-10725*a**4+33015*a*a-29875)/42000
um=-a*(11979*a**6-117975*a**4+363165*a*a-370625)/84000
assert sq*sq==15 and 33*up*up==15+2*sq and 33*um*um==15-2*sq
rr=[(s+1)/2 for s in (up,-up,um,-um,E(0))];Lab=[E(0),*rr,E(1)]
assert len({t.red()for t in Lab})==7 and all(ev([-1,20,-120,300,-330,132],r)==0 for r in rr)
def cross(a,b):return [a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3)]
def det(a,b,c):return sum((r*s for r,s in zip(cross(a,b),c)),E(0))
def cubic(t,f):
    I=[t**(j+1)/(j+1)for j in range(6)]
    m=[I[j+1]-f*I[j] for j in range(5)]
    dd=m[0]*m[2]-m[1]**2
    assert dd.red()!=0
    return ([(m[1]*m[4]-m[2]*m[3])/dd,(m[1]*m[3]-m[0]*m[4])/dd,E(0),E(1)],[(m[1]*m[3]-m[2]**2)/dd,(m[1]*m[2]-m[0]*m[3])/dd,E(1),E(0)])
def multx(v,g):return [u-v[2]*w for u,w in zip([E(0),v[0],v[1]],g[:3])]
def data(t,a,b,f):
    g0,g1=cubic(t,f)
    obs=[[a**(j+1)/(j+1),a**j,b**(j+1)/(j+1)] for j in range(6)]
    it=[t**(j+1)/(j+1)for j in range(5)]
    def at(key):
        g=[u+key*v for u,v in zip(g0,g1)]
        jg=sum((c*y for c,y in zip(g,it)),E(0));eg=ev(g,f)
        er=[eg*it[j]-jg*f**j for j in (1,2,3)]
        def v(k):return [sum((g[i]*obs[i+k][n] for i in range(4)),E(0)) for n in range(3)]
        v0,v1=v(1),v(2);rho=[det(v0,v1,obs[j])for j in (1,2,3)]
        h=cross(er,rho);vx=multx(h,g)
        d=[E(0)]*3
        for coef in [132,-330,300,-120,20,-1]:
            d=multx(d,g);d[0]=d[0]+coef
        return [det(h,vx,d),*h]
    return at,g0,g1
def interpol(data):
    l=len(data); ret=[E(0)for _ in data]; c=[fmpq(1)];ds=data[:]
    for j in range(l):
        for i,v in enumerate(c):ret[i]=ret[i]+ds[0]*v
        c=[(u-j*v)/fmpq(j+1) for u,v in zip([0,*c],[*c,0])]
        ds=[y-x for x,y in zip(ds,ds[1:])]
    while ret and ret[-1]==0:ret.pop()
    return ret
def deflin(h,r):
    rev=h[::-1]; q=[rev[0]]
    for c in rev[1:-1]: q.append(c+r*q[-1])
    return q[::-1],rev[-1]+r*q[-1]
def asmod(h):return nmod_poly([e.red()for e in h],p)
def test(t,a,b,f):
    at,g0,g1=data(t,a,b,f);M=[at(n)for n in range(11)]
    s=interpol([row[0]for row in M]);h=[interpol([row[j]for row in M[:4]]) for j in (1,2,3)]
    assert len(s)==6 and s[-1].red()!=0
    for y in Lab:
        kc=ev(g1,y);kk=ev(g0,y)
        if kc==0:
            assert kk!=0;continue
        r=-kk/kc
        while len(s)>1:
            q,res=deflin(s,r)
            if res!=0:break
            s=q
    v=asmod(s);assert len(s)==v.degree()+1 and v.degree() in (2,3)
    return v,[asmod(i)for i in h],asmod(g0),asmod(g1)
from flint import fq_default_ctx,fq_default_poly_ctx
from functools import lru_cache
inv=lambda x:pow(x%p,-1,p)
@lru_cache(None)
def fld(d):
    k=fq_default_ctx(p,6*d,'j');return k,fq_default_poly_ctx(k)
def invertible(rows,field):
    n=len(rows);zero=field.zero();one=field.one()
    ident=[[one if i==j else zero for j in range(n)] for i in range(n)]
    A=[[field(v) if isinstance(v,int) else v for v in row]+I for row,I in zip(rows,ident)]
    for i in range(n):
        j=next((j for j in range(i,n) if A[j][i]!=0),None)
        if j is None:return False
        A[i],A[j]=A[j],A[i];iv=A[i][i].inverse();A[i]=[v*iv for v in A[i]]
        for j in range(n):
            if j!=i:
                a=A[j][i]
                if a!=0:A[j]=[u-a*v for u,v in zip(A[j],A[i])]
    X=[a[n:] for a in A]
    return all(sum((rows[i][k]*X[k][j] for k in range(n)),zero)==ident[i][j] for i in range(n)for j in range(n))
def validate(roots,hs,A,K):
    Z=K.zero()
    def W(z,j):return [z**(i+j+1)*inv(i+j+1)for i in range(3)]
    def lin(*data):return [sum((k*v[i] for k,v in data),Z)for i in range(3)]
    cnt=Counter()
    for i,j,k in permutations(range(3)):
        a,b,c=roots[i],roots[j],roots[k];ha,hb,hc=hs[i],hs[j],hs[k]
        one=W(a,1);two=lin((ha,W(b,2)),(-a*ha,W(b,1)),(-hb,W(a,2)))
        end=lin((1,W(A,3)),(-a-b,W(A,2)),(a*b,W(A,1)))
        assert invertible([one,two,end],K)
        cnt['two']+=1
        mat=[one+[Z,Z,Z],W(a,2)+[ha,Z,Z],W(a,3)+[Z,ha,a*ha],lin((1,W(b,2)),(-a,W(b,1)))+[hb,Z,Z],lin((1,W(b,3)),(-a*a,W(b,1)))+[Z,hb,b*hb],lin((1,W(c,3)),(-a-b,W(c,2)),(a*b,W(c,1)))+[-(a+b)*hc,hc,c*hc]]
        assert invertible(mat,K)
        cnt['three']+=1
    return cnt
def finite(t,a,b,f):
    v,h,g0,g1=test(t,a,b,f);cnt=Counter()
    assert v.gcd(v.derivative()).degree()==0
    for fac,ex in v.factor()[1]:
        d=fac.degree();assert ex==1
        K,Q=fld(d);F=lambda q:Q([int(z)for z in q.coeffs()])
        lis=F(fac).roots();assert len(lis)==d and all(e==1 for _,e in lis)
        for l,_ in lis:
            G=F(g0)+F(g1)*l
            rs=G.roots();assert len(rs)==3 and all(e==1 for _,e in rs)
            assert all(G(K(y.red()))!=0 for y in Lab)
            cs=[F(q)(l) for q in h];assert any(z!=0 for z in cs)
            roots=[z for z,e in rs];hs=[z*(cs[0]+z*(cs[1]+z*cs[2])) for z in roots]
            assert all(y!=0 for y in hs)
            cnt.update(validate(roots,hs,K(a.red()),K));cnt['candidate']+=1
    return cnt
if __name__=='__main__':
    k,_=fld(1);xx=k.gen()
    assert not invertible([[k.zero()]],k)
    assert not invertible([[k.one(),xx],[k.one(),xx]],k)
    assert invertible([[k.zero(),k.one()],[xx,k.zero()]],k)
    count=Counter()
    for t,a,b in permutations(rr,3):
        for f in [E(0),a,b]:count.update(finite(t,a,b,f))
    assert count=={'two':2520,'three':2520,'candidate':420}
    print('All 180 degree-bounded projections have degree five over the fixed characteristic-zero number field.')
    print('Only exact fixed-node factors removed; every residual polynomial preserves its degree (two or three) at the good place.')
    print('All 420 residue conjugates have full-rank defect recovery, separable cubic roots off the fixed grid, and nonzero reconstructed clean values.')
    print('Original chronological systems: 2520 two-early and 2520 three-early matrices have explicitly verified inverses.')
