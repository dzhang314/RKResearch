"""Rebuild the moment projection and exhaust the original exceptional fibres."""
from algebra import *
from pathlib import Path
import json
from flint import fmpq_poly,fmpz_poly,nmod_poly
from sympy import factorint,primerange

pt=Path(__file__).resolve().parent
data=json.loads((pt/'proof-data.json').read_text())
curves=[C.from_dict({(int(i),int(j),int(k)):int(v) for i,j,k,v in a}) for a in data['curves']]
J1,J2=map(primitive,curves)
assert J1.degrees()==(0,1,3) and J2.degrees()==(0,2,6)
K,guard,H,M,D5,p,Wr,D=build()
assert p==primitive(J1**3*J2**2)
print("Original causal determinant removes only guarded factors and leaves a quintic; its exact fifth projection consists of the two small curves.")
curve1(J1,K,D5,guard,Wr,D)
print("The linear-in-omega curve forces an earlier forbidden fifth clock or earlier guard.")
k2,m1,gs,minors,p0,p1,pn=curve2(J2,K,guard,H,M,D5)
print("On the quadratic-in-omega curve all ten linear-ratio identities hold before specialization outside the finite exceptions.")

def check_support(a,b):
    c=prod((fmpz_poly(z)**e for z,e in b),start=fmpz_poly([1]))
    q,r=divmod(wu(a),c)
    assert not r and q.degree()==0
    return [tuple(z) for z,e in b]

fs=set(check_support(p0,data['lead_norm']))
fs.update(check_support(p1,data['rem_norm']))
for a,b in zip(pn,data['sparse_norm']):fs.update(check_support(a,b))
assert sorted(len(q)-1 for q in fs)==[1,2,2,3,3,8,8]
def irred(f):
    n=len(f)-1
    if n==1:return True
    reach=set(range(n+1))
    for p0 in primerange(37,139):
        p=int(p0); P=nmod_poly(list(f),p); X=nmod_poly([0,1],p)
        if P.degree()!=n or P.gcd(P.derivative()).degree()!=0:continue
        unit,fs=P.factor()
        assert prod((a**r for a,r in fs),start=nmod_poly([unit],p))==P
        poss={0}
        for a,r in fs:
            d=a.degree()
            assert r==1 and pow(X,p**d,a)==X%a
            assert all((pow(X,p**(d//ell),a)-X).gcd(a).degree()==0 for ell in factorint(d))
            poss|={s+d for s in poss}
        reach &= poss
        if reach=={0,n}:return True
    return False

O,Z0,XX=fmpq_poly([1]),fmpq_poly(),fmpq_poly([0,1])
def trm(v):
    while v and not v[-1]:v.pop()
    return v
class Fld:
    def __init__(self,cs):
        self.p=fmpq_poly(list(cs))
        self.xp=[O]
    def inv(self,g):
        h,t,_=g.xgcd(self.p);assert h==O
        return t%self.p
    def rem(self,l,r):
        h=l[:]
        ri=self.inv(r[-1]); deg=len(r)-1
        for j in range(len(h)-len(r),-1,-1):
            a=h[j+deg]*ri%self.p
            for i in range(len(r)):h[i+j]=(h[i+j]-a*r[i])%self.p
            assert not h[j+deg]
        return trm(h)
    def gcd(self,l,r):
        l,r=trm(l[:]),trm(r[:])
        while r:l,r=r,self.rem(l,r)
        if l:
            inv=self.inv(l[-1]);l=[t*inv%self.p for t in l]
        return l
    def sval(self,a,w=None):
        q={(int(i),int(j),int(k)):int(v) for (i,j,k),v in a.to_dict().items()}
        for _ in range(len(self.xp),1+max((k for i,j,k in q),default=0)):self.xp.append(self.xp[-1]*XX%self.p)
        if w is None:
            assert all(not i for i,j,k in q)
            p=[Z0]*(1+max((j for i,j,k in q),default=0))
            for (i,j,k),a in q.items():p[j]+=self.xp[k]*a
            return trm(p)
        ws=[O]
        for _ in range(max((j for i,j,k in q),default=0)):ws.append(ws[-1]*w%self.p)
        d=[Z0]*(1+max((i for i,j,k in q),default=0))
        for (i,j,k),a in q.items():d[i]+=self.xp[k]*ws[j]*a % self.p
        return trm([a%self.p for a in d])
    def value(self,q,w):
        n,d=self.sval(mp(q.a),w),self.sval(mp(q.b),w)
        assert len(d)==1
        return (n[0]*self.inv(d[0])%self.p) if n else Z0
    def mul(self,a,b):
        if not a or not b:return []
        c=[Z0]*(len(a)+len(b)-1)
        for i in range(len(a)):
            for j in range(len(b)):
                c[i+j]+=a[i]*b[j]
        return trm([t%self.p for t in c])
    def ediv(self,a,b):
        out=[Z0]*(len(a)-len(b)+1);v=self.inv(b[-1]);a=a[:]
        for j in range(len(out)-1,-1,-1):
            t=a[j+len(b)-1]*v%self.p;out[j]=t
            for i,c in enumerate(b):
                a[i+j]=(a[i+j]-t*c)%self.p
        assert not trm(a)
        return trm(out)

unresolved=[]
wp,_=cle(Wr);dp,_=cle(D)
for f in sorted(fs,key=lambda t:(len(t),t)):
    assert irred(f)
    if f==(1,-1,1):continue
    F=Fld(f)
    J=F.sval(J2)
    assert J
    tests=[F.gcd(J,F.sval(k2)),F.gcd(J,F.sval(m1))]
    for j in range(5):
        p=J[:]
        for i,g in enumerate(gs):
            if i!=j:p=F.gcd(p,F.sval(g))
        tests.append(p)
    assert all(0<len(p)<=2 for p in tests)
    values={str(-p[0]):-p[0] for p in tests if len(p)==2}
    for w0 in values.values():
        if not F.sval(guard,w0):continue
        kd,dd=F.sval(K,w0),F.sval(D5,w0)
        assert kd
        cur=F.gcd(kd,dd)
        if len(cur)<=1:continue
        y0,u0=F.value(y,w0),F.value(u,w0)
        P=[O]
        for s in (Z0,O,XX%F.p,y0,u0):P=F.mul(P,[-s,O])
        P=F.mul(P,F.sval(wp,w0));P=F.mul(P,F.sval(dp,w0))
        while len(cur)>1:
            g=F.gcd(cur,P)
            if len(g)==1:break
            cur=F.ediv(cur,g)
        if len(cur)<=1:continue
        assert len(cur)==3 and (cur[1]*cur[1]-4*cur[0])%F.p==Z0
        actual=[(cur[1]/2)%F.p,O]
        assert all(not F.rem(F.sval(g,w0),actual) for g in minors)
        assert all(F.gcd(actual,F.sval(H[n],w0))==[O] for n in range(1,6))
        unresolved.append((len(f)-1,f[-1]))
assert unresolved==[(8,1026)]
print("All exceptional original fields exhausted: the sole remaining square-free fifth root obeys the same linear-ratio identities with all five moments nonzero.")
print("The shift in the forced affine factor contradicts a nonzero consecutive sixth diagonal when the fifth diagonal is zero. The fifth tap is unrestricted.")
