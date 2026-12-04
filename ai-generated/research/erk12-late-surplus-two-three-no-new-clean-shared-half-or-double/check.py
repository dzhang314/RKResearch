#!/usr/bin/env python3
"""Exact endpoint jets and padded three-projection certificate for measured shared clocks."""
from pathlib import Path
import importlib.util,itertools
from math import comb,factorial
import flint
Z=flint.fmpz_poly
def vv(r):return min((i for v in r for i in range(v.degree()+1) if v[i]),default=10**9)
class Jet:
 def __init__(self,H,e):
    self.H=H;self.e=e;self.n=4 if e else 1;self.h=[-66**3,18*66**2,-84*66,132]
 def c(self,k):return (Z([k]),)+tuple(Z() for _ in range(self.n-1))
 def add(self,a,b):return tuple(x+y for x,y in zip(a,b))
 def sub(self,a,b):return tuple(x-y for x,y in zip(a,b))
 def mul(self,a,b):
    n=self.n;v=[Z() for _ in range(2*n-1)]
    for i,x in enumerate(a):
     if x:
      for j,y in enumerate(b):
       if y:v[i+j]+=x.mul_low(y,self.H)
    for j in range(2*n-2,n-1,-1):
        for i,k in enumerate(self.h):v[j-n+i]+=k*v[j]
    return tuple(v[:n])
 def times(self,a,v):return tuple(x*v for x in a)
 def conv(self,f,k,reverse,es=0):
    # Z^m f(k+1/Z), optionally reverse the t variable at its own exact degree
    nz,_,nt,_=f.degrees();ee=self.e;u=[[{} for _ in range(self.n)] for j in range(nz+1)]
    for m,c in f.to_dict().items():
        iz,it,ie=m[0],m[2],m[3];it=nt-it if reverse else it
        if it>=self.H:continue
        coef=[0]*max(ie+1,self.n);coef[ie]=int(c)*66**(es-ie)
        for j in range(len(coef)-1,self.n-1,-1):
            for i,h in enumerate(self.h):coef[j-self.n+i]+=h*coef[j]
        for j in range(iz+1):
            w=comb(iz,j)*k**(iz-j)
            for l,v in enumerate(coef[:self.n]):
             if v:
              a=u[nz-j][l];a[it]=a.get(it,0)+v*w
    return [tuple(Z([a.get(i,0) for i in range(max(a,default=-1)+1)]) for a in c) for c in u]
 def local(self,S,N,k,rev):
    # Recurrence comes from pseudo-dividing z*acc+scale*next by S. The scale is always a local unit.
    s=self.conv(S,k,rev,es=S.degrees()[3]);n=self.conv(N,k,rev);s0,s1,s2,s3,l=s;assert vv(l)==0
    acc=n[-4:]+[self.c(0)]*max(0,4-len(n));scale=self.c(1);q0=self.c(0)
    for i in range(len(n)-5,-1,-1):
     scale=self.mul(scale,l)
     a,b,c,d=acc
     acc=[self.sub(self.mul(scale,n[i]),self.mul(d,s0)),
          self.sub(self.mul(l,a),self.mul(d,s1)),
          self.sub(self.mul(l,b),self.mul(d,s2)),
          self.sub(self.mul(l,c),self.mul(d,s3))]
    # Bezoutian (S(X)R(Y)-S(Y)R(X))/(X-Y); signs/leading factors do not change valuation.
    a=acc+[q0];M=[[q0 for j in range(4)] for i in range(4)]
    for i in range(5):
     for j in range(i):
      h=self.sub(self.mul(s[i],a[j]),self.mul(s[j],a[i]))
      for k1 in range(i-j):M[i-1-k1][j+k1]=self.add(M[i-1-k1][j+k1],h)
    det=q0
    for perm in itertools.permutations(range(4)):
     sign=(-1)**sum(perm[i]>perm[j] for j in range(4) for i in range(j));a0=self.c(1)
     for i,j in enumerate(perm):a0=self.mul(a0,M[i][j])
     det=self.add(det,self.times(a0,sign))
    return vv(det)

def sibling(folder,name):
    path=Path(__file__).resolve().parent.parent/folder/'check.py'
    spec=importlib.util.spec_from_file_location(name,path); module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module); return module

def specialize(f,cc,p,c):
    out={}
    for m,v in f.to_dict().items():
        k=(*m[:3],0);out[k]=(out.get(k,0)+int(v)*pow(c,m[3],p))%p
    return cc.from_dict(out)

def replay(mode,p,c,S,N,factors,dat):
    cc=flint.nmod_mpoly_ctx.get(('z','r','t','x'),p,'lex');z,r,t,x=cc.gens()
    red=lambda f:specialize(f,cc,p,c)
    s=red(S);n=red(N);assert (s.degrees()[0],n.degrees()[0])==(4,149)
    def uni(q):
        d=q.to_dict();assert all(m[0]==m[1]==m[3]==0 for m in d)
        return flint.nmod_poly([int(d.get((0,0,i,0),0)) for i in range(q.degrees()[2]+1)],p)
    v=uni(s.resultant(n,'z'));X=flint.nmod_poly([0,1],p)
    lo_sum=degree_sum=0
    for f,k in factors:
        ff=red(f);nz=f.degrees()[0];nt=f.degrees()[2]
        assert ff.degrees()[0]==nz
        u=uni(s.resultant(ff,'z'));lo=min(i for i in range(u.degree()+1) if u[i]);hi=5*nz+4*nt-u.degree()
        if mode=='midpoint':
            q=S.resultant(f,'z');assert (min(j[2] for j in q.to_dict()),q.degrees()[2])==(lo,u.degree())
        else:
            for rev,extent in [(False,lo),(True,hi)]:
                rr=Jet(extent+1,True);chart=1
                while vv(rr.conv(S,chart,rev,es=S.degrees()[3])[-1])!=0:chart+=1
                assert rr.local(S,f,chart,rev)==extent
        lo_sum+=int(k)*lo;degree_sum+=int(k)*u.degree()
    assert (lo_sum,degree_sum)==(45,984) and v.degree()==984 and v[45] and not v.truncate(45)
    print(mode,'prime',p,'shared residue',c,'six exact factors: V degree 984, valuation 45; both endpoints survive')
    cv=lambda key:cc.from_dict({m:int(j)%p for m,j in dat[key].items()})
    fr=cv('fr');A=cv('A');Zq=cv('Zq');assert fr.degrees()[1]==4
    def moment_poly(labels):
        h=[cc.constant(1)]
        for a in labels:
            w=[cc.constant(0)]*(len(h)+1)
            for i,b in enumerate(h):w[i]-=a*b;w[i+1]+=b
            h=w
        return h
    B=moment_poly([0,2*t,z*t,r*t,x*t])
    def moment(j,i):
        return sum((u*(factorial(k+i)*factorial(j)*pow(factorial(k+i+j+1),-1,p)%p) for k,u in enumerate(B)),cc.constant(0))
    for orient in [1,2]:
        d=(1-c)*pow(orient,-1,p)%p
        ell=lambda j,i:moment(j,i)-{3:3*d,4:8*d*d,5:20*d**3}[j]*moment(2,i)
        h,k,l=(2,7,19) if orient==1 else (1,4,12)
        a=lambda i:h*ell(4,i)-k*d*ell(3,i)
        b=lambda i:h*ell(5,i)-l*d*d*ell(3,i)
        D=a(0)*b(1)-a(1)*b(0);assert D.degrees()[3]==2
        proj=[]
        for q,xdeg,zbound in [(A,2,128),(Zq,3,112)]:
            assert q.degrees()[3]==xdeg
            K=q.resultant(D,'x');assert K.degrees()[1]==12
            inner=fr.resultant(K,'r');nz=inner.degrees()[0];assert nz<=zbound
            leading=cc.from_dict({(0,0,m[2],0):j for m,j in s.to_dict().items() if m[0]==4})
            U=s.resultant(inner,'z')*leading**(zbound-nz)
            proj.append(uni(U))
        g=proj[0].gcd(proj[1]).gcd(v)
        assert g==X**40 and (v//X**45).gcd(g).degree()==0
        print(' ',('half' if orient==1 else 'double'),'padded 4-by-128 and 4-by-112 projected degrees',proj[0].degree(),proj[1].degree(),'triple gcd=t^40')
def main():
    old=sibling('erk12-late-surplus-two-three-shared-double-extra-dirty-exclusion','old')
    source=sibling('erk12-late-surplus-two-three-z3-row-rank','inlet');dat=source.original_polynomials()
    N=factors=None
    for mode,p,c,branch in [('midpoint',107,54,'half'),('quartic',109,71,'quartic')]:
        ctx,z,r,t,e,S,_,fr,R3=old.form(branch,dat)
        if N is None:
            N=old.pri(fr.resultant(R3,'r'));assert N.degrees()==(195,0,125,0)
            raw=N;N=raw//(z**29*(z-2)**17);assert raw==z**29*(z-2)**17*N
            assert N.degrees()==(149,0,125,0) and N%z and N%(z-2)
            cf,factors=N.factor();prod=ctx.constant(int(cf))
            for f,k in factors:prod*=f**int(k)
            assert prod==N and len(factors)==6 and int(cf)%107 and int(cf)%109
        if mode=='quartic':
            h=flint.nmod_poly([1,-18,84,-132,66],p);assert not h(c) and h.derivative()(c)
            q=flint.fmpz_poly([1,-18,84,-132,66]);assert q.factor()[1]==[(q,1)]
        replay(mode,p,c,S,N,factors,dat)
    print('first shared clean at 11 or 12 excluded for the active measured half and double; no unrestricted floor change')
if __name__=='__main__':main()
