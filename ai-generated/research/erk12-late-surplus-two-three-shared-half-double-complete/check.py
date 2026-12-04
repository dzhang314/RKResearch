#!/usr/bin/env python3
"""Exact remaining shared-half/double cases: zero, regular clean nine, regular clean ten."""
from pathlib import Path
from fractions import Fraction as Q
from math import comb,factorial,lcm,gcd
from functools import reduce
import importlib.util,itertools
import flint
def D5(X):return 132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
def pri(a):return a//a.content()
def det(m):
    a,b,c=m[0];d,e,f=m[1];g,h,i=m[2];return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def sibling(name):
    ff=Path(__file__).resolve().parent.parent/name/'check.py'
    spec=importlib.util.spec_from_file_location('verify_'+name.replace('-','_'),ff);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def univar(m,p):
    d=m.to_dict();assert all(k[0]==k[1]==k[3]==0 for k in d)
    return flint.nmod_poly([int(d.get((0,0,i,0),0)) for i in range(m.degrees()[2]+1)],p)
def data(ori,dat):
 c=flint.fmpz_mpoly_ctx.get(('z','r','t','x'),'lex');z,r,t,x=c.gens();cv=lambda key:c.from_dict(dat[key]);d=Q(1,ori);cs={3:3*d,4:8*d*d,5:20*d**3}
 mon=lambda j,b:Q(factorial(j)*factorial(b),factorial(j+b+1))
 Pb=[-1,20,-120,300,-330,132];u={(j,i):mon(j,i)-cs[j]*mon(2,i) for j in [3,4,5] for i in range(7)}
 l=lcm(*[v.denominator for v in u.values()]);F=[[int(l*u[j,i]) for i in range(7)] for j in [3,4,5]]
 pol=[c.constant(1)]
 for a in [2*t,z*t,r*t,x*t]:
    w=[c.constant(0)]*(len(pol)+1)
    for i,v in enumerate(pol):w[i]-=a*v;w[i+1]+=v
    pol=w
 H=pol[0]
 mat=[[(sum(v*s for v,s in zip(Pb,row))*H if i==0 else c.constant(0))+sum(v*row[k+i] for k,v in enumerate(pol)) for i in range(3)] for row in F]
 a,b,w=mat[0];e,g,f=mat[1];y,h,j=mat[2];D=pri(a*(g*j-f*h)-b*(e*j-f*y)+w*(e*h-g*y));assert D.degrees()[3]==3
 S=pri((z**3*(3*z*z-15*z+20)*D5(2*t)-16*D5(z*t))//(z-2))
 return c,z,r,t,x,S,D,cv('fr'),cv('A'),cv('Zq')

Z=flint.fmpz_poly
def ordp(ps):return next((i for i,p in enumerate(ps) if p),10**9)
class Jets:
 def __init__(self,k):self.k=k;self.zero=tuple(Z() for _ in range(k));self.one=(Z([1]),)+self.zero[1:]
 def add(self,a,b):return tuple(x+y for x,y in zip(a,b))
 def sub(self,a,b):return tuple(x-y for x,y in zip(a,b))
 def mul(self,a,b):
    k=self.k;w=[Z() for _ in range(k)]
    for i,x in enumerate(a):
      if x:
       for j in range(k-i):
        if b[j]: w[i+j]+=x*b[j]
    return tuple(w)
 def conv(self,pol,k,rev):
    # r^d p(k+1/r,2+Z,t) or z^D p(k+1/r,1/z,t) in the z direction
    nz,nr,nt,_=pol.degrees();v=[[{} for j in range(self.k)] for i in range(nr+1)]
    for (iz,ir,it,ix),a in pol.to_dict().items():
        assert ix==0
        zs=([ (nz-iz,1) ] if rev else [(j,comb(iz,j)*2**(iz-j)) for j in range(min(iz+1,self.k))])
        for j,b in zs:
            if j>=self.k:continue
            for i in range(ir+1):
                dd=v[nr-i][j];dd[it]=dd.get(it,0)+int(a)*b*comb(ir,i)*k**(ir-i)
    return [tuple(Z([dd.get(j,0) for j in range(max(dd,default=-1)+1)]) for dd in a) for a in v]
 def bez(self,S,F):
    s0,s1,s2,s3,l=S;assert ordp(l)==0
    acc=F[-4:]+[self.zero]*max(0,4-len(F));scale=self.one
    for i in range(len(F)-5,-1,-1):
        scale=self.mul(l,scale);a,b,c,d=acc
        acc=[self.sub(self.mul(scale,F[i]),self.mul(d,s0)),self.sub(self.mul(l,a),self.mul(d,s1)),
             self.sub(self.mul(l,b),self.mul(d,s2)),self.sub(self.mul(l,c),self.mul(d,s3))]
    a=acc+[self.zero];M=[[self.zero for _ in range(4)] for _ in range(4)]
    for i in range(5):
      for j in range(i):
        h=self.sub(self.mul(S[i],a[j]),self.mul(S[j],a[i]))
        for k in range(i-j):M[i-1-k][j+k]=self.add(M[i-1-k][j+k],h)
    det=self.zero
    for perm in itertools.permutations(range(4)):
        q=self.one
        for i,j in enumerate(perm):q=self.mul(q,M[i][j])
        if sum(perm[i]>perm[j] for j in range(4) for i in range(j))%2:det=self.sub(det,q)
        else:det=self.add(det,q)
    return ordp(det)

def zero(ori,dat,N,Nfactors):
    c,z,r,t,x,S,D,fr,A,Zq=data(ori,dat); p=109
    cc=flint.nmod_mpoly_ctx.get(('z','r','t','x'),p,'lex');zz=cc.gens()[0]
    red=lambda f:cc.from_dict({m:int(v)%p for m,v in f.to_dict().items()})
    projections=[]
    for q,lo,hi in [(A,6,6),(Zq,12,9)]:
        K=pri(q.resultant(D,'x'));nr=fr.degrees()[1];assert nr==4 and K.degrees()[1]==18
        for rev,exp in [(False,lo),(True,hi)]:
            JJ=Jets(exp+1);f=JJ.conv(fr,1,rev);g=JJ.conv(K,1,rev)
            assert ordp(f[-1])==0 and JJ.bez(f,g)==exp
        upper=18*fr.degrees()[0]+4*K.degrees()[0]-hi
        k=red(K);ff=red(fr);assert k.degrees()[1]==18 and ff.degrees()[1]==4
        mixed=ff.resultant(k,'r');q0=mixed//(zz-2)**lo
        assert mixed==q0*(zz-2)**lo and q0.degrees()[0]==upper-lo
        projections.append(univar(red(S).resultant(q0,'z'),p))
    V=univar(red(S).resultant(red(N),'z'),p)
    deg=sum(int(k)*S.resultant(q,'z').degrees()[2] for q,k in Nfactors)
    assert deg==970 and V.degree()==deg
    assert projections[0].gcd(projections[1]).gcd(V).degree()==0
    print('zero',('half' if ori==1 else 'double'),'true z=2 multiplicities 6,12; saturated z degrees 180,147; at 109 three degrees',projections[0].degree(),projections[1].degree(),V.degree(),'gcd 1')

def old_read(p,xi,orient,mode,old,Nexact):
 cc=flint.nmod_mpoly_ctx.get(('z','r','t','x'),p,'lex');z,r,T,x=cc.gens()
 first=mode=='r';rx,xx=(xi*T,x) if first else (r,xi*T);meas=xi*T
 def cv(name):
    dd={};data=old[name];nt=max(m[2] for m in data)
    for m,v in data.items():
      l=m[1] if first else m[3]; k=(m[0],0 if first else m[1],nt-m[2]+l,m[3] if first else 0)
      dd[k]=(dd.get(k,0)+int(v)*pow(xi,l,p))%p
    return cc.from_dict(dd)
 X=flint.nmod_poly([0,1],p);F=X*D5(X);Pb=F//(X-xi);xp=D5(X)//(X-xi);assert not D5(X)%(X-xi)
 P=3*z*z-15*z+20;hom=lambda Y,co,m:sum((int(c)*Y**i*T**(m-i) for i,c in enumerate(co)),cc.constant(0))
 Lnum=8*hom(z,D5(X).coeffs(),5)-z*z*P*hom(cc.constant(2),D5(X).coeffs(),5);Lden=T**5*z*z*P*(z-2)
 Dnum=-5*(meas*(z-2)**2+z*z-7*z+12)+P*(3+z+rx)
 def factors(fs):
  po=[cc.constant(1)]
  for a,l in fs:
    ns=[cc.constant(0)]*(len(po)+1)
    for i,v in enumerate(po):ns[i]-=v*a;ns[i+1]+=v*l
    po=ns
  return po
 coeff=factors([(0,1),(1,1),(2,1),(z,1),(rx,1)])
 JE=sum(v*pow(i+1,-1,p)*meas**(i+1) for i,v in enumerate(coeff))
 Wnum=-5*P*JE;den=2*Lden*Dnum;num=-3*Lnum*Wnum-int(F.derivative()(xi))*den
 B=factors([(0,1),(2,T),(z,T),((xx if first else rx),T)])
 val=sum(v*pow(xi,i,p) for i,v in enumerate(B));d=(1-xi)*pow(orient,-1,p)%p;u={3:3*d,4:8*d*d,5:20*d**3}
 mon=lambda j,i:factorial(j)*factorial(i)*pow(factorial(i+j+1),-1,p)%p;ell=lambda f,j,b:sum(v*(mon(j,i+b)-u[j]*mon(2,i+b)) for i,v in enumerate(f))
 M=[[ell(B,j,i) for i in range(3)] for j in [3,4,5]];a=[ell([int(q) for q in Pb.coeffs()],j,0)%p for j in [3,4,5]]
 D=num*det(M)
 for j in range(3):D+=den*val*pow(xi,j,p)*det([[a[k] if l==j else M[k][l] for l in range(3)] for k in range(3)])
 S=(z*z*P*hom(cc.constant(2),xp.coeffs(),4)-8*hom(z,xp.coeffs(),4))//(z-2)
 fr,A,Z,R3=map(cv,['fr','A','Zq','R3'])

 assert D.degrees()[0]<=11 and S.degrees()==(3,0,4,0)
 if first:
    assert (A.degrees()[3],Z.degrees()[3],D.degrees()[3])==(2,3,3)
    rows=[(A.resultant(D,'x'),46),(Z.resultant(D,'x'),48),(R3,34)]
 else:
    assert (fr.degrees()[1],A.degrees()[1],Z.degrees()[1],D.degrees()[1])==(4,4,3,4)
    rows=[(fr.resultant(D,'r'),60),(A.resultant(D,'r'),76),(Z.resultant(D,'r'),53),(fr.resultant(A,'r'),48)]
 n2=cc.from_dict({(m[0],0,125-m[2],0):int(v)%p for m,v in Nexact.to_dict().items()})
 assert n2.degrees()[0]==149
 V=univar(S.resultant(n2,'z'),p)
 lc=cc.from_dict({(0,0,m[2],0):int(b) for m,b in S.to_dict().items() if m[0]==3})
 assert univar(lc,p).gcd(V).degree()==0
 g=V
 for n,dz in rows:
    assert n.degrees()[0]<=dz
    U=univar(S.resultant(n,'z')*lc**(dz-n.degrees()[0]),p);g=g.gcd(U)
 j=37 if first else 72;X=flint.nmod_poly([0,1],p);assert g==X**j
 print('shared',('c9' if first else 'c10'),'xi residue',xi,('half' if orient==1 else 'double'),'unsaturated padded projections at 109 have common gcd T^'+str(j))

def main():
    source=sibling('erk12-late-surplus-two-three-z3-row-rank');dat=source.original_polynomials()
    cc=flint.fmpz_mpoly_ctx.get(('z','r','t','x'),'lex');z,r,t,x=cc.gens()
    a=pri(cc.from_dict(dat['fr']).resultant(cc.from_dict(dat['R3']),'r'));N=a//(z**29*(z-2)**17)
    assert a==z**29*(z-2)**17*N and N.degrees()==(149,0,125,0)
    cf,fs=N.factor();prod=cc.constant(int(cf))
    for f,k in fs:prod*=f**int(k)
    assert prod==N and int(cf)%109
    for ori in [1,2]:zero(ori,dat,N,fs)
    old=sibling('erk12-late-surplus-two-three-shared-double-extra-dirty-exclusion')
    mid=sibling('erk12-late-surplus-two-three-no-new-clean-shared-half-or-double')
    for typ,xi,ends in [('half',55,(36,37)),('quartic',71,(32,15))]:
        c,z,r,t,e,S,*_=old.form(typ,dat)
        p=109;ct=flint.nmod_mpoly_ctx.get(('z','r','t','x'),p,'lex')
        s=mid.specialize(S,ct,p,xi);n=mid.specialize(N,ct,p,xi)
        assert s.degrees()[0]==4 and n.degrees()[0]==149
        V=univar(s.resultant(n,'z'),p)
        assert V.degree()==984 and (int(V[984]),int(V[45]))==ends and not V.truncate(45)
        print(typ,'full marker V degree 984 and valuation 45 retained; top and first nonzero residues',*ends)
        for ori in [1,2]:
            for mode in ['r','x']:old_read(109,xi,ori,mode,dat,N)
    print('all active shared measured half/double possibilities excluded on the specified (2,3) chart only')
if __name__=='__main__':main()
