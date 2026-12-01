"""Two bounded bivariate integer resultants; deterministic source and fresh complete input check."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from flint import fmpz_mpoly_ctx as ZZ,nmod_mpoly_ctx as MM,fmpq_poly as Q,fmpz_poly as Z,nmod_poly as F
from functools import reduce
from math import prod
from hashlib import sha256
from sympy import prevprime
D=Path(__file__).resolve().parent;R=D.parent
small=SourceFileLoader('mainQPrimarySmall',str(R/'sdirk-eight-depth-nine-quartic-rank-small-curve-impossible/certify.py')).load_module();X=small.X;A=X.V.A
def prep():
 E,S,_=small.input_();rr=small.drop(E[0].resultant(E[1],2));M=small.pos(next(f for f,k in rr.factor()[1]if f.degrees()==(52,28)));return E,S,M
def conv(z,p,n=3):
 K=MM.get(('g','s','r')[:n],p);return K.from_dict({k:int(a)%p for k,a in z.to_dict().items()})
def digest(z):return sha256(repr(sorted((tuple(map(int,k)),int(a))for k,a in z.to_dict().items())).encode()).hexdigest()
def crtinner(e,S,p):
 hh=lambda z:sum(abs(int(a))for a in z.to_dict().values()).bit_length();m,n=map(int,(e.degrees()[2],S.degrees()[2]));gr=int(e.degrees()[0])*n+int(S.degrees()[0])*m;tot=lambda z:max(int(j+k)for i,j,k in z.to_dict());sr=tot(e)*n+tot(S)*m-m*n;bound=hh(e)*n+hh(S)*m;assert (m,n,gr)==(5,18,318)
 cs=[0]*((gr+1)*(sr+1));M0=1;count=0
 while M0<=2**(bound+1):
  a,b=conv(e,p),conv(S,p);assert a.degrees()[2]==m and b.degrees()[2]==n;z=a.resultant(b,2);zs=[0]*len(cs)
  for(i,j,k),v in z.to_dict().items():zs[int(i)*(sr+1)+int(j)]=int(v)
  inv=pow(M0,-1,p);cs=[t+M0*((h-t)*inv%p)for t,h in zip(cs,zs)];M0*=p;p=int(prevprime(p));count+=1
 ds={(i//(sr+1),i%(sr+1)):a if a*2<M0 else a-M0 for i,a in enumerate(cs)if a};q=A.from_dict(ds);ct=q.content()if q.leading_coefficient()>0 else -q.content();w=q//ct;assert w.degrees()==(gr,sr)
 return w,dict(cap=[gr,sr],l1=[hh(e),hh(S)],bound=bound,primes=count,modbits=M0.bit_length(),terms=len(ds),content=str(ct),sha=digest(w))
def generate(E,S):
 zz=[crtinner(e,S,2**31-1)for e in E[:2]];assert [i['bound']for w,i in zz]==[1122,1104]and [i['primes']for w,i in zz]==[37,36]
 for w,i in zz:print('original bounded inner',i,flush=True)
 return [w for w,i in zz],[i for w,i in zz]
def sixth(E,S,M,W):
 def at(z,*coords):return sum(int(a)*6**int(z.degrees()[0]-k[0])*prod(v**int(j)for v,j in zip(coords,k[1:]))for k,a in z.to_dict().items())
 assert at(M,4)==0 and all(not at(f,4,4)for f in [*E,S]) and all(not at(w,4)for w in W)
 print('original common linear division at gamma=1/6, sigma=4, pi=4 for both complete norms',flush=True)
