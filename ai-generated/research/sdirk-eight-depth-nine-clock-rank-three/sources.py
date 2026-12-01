"""Exact bivariate Sylvester determinants by bounded centered CRT. No guessed degree in gamma."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import reduce
from hashlib import sha256
from flint import fmpz_mpoly_ctx as ZZ,nmod_mpoly_ctx as MM,nmod_poly as F,fmpz_poly as Z,fmpq_poly as Q
from sympy import prevprime,nextprime
from math import prod
import sys,json
D=Path(__file__).resolve().parent;R=D.parent
S=SourceFileLoader('clockRankTwoSources',str(R/'sdirk-eight-depth-nine-rank-loss-three-vertical-curves/source.py')).load_module();q=S.q
oldpath=R/'sdirk-eight-depth-eight-clean-double-one-six-field-cover';sys.path.insert(0,str(oldpath))
norm=SourceFileLoader('clockRankTwoTransform',str(oldpath/'projection.py')).load_module()
ff=SourceFileLoader('clockRankTwoEdges',str(R/'sdirk-eight-depth-nine-simultaneous-rank-loss-impossible/faces.py')).load_module()
import ring as oldf
def pos(p):return p//(p.content()if p.leading_coefficient()>0 else -p.content())
def digest(z):return sha256(repr(sorted((tuple(map(int,k)),int(a))for k,a in z.to_dict().items())).encode()).hexdigest()
def lift(e,f,alt=False):
 dg=lambda a,i:int(a.degrees()[i]);ht=lambda a:sum(abs(int(x))for x in a.to_dict().values()).bit_length();tot=lambda a:max(int(j+k)for i,j,k in a.to_dict());m,n=dg(e,2),dg(f,2);cap=dg(e,0)*n+dg(f,0)*m;smax=tot(e)*n+tot(f)*m-m*n;bd=ht(e)*n+ht(f)*m;N=(1+cap)*(1+smax);p=(int(nextprime((1<<30)+1000))if alt else (1<<31)-1);A=[0]*N;m0=1;np=0
 while m0<=1<<(bd+1):
  K=MM.get(('g','s','p'),p);red=lambda a:K.from_dict({k:int(v)%p for k,v in a.to_dict().items()});ea,fa=red(e),red(f);assert (ea.degrees()[2],fa.degrees()[2])==(m,n)
  r=ea.resultant(fa,2);vals=[0]*N
  for(i,j,k),v in r.to_dict().items():assert int(i)<=cap and int(j)<=smax and not k;vals[int(i)*(smax+1)+int(j)]=int(v)
  inv=pow(m0,-1,p);A=[a+m0*((v-a)*inv%p)for a,v in zip(A,vals)];m0*=p;p=int(nextprime(p)if alt else prevprime(p));np+=1
 out=pos(S.A.from_dict({(i//(smax+1),i%(smax+1)):v if 2*v<m0 else v-m0 for i,v in enumerate(A)if v}))
 print('bounded inner',out.degrees(),'cap',(cap,smax),'L1 bits',(ht(e),ht(f)),'coefficient bound',bd,'primes',np,'modulus bits',m0.bit_length(),'digest',digest(out),flush=True)
 return out
def cover(E,alt=False):
 a,b,w=[lift(E[0],E[i],alt)for i in(1,2,4)];c=a.gcd(b);assert c.degrees()==(235,60)
 src=json.loads((R/'sdirk-eight-depth-nine-rank-loss-three-vertical-curves/controls.json').read_text());g,s=S.A.gens();h=g**44
 for x,m in zip(src,(3,2,1)):h*=S.A.from_dict({(i,j):int(v)for i,j,v in x['C']})**m
 M,r=divmod(c,h);assert r.is_zero();M=pos(M);assert M.degrees()==(173,42)and w.degrees()==(368,135)
 print('complete integer M and first input',digest(M),digest(w),'gcd quotient after exactly the three previously pinned vertical factors and origin',flush=True);return M,w
