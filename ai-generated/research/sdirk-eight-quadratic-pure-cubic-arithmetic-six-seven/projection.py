"""Exact bounded split-prime reconstruction of the two genuine regular arithmetic fifth projections."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-quadratic-pure-cubic-arithmetic-six-seven-exceptional-fourth'))
from arithmetic_head import *
from flint import fmpz_mpoly_ctx as Zctx,fmpz_poly
from sympy import nextprime,sqrt_mod
from math import factorial
from time import perf_counter as cl
def pp(f):
 C=Zctx.get(('s','t'));alpha=f.to_dict();ds=[int(a.q) for a in alpha.values()]
 from math import lcm,gcd
 d=lcm(*ds);a1={e:int(a.p)*(d//int(a.q)) for e,a in alpha.items()};gg=gcd(*a1.values())
 return [C.from_dict({(e[1],e[2]):a//gg for e,a in a1.items() if e[3]==k}) for k in (0,1)]
def projected(bs):
 d=lambda w:w.to_dict()
 aa,bb=pp(bs[0]);cc,dd=pp(bs[1]);a,b,c,d=map(d,(aa,bb,cc,dd))
 m,n=[z.degrees()[1] for z in bs];targ=m*bs[1].degrees()[2]+n*bs[0].degrees()[2]
 def l1(a,b):return sum(abs(int(h)) for h in a.values())+2*sum(abs(int(h)) for h in b.values())
 bound=factorial(m+n)*l1(a,b)**n*l1(c,d)**m
 qa=[0]*(targ+1);qb=[0]*(targ+1);modulus=1;pr=2**59+133;ns=0;now=cl()
 while modulus<=2*bound:
  pr=int(nextprime(pr));
  if pr%8 not in (1,7):continue
  v0=int(sqrt_mod(2,pr));C=nmod_mpoly_ctx.get(('s','t'),pr)
  def zp(a,b,V):
   return C.from_dict({k:(int(a.get(k,0))+V*int(b.get(k,0)))%pr for k in a.keys()|b.keys()})
  residues=[]
  for v1 in (v0,-v0):
   f,h=zp(a,b,v1),zp(c,d,v1);assert f.degrees()[0]==m and h.degrees()[0]==n
   r=f.resultant(h,0);residues.append({j:int(x) for (k,j),x in r.to_dict().items()})
  r0,r1=residues;iv2=pow(2,-1,pr);iv=pow(2*v0,-1,pr);it=pow(modulus,-1,pr)
  for j in range(targ+1):
   x,y=r0.get(j,0),r1.get(j,0);u=(x+y)*iv2%pr;w=(x-y)*iv%pr
   qa[j]+=modulus*((u-qa[j])*it%pr);qb[j]+=modulus*((w-qb[j])*it%pr)
  modulus*=pr;ns+=1

 for j in range(targ+1):
  if qa[j]*2>modulus:qa[j]-=modulus
  if qb[j]*2>modulus:qb[j]-=modulus
 assert max(map(abs,qa))<=bound and max(map(abs,qb))<=bound
 print('complete exact CRT',m,n,'grade bound',targ,'height',bound.bit_length(),'primes',ns,flush=True)
 return fmpz_poly(qa),fmpz_poly(qb)
@lru_cache(None)
def planes():
 A,B,ha,hb,H,D,S,L,F,dd,P2,M,MT,U,Pa,F2,St,Q,J,RR=buildall('arithmetic')
 B0=red(J*P2+RR*F);sp=ev(J,0,red(6+2*v-s));sp=red(sp*inv(op(sp,1,3)))
 e2=red((s-A)*(s-B));f=exact(ress(Q,B0,0),red(sp*e2**2))
 w1=exact(ress(Q,U,0),red(e2**4));w2=exact(ress(B0,U,0),red(e2**10))
 assert [z.degrees()[1:3] for z in (f,w1,w2)]==[(11,18),(16,42),(33,51)]
 return f,w1,w2
@lru_cache(None)
def study():
 f,w1,w2=planes();a,b=projected((f,w1));c,d=projected((f,w2))
 assert (a.degree(),b.degree(),c.degree(),d.degree())==(734,734,1115,1115)
 n1=a*a-2*b*b;n2=c*c-2*d*d;cross=a*d-b*c
 h=n1.gcd(n2).gcd(cross);h=h//h.content()
 fac=h.factor()[1];found={f.degree():j for f,j in fac}
 assert found=={6:4,12:4,22:2,32:1,64:1,454:1} and h.degree()==666
 prod=fmpz_poly([1])
 for n,k in fac:prod*=n**k
 assert h==prod or h==-prod
 print('original arithmetic projections degrees, orientation-consistent gcd and exact irreducible components',734,1115,666,sorted(found.items()),flush=True)
 from hashlib import sha256
 for label,z in zip(('Q-real','Q-radical','B-real','B-radical','gcd'),(a,b,c,d,h)):
  print('characteristic-zero coefficient digest',label,sha256((','.join(str(q) for q in z.coeffs())).encode()).hexdigest(),flush=True)
 return (a,b,c,d),fac
if __name__=='__main__':study()
