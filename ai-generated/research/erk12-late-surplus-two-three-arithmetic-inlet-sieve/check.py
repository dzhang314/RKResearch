#!/usr/bin/env python3
"""All-residue integral-fibre exclusion and exact bounded-height integer sieve."""
import importlib.util
from pathlib import Path
from math import factorial,gcd
import flint
SIB=Path(__file__).resolve().parent.parent
p0=SIB/'erk12-late-surplus-two-three-z3-row-rank'/'check.py'
spec=importlib.util.spec_from_file_location('original_rk12_inlet',p0)
src=importlib.util.module_from_spec(spec);spec.loader.exec_module(src)
dat=src.original_polynomials()
assert set(dat)=={'M','fr','R3','A','Zq'}
assert {k:tuple(max(n[i] for n in row) for i in range(4)) for k,row in dat.items()}=={'M':(135,85,0,0),'fr':(4,4,5,0),'R3':(34,18,10,0),'A':(8,4,0,2),'Zq':(5,3,5,3)}
D5=lambda X:132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
def zrow(p,z0):
 P0=(3*z0*z0-15*z0+20)%p
 if z0 in [0,1,2] or not P0:return None,'clock'
 def zspec(a):
  dd={}
  for (i,j,k,h),v in a.items():
    key=(j,k,h);dd[key]=(dd.get(key,0)+int(v)*pow(z0,i,p))%p
  return {k:v for k,v in dd.items() if v}
 d={k:zspec(v) for k,v in dat.items()}
 mpoly=flint.nmod_poly([d['M'].get((j,0,0),0) for j in range(86)],p)
 if mpoly.degree()!=85:return None,'M leader'
 ok=[];bad=[]
 unit,factors=mpoly.factor();product=flint.nmod_poly([unit],p)
 for h,mul in factors:product*=h**mul
 assert product==mpoly and sum(h.degree()*mul for h,mul in factors)==85
 for h,mul in factors:
  irr=flint.fmpz_mod_poly_ctx(p)([int(v) for v in h.coeffs()]);assert irr.is_irreducible()
  C=flint.fq_default_ctx(modulus=irr,fq_type='FQ_NMOD');R=flint.fq_default_poly_ctx(C);X=R.gen();r=C.gen();one=C.one();zero=C.zero();z=C(z0)
  assert C.degree()==h.degree() and R([C(int(v)) for v in h.coeffs()])(r)==0
  def spec(u,ind,vs):
   assert all(k[j]==0 for k in u for j in range(3) if j!=ind and j not in vs)
   ma=[max(k[j] for k in u) if u else 0 for j in range(3)];dv={j:[one] for j in vs}
   for j in vs:
    for _ in range(ma[j]):dv[j].append(dv[j][-1]*vs[j])
   out=[zero]*(ma[ind]+1)
   for k,v in u.items():
    val=C(v)
    for j in vs:
     if k[j]:val*=dv[j][k[j]]
    out[k[ind]]+=val
   return R(out)
  def run():
   f=spec(d['fr'],1,{0:r});rr=spec(d['R3'],1,{0:r})
   if f.degree()<5 and rr.degree()<10:return 'B.tlead'
   gt=f.gcd(rr)
   if gt.degree()==0:return 'T0'
   if gt.degree()!=1:return 'B.tgcd'+str(gt.degree())
   t=-gt[0]/gt[1];a=spec(d['A'],2,{0:r});b=spec(d['Zq'],2,{0:r,1:t})
   if a.degree()<2 and b.degree()<3:return 'B.xlead'
   gx=a.gcd(b)
   if gx.degree()==0:return 'X0'
   if gx.degree()!=1:return 'B.xgcd'+str(gx.degree())
   x=-gx[0]/gx[1]
   if t*r*(r-1)*(r-2)*(r-z)*x*(x-1)*(x-2)*(x-z)*(x-r)==0:return 'B.collision'
   Pz=C(P0);l0=D5(2*t);lm=(8*D5(z*t)/(z*z*Pz)-l0)/(z-2)
   if lm==0:return 'B.lam'
   xi=t*(2-l0/lm);F=X*D5(X);Fxi=F(xi)
   if Fxi==0:return 'B.pole'
   wd=3*(l0+(X-2)*lm);wn=-2*X*D5(t*X)
   if wd(r)*wd(x)==0:return 'B.wd'
   Kr=X*(X-2)*(X-z);Er=(X-1)*Kr;E=(X-r)*Er;J=lambda q:R([zero]+[v*pow(i+1,-1,p) for i,v in enumerate(q.coeffs())])
   Br=J(Er);S5=-(X*(z-2)**2+z*z-7*z+12)*Pz.inverse();D=S5+(3+z+r)*C(5).inverse();Bs=J(X*Er)+(5*S5+3+z)*Br
   M=wn-5*Br*wd;mr,mx=M(r)/wd(r),M(x)/wd(x)
   if mr*E(x)*D(r)*D(x)==0:return 'B.fit'
   cs=Kr(r)**2/(2*mr);v=r+r*(r-1)*(2*z+1-3*r-5*cs);tau=v*(r-2)*(r-z)/mr
   ps=-Kr*Kr.derivative()-5*cs*Er;de=(ps(x)-tau*(mx-5*E(x)))/E(x);phi=cs-(X-r)*tau-de*D
   u,rem=divmod(phi*M-(Kr*Kr*C(2).inverse()+de*Bs)*wd,Kr*(X-r)*(X-x))
   if rem:return 'A0' # known distinct old normalized clocks; exact homogeneous charge must divide
   if u.degree()!=2:return 'B.ylead'
   G=X*(X-2*t)*(X-z*t)*(X-r*t)*(X-x*t)
   P0a,ra=divmod(F*(xi*G(xi))-Fxi*X*G,X-xi)
   P1a,rb=divmod(-t*F*G(xi)+Fxi*t*G,X-xi);assert not ra and not rb
   m0=lambda P,j:sum((a*(factorial(i)*factorial(j)*pow(factorial(i+j+1),-1,p)%p) for i,a in enumerate(P.coeffs())),zero)
   aa=[R([m0(P0a,j),m0(P1a,j)])*C(sc).inverse() for j,sc in zip(range(2,6),[1,3,8,20])]
   bb=[R([m0(X*G,j),-t*m0(G,j)])*C(sc).inverse() for j,sc in zip(range(2,6),[1,3,8,20])]
   W=lambda i,j:aa[i]*bb[j]-aa[j]*bb[i]
   A,B,H=W(2,3),-W(1,3),W(1,2);D,E,Ff=W(1,2)+W(0,3),-W(0,2),W(0,1)
   dd=A*(D*Ff-E*E)-B*(B*Ff-E*H)+H*(B*E-D*H)
   assert dd.degree()<=6
   gy=u.gcd(dd)
   if gy.degree()==0:return 'Y0'
   return 'B.ygcd'+str(gy.degree())
  a=run();(bad if a.startswith('B.') else ok).append((h.degree(),int(mul),a))
 return (not bad),[sorted(ok),sorted(bad)]

def sieve(H,rows):
 width=2*H+1; mask=(1<<width)-1
 goods={}
 for p,ss in rows:
  cache=[mask]
  denom=(1<<p)-1
  for b in range(1,p):
   allowed=sum(1<<((z*b+H) % p) for z in set(range(p))-ss)
   value=allowed*((1<<(p*((width+p-1)//p)))-1)//denom
   cache.append(value&mask)
  goods[p]=cache
 out=[]
 for b in range(1,H+1):
  bit=mask
  for p in goods:
   bit&=goods[p][b%p]
   if not bit:break
  while bit:
   q=bit&-bit;a=q.bit_length()-1-H;bit-=q
   if gcd(abs(a),b)==1:out.append((a,b))
 return sorted(out)

PRIMES=(101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181)
H=100000
def main():
 rows=[]
 for p in PRIMES:
  ss=set(); signed=0
  for z in range(p):
   yes,ev=zrow(p,z)
   if yes:
    assert not ev[1] and sum(f*m for f,m,_ in ev[0])==85
    if (p,z)==(101,6):assert ev[0]==[(3,1,'Y0'),(6,1,'Y0'),(29,1,'Y0'),(47,1,'Y0')]
    ss.add(z);signed+=len(ev[0])
  rows.append((p,ss))
  allow=sorted(set(range(p))-ss)
  print(str(p)+': excluded '+str(len(ss))+' classes, '+str(signed)+' irreducible fibres checked; not excluded '+','.join(map(str,allow)),flush=True)
 out=sieve(H,rows)
 print('reduced rational survivors at height '+str(H)+': '+', '.join(str(a)+'/'+str(b) for a,b in out),flush=True)
 assert out==[(-42333,23252),(0,1),(1,1),(2,1),(3,1),(4,1),(5,3)]
 p=193;z=-42333*pow(23252,-1,p)%p;assert z==79
 good,ev=zrow(p,z);assert good and ev==[[(1,1,'Y0'),(84,1,'Y0')],[]]
 print('the remaining -42333/23252 reduces to 79 modulo 193: both fibres of degrees 1,84 are excluded',flush=True)
if __name__=='__main__':main()
