#!/usr/bin/env python3
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
from functools import reduce
from math import lcm,factorial
from fractions import Fraction
from itertools import combinations,combinations_with_replacement
import flint
base=Path(__file__).resolve().parent.parent;ss=spec_from_file_location('chow',base/'erk12-late-surplus-two-three-chow-clock-pencil'/'check.py');ch=module_from_spec(ss);ss.loader.exec_module(ch);cover=ch.cover;p=65537;P=cover.P
rows=[[Fraction(factorial(i)*factorial(j),factorial(i+j+1)*n) for i in range(2,7)] for j,n in zip(range(2,6),[1,3,8,20])];L=lcm(*(a.denominator for row in rows for a in row));weights=[[int(L*a) for a in row] for row in rows]
def make():
 c=flint.fmpq_mpoly_ctx.get(('z','r','t','y'),'lex');z,r,t,y=c.gens();ev=lambda f,v:f.compose(z,r,t,v);K=y*(y-2)*(y-z);Er=(y-1)*K;E=(y-r)*Er;Br=Er.integral('y')
 P=3*z*z-15*z+20;S0=z*z*P*(z-2);D5=lambda v:132*v**5-330*v**4+300*v**3-120*v*v+20*v-1
 L=lambda v:S0*D5(2*t)+(v-2)*(8*D5(z*t)-z*z*P*D5(2*t));k=(r-2)*(r-z);V=1+(r-1)*(2*z+1-3*r);d=3*L(r);n=-2*S0*D5(t*r)-15*(ev(Br,r)//r)*L(r);W=2*n*n;C=r*k*k*d*n;tau=2*k*V*d*n-5*r*(r-1)*k**3*d*d;S=-W*K*K.derivative('y')-5*C*Er+5*tau*Br
 a=[]
 for sh in [S,E]:
  q=sh.integral('y');a.append([c.from_dict({(i,j,k,0):v for (i,j,k,l),v in q.to_dict().items() if l==b}) for b in range(2,7)])
 co=[]
 for v in a:
  cc=lcm(*(int(x.q) for aa in v for x in aa.to_dict().values()));co.append([w*cc for w in v])
 ii=flint.fmpz_mpoly_ctx.get(('z','r','t','x'),'lex');zz,rr,tt,xx=ii.gens();vec=[[ii.from_dict({tuple(map(int,k)):int(n.p) for k,n in v.to_dict().items()}) for v in vs] for vs in co]
 hs=[[sum((v*tt**(4-j)*n for j,(v,n) in enumerate(zip(row,mm))),ii.constant(0)) for mm in weights] for row in vec]
 ps0=[hs[0][i]*hs[1][j]-hs[0][j]*hs[1][i] for i,j in combinations(range(4),2)];gs=reduce(lambda a,b:a.gcd(b),ps0);fac=gs.factor()[1];print('minor content apart from the numerical scale:', sorted((str(u),int(e)) for u,e in fac))
 assert {str(u):int(e) for u,e in fac}=={'t':1,'r - 2':2,'z - 2':2,'z - r':2}
 q0=ch.chow(*hs);q,rem=divmod(q0,gs**3);assert not rem;q=q//q.content()
 assert q.degrees()==(30,21,48,0) and len(q.to_dict())==21037 and int(q(6,187,1004,230))%1009==576
 print('scale-marker pencil: primitive degrees (30,21,48); 21037 terms; generic probe 576 mod 1009')
 return q

def main():
 q=make();old=ch.pencil();d=cover.d
 init=[cover.trf(f) for f in [d['M'],cover.T,d['fr'],d['R3'],old,q]];fv=[ch.convert(v) for v in init]
 # The raw integer moment coefficients determine the highest-scale cancellation.
 qvs=[]
 for i,j in combinations_with_replacement(range(5),2):
  row=[]
  for a,b,c,e in [(0,2,1,1),(0,3,1,2),(1,3,2,2)]:
   w=weights[a][i]*weights[b][j]-weights[c][i]*weights[e][j]
   if i!=j:w+=weights[a][j]*weights[b][i]-weights[c][j]*weights[e][i]
   row.append(w)
  qvs.append(sum(u*v for u,v in zip([-3,14,-84],row)))
 assert [qvs[k] for k in [0,1,2,5]]==[0,0,1742400,-1633500]
 assert (weights[0][0]*weights[2][0]-weights[1][0]**2)%p and (1633500%p)
 z0=cover.full_zero_sections();keep=P([1]);tracks=[]
 for h,e in z0.factor()[1]:
  _,v=cover.run(h,fv);tracks.append((h.degree(),bool(v)))
  if v:keep*=h
 assert keep.degree()==10 and all(h.degree()==1 for h,e in keep.factor()[1])
 print('integral test: 251 geometric base values to ten prime-field values; z factors',sorted(int(h[0]) for h,e in keep.factor()[1]))
 # At a pole in t both original U_2,U_3 must reduce to zero. They depend only on (z,r,x).
 U=[{tuple(map(int,k)):int(n) for k,n in v.items()} for v in cover.old.Uraw[:2]]
 rr=init+[cover.trf(f) for f in (cover.X,d['A'],d['Zq'])]+U;data=[cover.prepare(f,2,max(k[2] for k in f),1,3) for f in rr];pole=cover.clock(init[1],2,81);g=P([1]);orbits=[]
 for h,e in pole.factor()[1]:
  _,out=cover.run(h,data)
  if out:orbits.append(list(map(int,h)));g*=h
 assert sorted(orbits)==[[0,1],[2004,41326,1],[5998,57699,1],[65533,1]]
 assert g.degree()==6 and g.gcd(keep)==P([0,1]) and (keep*g//g.gcd(keep)).degree()==15
 print('scale-pole orbits (ascending coefficients):',sorted(orbits));print('ten integral base values, six scale-pole base values, intersection 0; fifteen finite or sixteen projective reductions')
if __name__=='__main__':main()
