"""Independent original Hasse jets, then all scalar x determinants and Newton interpolation of their v coefficients."""
from certify import C,D,raw,factors,places,lines,Z,F,K
from fits import heads,build
from math import comb
import json
def cfs(k):
 d={(i,j):int(y)for i,j,y in raw[k]};mg,mv=[max(t[j]for t in d)for j in (0,1)];return [K([d.get((i,j),0)for i in range(mg+1)])for j in range(mv+1)]
def evals(a,g,p):
 d=a.to_dict();powers=[pow(g,i,p)for i in range(a.degrees()[0]+1)];nv,nx=map(int,a.degrees()[1:]);z=[[0]*(nv+1)for _ in range(nx+1)]
 for(i,v,x),c in d.items():z[x][v]+=int(c)*powers[i]
 return [F([a%p for a in s],p)for s in z]
def step(f1,p):return F([int(t)for t in f1],p)
def scalar(a,b,p):
 m=len(a)-1;n=len(b)-1;a,b=F(a,p),F(b,p);ma,nb=a.degree(),b.degree()
 if ma<0 or nb<0 or (ma<m and nb<n):return 0
 return int(a.resultant(b))*pow(int(a.leading_coefficient()),n-nb,p)*pow(int(b.leading_coefficient()),m-ma,p)*(-1 if (m-ma)*n%2 else 1)%p
def interp(ys,p):
 u=F([],p);basis=F([1],p);z=F([0,1],p);j=0
 while ys:
  u+=basis*ys[0];ys=[(b-a)%p for a,b in zip(ys,ys[1:])];basis=basis*(z-j)*pow(j+1,-1,p);j+=1
 return u
def run():
 targets=json.loads((D/'direct-targets.json').read_text());fs=[*heads(),*build()[0]];M=cfs('D42')
 for name,f0 in factors.items():
  m=K(f0);ln=lines[name];z=-K(list(map(int,ln['site'])))/int(ln['den']);powers=[K([1])]
  for i in range(18):powers.append(powers[-1]*z%m)
  val=lambda a,k:sum(((a[j]%m)*powers[j-k]*comb(j,k)for j in range(k,len(a))),K([]))%m
  k=ln['mult'];assert all(not val(M,j)for j in range(k))and val(M,k)
  if name in ('72','42','84'):assert not val(cfs('D9'if name=='84'else'L'),0)
  else:assert z==K([{'3:1':2,'3:2':1,'3:3':0}[name]])
  for nk,p,g,d,rest in targets:
   if nk!=name:continue
   rv=F(d,p);sc=[evals(z,g,p)for z in fs];xx=[];rho=F([0,1],p);points=166
   for v in range(points):xx.append([[int(J(v))for J in row]for row in sc])
   for l,(i,j)in enumerate(((0,2),(1,2),(0,3),(1,3))):
    cap=3*max(z.degree()for z in sc[j])+(j+11)*max(z.degree()for z in sc[i]);ys=[scalar(line[i],line[j],p)for line in xx]
    r=interp(ys[:cap+1],p);assert all(int(r(t))==b for t,b in enumerate(ys));assert list(map(int,r%rv))==rest[l]
   assert rv.gcd(step(rest[0],p)).gcd(step(rest[1],p)).gcd(step(rest[2],p)).gcd(step(rest[3],p)).is_one()
  print(name,'original-field Hasse jets and two independent 166-site scalar resultant grids; all four quotient remainders matched',flush=True)
if __name__=='__main__':run()
