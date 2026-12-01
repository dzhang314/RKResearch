"""Physical four-stage tap solves, four-column local Legendre fits, and independent exact fixed-diagonal norm."""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import reduce
from math import lcm
from flint import fmpq_mpoly_ctx as QQ,fmpz_mpoly_ctx as ZZ,fmpq,fmpz_poly as Z,nmod_poly as F,fq_default_ctx as FF,fq_default_poly_ctx as PP,fmpz_mod_poly_ctx as PC
from hashlib import sha256
import json
D=Path(__file__).resolve().parent
lit=SourceFileLoader('fixedDirtyRawWords',str(D.parent/'sdirk-eight-depth-nine-unequal-ratios-finite-diagonals/direct.py')).load_module()
def rational(n):
 A=QQ.get(('u','v'));u,v=A.gens();g=fmpq(1,n);T=ZZ.get(('u','v'));h=g**4*u**3*(u-1)**2*(u-2)*v**3*(v-1)**2*(v-2);q=lit.old.qco(g,u,v);s,r=divmod(q[0]*q[3]-q[1]*q[2],168955354770571264*h**3);assert r.is_zero();G=lit.redQ(g,u,v)
 ans=[]
 for z in [s,G]:
  d=z.to_dict();lc=lcm(*(int(c.denominator)for c in d.values()));w=T.from_dict({k:int(c*lc)for k,c in d.items()});ans.append(w//w.content())
 return ans
def seed(H,n):
 def table(z):
  d=z.to_dict();m,y=z.degrees();return [Z([d.get((i,j),0)for i in range(m+1)])for j in range(y+1)]
 tr=[table(z)for z in H];vals=[]
 for u in range(-270,271):
  a,b=[Z([w(u)for w in t])for t in tr];i,j=a.degree(),b.degree();m=18;y=15
  if min(i,j)<0 or(i<m and j<y):v=0
  else:v=int(a.resultant(b))*(int(a[i])**(y-j)if i==m else (-1)**(y*(m-i))*int(b[j])**(m-i))
  vals.append(v)
 # Independent original norm by 541 complete integer u-sections.
 f=Z([]);bs=Z([1]);x0=-270;fac=1
 while vals:
  q,r=divmod(vals[0],fac);assert r==0;f+=q*bs;vals=[b-a for a,b in zip(vals,vals[1:])];bs*=Z([-x0,1]);x0+=1;fac*=max(1,bs.degree())
 f=f//f.content();assert f.degree()==540
 if n==6:f,r=divmod(f,Z([-2,1])**4);assert r.is_zero()and f(2)
 return f if f.leading_coefficient()>0 else -f
def sufficient(f,rec):
 for p,parts in rec['partitions']:
  x=F([0,1],p);z=F(list(map(int,f)),p);assert z.degree()==f.degree()and z.gcd(z.derivative()).is_one()
  # Frobenius gcd degrees count all factors whose degrees divide each possible k.
  frob=x
  for k in range(1,max(parts)+1):
   frob=pow(frob,p,z);assert (frob-x).gcd(z).degree()==sum(d for d in parts if not k%d)
def four(K,g,u,a,rev):
 z=K(0);o=K(1);B=1+2*u-u*u;k=4*u-B*(2-u);t=g*u;h=[z,t,2*t,a-g];s21=2*t*(3*u-2)/k;rows=[[],[t],[2*t-s21,s21]]
 def reads(ns):
  nH=[sum((q*w for q,w in zip(r,h)),z)for r in ns];D=[g*g/2+g*w-w*w/2+y for w,y in zip(h,nH)];return nH,D
 def eq(v):
  nn=rows+[v];nH,d=reads(nn);sy=lambda y:sum((c*x for c,x in zip(v,y)),z)
  return [sy([o]*4)-h[3],2*sy([v*v for v in h])-sy(nH)-h[3]*nH[3],h[3]*d[3]-B*sy(d)]
 def solve(mat,Y):
  det=lit.old.det(mat);assert not det.is_zero()
  return [lit.old.det([list(r[:j])+[y]+list(r[j+1:])for r,y in zip(mat,Y)])/det for j in range(len(Y))]
 e=eq([z,z,z]);M=list(zip(*[[y-x for y,x in zip(eq([o if j==i else z for j in range(3)]),e)]for i in range(3)]));last=solve(M,[-v for v in e]);assert all(v.is_zero()for v in eq(last));d=[2*v/(g*g)for v in reads(rows+[last])[1]]
 nodes=[1-g-y if rev else g+y for y in h];L=lambda x:70*x**4-140*x**3+90*x*x-20*x+1
 data=solve([[o,x,x*x,y]for x,y in zip(nodes,d)],[L(x)/y for x,y in zip(nodes,d)]);return data[3],PP(K)(data[:3])
def go(dir,n):
 rec=json.loads((dir/'controls.json').read_text());H=rational(n);f=seed(H,n);assert sha256(repr(list(map(int,f))).encode()).hexdigest()==rec['sha'];sufficient(f,rec);print('541 exact independent rational rooted-word and physical Legendre sections; all complete modular Frobenius degrees recover positive strict irreducible degree',f.degree())
 for r in rec['places']:
  phi=F(r['phi'],r['p']);p=r['p'];assert (F(list(map(int,f)),p)%phi).is_zero()and phi.gcd(phi.derivative()).is_one();K=FF(modulus=PC(p)(r['phi']),var='u')if phi.degree()>1 else FF(p,1);U=K.gen()if phi.degree()>1 else K(-int(phi[0])*pow(int(phi[1]),-1,p)%p);V=K(r['v']);g0=pow(n,-1,p);g=K(g0);P=PP(K);ws=[]
  for w in H:
   d=w.to_dict();ws.append(P([sum((int(q)*U**int(i)for(i,j0),q in d.items()if j0==j),K(0))for j in range(int(w.degrees()[1])+1)]))
  assert [w.degree()for w in ws]==[18,15]and ws[0].gcd(ws[1])==P([-V,1]);q=lit.old.qco(g0,U,V);a,d=q[1]/q[0],q[2]/q[0];B,A=four(K,g,U,a,False);E,C=four(K,g,V,d,True);res=B*C**2-E*A**2;enc=lambda a:list(map(int,a.to_list()));assert [enc(a),enc(d)]==r['cl'] and [enc(res[i])for i in range(5)]==r['coeffs'] and all(not res[i].is_zero()for i in range(5))
  print('p',p,'u-degree',phi.degree(),'two literal quadruples and both true fourth tap systems; all five original coefficients independently nonzero')
