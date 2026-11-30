from rk8_rank_finite import *
from functools import lru_cache
from itertools import permutations
from math import lcm,gcd
from projectors import recon,ures
@lru_cache(None)
def original():
 Q,F,G,*_=geometry0();ds,_,p=base();rs=[Q,Y*Q,F,G];mat=[[coef(q,1,i) for i in range(4)] for q in rs];H=red(sum(((-1)**sum(k>l for j,k in enumerate(v) for l in v[j+1:])*red(mat[0][v[0]]*mat[1][v[1]]*mat[2][v[2]]*mat[3][v[3]]) for v in permutations(range(4))),zz));polys=[ds[0],ds[1],H];K=NF(Qq([-2,0,1]));
 def ar(q):
  dd=q.to_dict();assert all(not(i or j or t) for i,j,s,t,v in dd);return [Qq([dd.get((0,0,i,0,v),0) for v in range(2)]) for i in range(1+q.degrees()[2])]
 def back(a):return cc.from_dict({(0,0,i,0,k):c for i,z in enumerate(a) for k,c in enumerate(z.coeffs()) if c})
 def divs(a,b):
  b=K.mon(b);a=K.tr(a);qq=[Qq([])]*(len(a)-len(b)+1)
  for k in range(len(a)-len(b),-1,-1):
   c=a.pop();qq[k]=c
   for j,w in enumerate(b[:-1]):a[j+k]-=K.mul(c,w)
  assert not any(a);return K.tr(qq)
 contents=[]
 for z in polys:
  gs=[ar(coef(z,3,i)) for i in range(1+z.degrees()[3])];g=gs[0]
  for w in gs[1:]:g=K.gcd(g,w)
  contents.append(g)
 gg=K.gcd(K.gcd(contents[0],contents[1]),contents[2]);a=back(gg);N=norm(a);fac=[(z.degrees()[2],k,str(z)[:55]) for z,k in N.factor()[1]];print('same-literal three row parents, individual & common original s content',[z.degrees()[2:4] for z in polys],[len(w)-1 for w in contents],len(gg)-1,fac,flush=True);assert all(not p%q for q,k in N.factor()[1]);out=[]
 for z in polys:
  q=sum((back(divs(ar(coef(z,3,i)),gg))*t0**i for i in range(1+z.degrees()[3])),zz);assert not red(q*a-z);out.append(q)
 print('proper actual two-dimension projected degrees', [z.degrees()[2:4] for z in out],flush=True);return out

def intdata(q):
 dd=q.to_dict();den=lcm(*(int(v.q) for v in dd.values()));nn=0
 for v in dd.values():nn=gcd(nn,int(v*den))
 return [[Z([int(dd.get((0,0,s,t,v),0)*den)//nn for t in range(1+q.degrees()[3])]) for s in range(1+q.degrees()[2])] for v in range(2)]

def proj2(f,h):
 a,b=map(intdata,(f,h));m,n=int(f.degrees()[2]),int(h.degrees()[2]);D=m*int(h.degrees()[3])+n*int(f.degrees()[3]);T0=-D//2;v0=-(m+n)//2;rows=[[],[]];
 for t in range(T0,T0+D+2):
  a0,a1,b0,b1=[Z([c(t) for c in w]) for w in (*a,*b)];yy=[int(ures(a0+v*a1,b0+v*b1,m,n)) for v in range(v0,v0+m+n+2)];p=recon(yy[:-1],v0);assert p(v0+m+n+1)==yy[-1];p=p%Z([-2,0,1]);rows[0].append(int(p[0]));rows[1].append(int(p[1]));
 z=[recon(v[:-1],T0) for v in rows];assert all(a(T0+D+1)==b[-1] for a,b in zip(z,rows));g=gcd(int(z[0].content()),int(z[1].content()));return [f//g for f in z] if g else z
