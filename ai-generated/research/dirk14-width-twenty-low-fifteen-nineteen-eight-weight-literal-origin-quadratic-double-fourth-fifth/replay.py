#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
from os import environ,pathsep
from itertools import product
from math import lcm
import runpy,sys
def load_engine(roots,direct):
 def path(stem,file):
  label="dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-"+stem
  return next(r/label/file for r in roots if (r/label/file).is_file())
 apply=runpy.run_path(str(path('finite-parameter-spectrum','replay.py')))['apply_extension']
 src=apply(path('projective-seventeen','replay.py').read_bytes(),path('rational-reducibility','all-roles.diff').read_bytes())
 hashes=runpy.run_path(str(path('projective-nineteen-complete','replay.py')))['HASHES']['ordinary.diff']
 assert sha256(src).hexdigest()==hashes[0]
 src=apply(src,path('projective-nineteen-complete','ordinary.diff').read_bytes())
 assert sha256(src).hexdigest()==hashes[1]
 assert src.count(b'\nfor t in range(20):')==1
 src=src[:src.rindex(b'\nfor t in range(20):')]
 env={'__name__':'degree_two_test'}
 exec(compile(src,'p19-ordinary','exec'),env)
 env['DIRECT']=direct
 return env
assert sys.argv[1:] in ([],["direct"])
here=Path(__file__).resolve().parent
roots=[Path(p) for p in environ.get("RK_M5_INPUT_ROOTS",str(here.parent)).split(pathsep)]
env=load_engine(roots,sys.argv[1:]==["direct"])
C,Rc=env['fq_default_ctx'],env['fq_default_poly_ctx']
J6,J7=env['J6'],env['J7']
p=19;q=p*p
from flint import fmpz_mod_poly_ctx
E=C(modulus=fmpz_mod_poly_ctx(p)([2,18,1]),var='u',fq_type='FQ_NMOD'); S=Rc(E)
U=S([2,18,1]);assert S(E.modulus().coeffs())==U
x=S.gen()
def data(a,b,s):
 m=2*lcm(*(k for k,e in s))
 F=C(p,m,'z',fq_type='FQ_NMOD'); R=Rc(F)
 us=R([2,18,1]).roots()
 assert len(us)==2 and all(k==1 for _,k in us)
 u=min((r for r,_ in us),key=lambda r:tuple(r.to_list()))
 t=a+b*u
 W=R(J7)+t*R(J6)
 raw=sorted(W.roots(),key=lambda re:tuple(re[0].to_list()))
 assert len(raw)==sum(k for k,e in s)
 assert sum(j for _,j in raw)==7 and W==W[7]*env['prod']((R.gen()-r)**j for r,j in raw)
 r=[r for r,j in raw]
 v=[r*R(J6)(r) for r in r]
 assert all(r) and all(v)
 return F,m,r,v,raw
from itertools import combinations,permutations
from math import prod
F,ex,roots,vs,raw=data(2,1,((1,2),(2,1),(3,1)))
R=Rc(F); Z=R.gen()
d=next(r for r,k in raw if k==2); simple=[r for r,k in raw if k==1]
vpoly=Z*R(J6)
zero,one=F(0),F(1)
BP,det,dot,unit=map(env.get,('BP','det','dot','unit'))
def prim(q,r):return sum(a*r**(j+1)/F(j+1) for j,a in enumerate(q.coeffs()))
def card(i,nodes):
 w=prod(R([-x,one]) for x in nodes if x!=i)
 return w/w(i)
def basis(first):
 f=[];g=[]
 for r in first:
  c=card(r,(zero,*first)); q=2*c.derivative()(r)
  f.append((c*c*R([1+q*r,-q])).derivative())
  g.append((c*c*R([r,-one])).derivative())
 return f,g

# H_j are the three live heads and H is the fourth. The fifth
# variable is its divided difference, not the raw fifth head.
def banks(first,h,H,f,g,Y,xi_prime,diagonal):
 nodes=(*first,d); hs=h+[H]
 block=[[z,r*z,r*r*z,vpoly(r)] for r,z in zip(nodes,hs)]
 def detrow(vals,x,last):
  return det([row+[u] for row,u in zip(block,vals)]+[
              [x,d*x+H,d*d*x+2*d*H,vpoly.derivative()(d),last]])
 P=Z*prod(Z-r for r in nodes)*(Z-d)
 scalars=[]
 for j in range(2):
  vals=[prim(Z**j*P,r) for r in nodes]
  B=detrow(vals,zero,zero)
  scalars.append((B,detrow(vals,one,zero)-B))
 G=Z*prod(Z-r for r in nodes)
 derivative_card=G/G.derivative()(d)
 cards=[card(r,(zero,*nodes)) for r in nodes]
 mark=[-c+c.derivative()(d)*derivative_card for c in cards]
 marks=[]; affines=[]
 for j in range(2):
  tests=[]; appended=[]
  coeffs=[[prim(Z**j*p,r) for p in mark] for r in nodes]
  dh=[prim(-Z**j*derivative_card,r) for r in nodes]
  for x in (zero,one,-one):
   vals=[dot(c,hs)+v*x for c,v in zip(coeffs,dh)]
   tests.append(detrow(vals,x,-H*d**j))
   appended.append(det([row+[u] for row,u in zip(block,vals)]+[
                       [f*f,f*g,g*g,zero,-Y*(f if j==0 else g)]]))
  assert appended[1]+appended[2]==2*appended[0]
  affines.append((appended[0],appended[1]-appended[0]))
  marks.append((tests[0],(tests[1]-tests[2])*(one/2),(tests[1]+tests[2])*(one/2)-tests[0]))
 lam=det(block)
 quads=[tuple(f*u-g*v for u,v in zip(marks[1],marks[0])),
        tuple(xi_prime*u+lam*v for u,v in zip(marks[0],diagonal))]
 sd=[[h*(f*r-g),h*r*(f*r-g),vpoly(r),prim(P,r)] for r,h in zip(nodes,hs)]
 wd=f*d-g
 for ids in combinations(range(3),2):
  above=[sd[i] for i in (*ids,3)]
  fn=lambda x:det(above+[[f*H+wd*x,d*(f*H+wd*x)+wd*H,vpoly.derivative()(d),zero]])
  b=fn(zero)
  affines.append((b,fn(one)-b))
 return scalars,[diagonal,*marks],quads,affines,det(sd)

def early(first):
 a,t,u=first; nodes=(*first,d)
 _,mm=basis(first)
 G=Z*prod(Z-r for r in first)
 ell=[prim(Z**i*G,t) for i in range(3)]
 ph=G*R([-ell[1],ell[0]]); ps=G*R([-ell[2],zero,ell[0]])
 fa,fu=prim(ph,a),prim(ph,u); ga,gu=prim(ps,a),prim(ps,u)
 F0,H0,j,k=ph(d),ps(d),prim(ph,d),prim(ps,d)
 U=(Z*fa*(u-d)+fu*(d-a))/(u-a)
 V=(Z*ga*(u-d)+gu*(d-a))/(u-a)
 N=F0*k-H0*j; D=F0*V-H0*U
 X=j*V-k*U
 p0=mm[0](d)+mm[2](d)*Z; Jp0=prim(mm[0],d)+prim(mm[2],d)*Z
 cubic=X*(p0*D+Z*N)-Jp0*D*D
 assert N!=0 and D.degree()==1 and cubic.degree()==3
 P=Z*prod(Z-r for r in nodes)*(Z-d)
 scalars=[]
 for i in range(2):
  vals=[prim(Z**i*P,r) for r in nodes]
  hs=[one,zero,Z,Z*N]; vs=[vpoly(r) for r in nodes]
  vs[3]*=D;vals[3]*=D
  M=[[h,r*h,r*r*h,v,w] for r,h,v,w in zip(nodes,hs,vs,vals)]
  fn=lambda x:det(M+[[D*x,d*D*x+Z*N,d*d*D*x+2*d*Z*N,D*vpoly.derivative()(d),zero]])
  B=fn(zero);scalars.append((B,fn(one)-B))
 (B0,T0),(B1,T1)=scalars
 r5,rem=divmod(R(T0*B1-T1*B0),D*Z**3)
 assert rem.is_zero() and r5.degree()==2
 assert rgcd(cubic,r5).degree()==0

def rgcd(a,b):
 if not env['DIRECT']:return a.gcd(b)
 while b:a,b=b,a%b
 return a

def live(first):
 ff,mm=basis(first)
 f=[p(d) for p in ff]; j=[prim(p,d) for p in ff]
 l=[(r-d)*v for r,v in zip(first,f)]; I=[(r-d)*v for r,v in zip(first,j)]
 pc=[p(d) for p in mm]; pj=[prim(p,d) for p in mm]
 fd=[p.derivative()(d) for p in ff]; md=[p.derivative()(d) for p in mm]
 chi_d=[(r-d)*v for r,v in zip(first,fd)]
 # All-live regular plane.
 k=next(i for i in range(3) if l[i]!=0)
 i,jj=[i for i in range(3) if i!=k]
 h=[None]*3
 h[i]=BP(F,{(1,0):one}); h[jj]=BP(F,{(0,1):one})
 h[k]=(1-l[i]*h[i]-l[jj]*h[jj])*(one/l[k])
 f0=dot(h,f); i0=dot(h,I)
 H=dot(h,j)-i0*f0; Y=dot(h,pc)+H
 q4=i0*Y-dot(h,pj)
 mprime=dot(h,md)-Y*dot(h,chi_d)
 xprime=dot(h,fd)-f0*dot(h,chi_d)
 c5=(H*f0*mprime-xprime*H*(Y-1),H*f0-mprime,BP(F,-1))
 s,no,qs,af,c=banks(first,h,H,f0,d*f0+1,Y,xprime,c5)
 (B0,T0),(B1,T1)=s
 elim=lambda B,T,z:z[0]*T*T-z[1]*T*B+z[2]*B*B
 core=[q4,T0*B1-T1*B0]
 assert unit(F,p,ex,[*core,*[elim(B,T,a) for B,T in s for a in no]])
 assert unit(F,p,ex,[q4,c,T0,T1,*[a[-1] for a in (*qs,*af)]])
 assert unit(F,p,ex,[*core,c,*[elim(B,T,a) for B,T in s for a in qs],
                     *[T*a[0]-B*a[1] for B,T in s for a in af]])
 # Nonunit L. Independent projective crossing in the fourth equations.
 cross=env['cross']
 pole=cross(f,l); sing=cross(l,I)
 assert any(pole) and any(sing)
 fs=dot(sing,f)
 assert fs!=0
 sg=(dot(sing,j)-Z)*(dot(sing,pc)+Z)-fs*dot(sing,pj)
 sr=sg.roots()
 assert len(sr)==2 and all(e==1 for _,e in sr)
 hp=-dot(pole,pc); U=dot(pole,j)-hp
 assert U!=0
 V=dot(pole,[r*v for r,v in zip(first,j)])-d*hp
 points=[(pole,hp,V/U,dot(pole,pj)/U),
         *[(sing,H,d,(dot(sing,pc)+H)/fs) for H,_ in sr]]
 for h,H,k,Y in points:
  mprime=dot(h,md)-Y*dot(h,fd)
  xprime=dot(h,[(r-k)*v for r,v in zip(first,fd)])
  w=d-k
  c5=(-H*mprime+xprime*H,-H-w*mprime-xprime*Y,-w)
  s,no,qs,af,c=banks(first,h,H,one,k,Y,xprime,c5)
  for rows,const in (([*s,*no],zero),([*s,*qs,*af],c)):
   # The prescribed degrees are used before reducing at a pole.
   assert const!=0 or any(z[-1]!=0 for z in rows)
   g=R([const])
   for z in rows:g=rgcd(g,R(list(z)))
   assert g.degree()==0

assert len(simple)==5 and sorted(k for r,k in raw)==[1,1,1,1,1,2]
n=0
for first in combinations(simple,3):
 live(first)
 for rr in permutations(first):early(rr)
 n+=1
assert n==10
print("Coalescing fourth and fifth roles: 60 oriented early-dead cubic/quadratic checks.")
print("Three-live roles: 10 regular planes, 20 singular points, and 10 fourth-pole points.")
print("Completed/noncompleted phases and all possible fifth derivative-head valuations excluded.")
