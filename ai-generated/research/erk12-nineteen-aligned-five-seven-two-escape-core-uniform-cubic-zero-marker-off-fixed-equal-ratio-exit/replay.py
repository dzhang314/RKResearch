#!/usr/bin/env python3
from math import prod
from itertools import permutations
from flint import fmpz_mod_poly_ctx, fmpz_mod_mpoly_ctx, nmod_mat

prime=1609
Cp=fmpz_mod_poly_ctx(prime)
labels=sorted(int(x)for x,_ in Cp([-1,20,-120,300,-330,132]).roots())
pairs=list(permutations(labels,2))

def solve(c5,c7):
 C=fmpz_mod_mpoly_ctx.get(("r","y","k"),ordering='degrevlex',modulus=prime)
 r,y,k=C.gens()
 iv=lambda x:pow(int(x)%prime,-1,prime)
 dot=lambda a,b:sum(x*y for x,y in zip(a,b))
 div=lambda A,B:divmod(A,B)[0] if divmod(A,B)[1]==0 else (_ for _ in ()).throw(Exception(('nonzero rem',A.degrees(),B.degrees())))
 S=2*c7*iv(c5)%prime
 assert S not in [0,1,2] and (3*S*S-15*S+20)%prime!=0
 X=[1,2,2,S,S];V=[1,-4,0,S*S*(2-S)%prime,0]
 W=[0,0,-4*iv(3)%prime,S*S*(S-1)*(3*S-7)*iv(3)%prime,-S**3*(3*S*S-15*S+20)*iv(12)%prime]
 base=lambda x,v:[x,x*x,x**3,v,x**4+(x-1)*v*iv(5)]
 rhs=lambda x,v:[(x*x-v)*iv(2),(x**3-v)*iv(3),(x**4+(x-2)*v)*iv(4),(1-x)*v,(x**5+v*(x*x+x-3))*iv(5)]
 old=[base(x,v)for x,v in zip(X,V)]
 M=nmod_mat([[b[i]for b in old]for i in range(5)],prime)
 assert M.det()!=0 and V[3]!=0 and W[2]!=0 and W[4]!=0
 Mi=M.inv()
 fit=lambda row:[sum(row[i]*int(Mi[i,j]) for i in range(5))%prime for j in range(5)]
 u=[(x-1)*v for x,v in zip(X,V)]
 ff=[[x**5 for x in X],[x*x*v for x,v in zip(X,V)],W]
 wc=fit(u); fs=[fit(f)for f in ff]
 Vraw=lambda x:x*x*(2-x)+(x-1)*(x-S)*((x-2)*k-4*iv(2-S))
 j=lambda x:(x-1)*(x-2)*(x-S)
 Vr=Vraw(r);Vy=Vraw(y)
 wr=dot(wc,rhs(r,Vr))
 Ns=[];Es=[]
 direct=[[C.constant(a)for a in b]+[b8,j(r)*g] for b,b8,g in zip(zip(*old),base(r,Vr),rhs(y,Vy))]
 for i,(f,fr)in enumerate(zip(fs,[r**5,r*r*Vr,wr])):
  scalar=lambda z:z**6*iv(6) if i==0 else 0
  w2,ws=W[2],W[4]
  L2=(dot(f,rhs(2,0))-scalar(2))*iv(w2)%prime
  LS=(dot(f,rhs(S,0))-scalar(S))*iv(ws)%prime
  L=lambda z:((S-z)*L2+(z-2)*LS)*iv(S-2)
  q2=0
  for a,v,w0 in zip((1,2,S),(1,-4,V[3]),(0,0,W[3])):
   val=(dot(f,rhs(a,v))-scalar(a)-w0*L(a))*iv(v)%prime
   q2+=val*prod((y-b)*iv(a-b)for b in (1,2,S)if a!=b)
  FD=lambda x: div(dot(f,rhs(x,Vraw(x)))-scalar(x)-dot(wc,rhs(x,Vraw(x)))*L(x)-Vraw(x)*(q2 if x==y else q2.compose(r,r,k)),j(x))
  rr=FD(r);yy=FD(y)
  Ns.append(div(yy*j(r)-rr*j(y),y-r))
  Es.append(div(fr-dot(f,base(r,Vr))-((r-1)*Vr-dot(wc,base(r,Vr)))*L(y),j(r)))
  direct.append([a-L(y)*b for a,b in zip(ff[i],u)]+[fr-L(y)*(r-1)*Vr,j(r)*(scalar(y)+Vy*q2)+rr*j(y)**2])

 # Independent actual-row matrix; its last column is J(r) times the
 # original rhs on G=0. Eliminate only the five constant old columns.
 for col in range(5):
  q=next(i for i in range(col,5)if direct[i][col]!=0)
  direct[col],direct[q]=direct[q],direct[col]
  d=iv(direct[col][col].to_dict()[(0,0,0)])
  for i in range(col+1,8):
   w=direct[i][col]*d
   direct[i]=[a-w*b for a,b in zip(direct[i],direct[col])]
   assert direct[i][col]==0
 assert all(direct[5+i][5]==j(r)*Es[i] and direct[5+i][6]==-(y-r)*j(y)*Ns[i]for i in range(3))
 assert all(all(d<=b for d,b in zip(p.degrees(),(2,2,1)))for p in Ns)
 assert all(all(d<=b for d,b in zip(p.degrees(),(2,1,1)))for p in Es)
 M0=lambda x: x*(132*x**5-330*x**4+300*x**3-120*x*x+20*x-1)
 t=c5*iv(2)%prime
 b0=int(M0(t))*iv(S-1)%prime
 assert b0!=0
 SF=lambda x:div(M0(t*x),(x-2)*(x-S))

 # Common-V-zero locus: A(r)/J(r)=A(y)/J(y); actual V(r),V(y) nonzero.
 Ar=Vraw(r).compose(r,y,C.constant(0))
 Ay=Vraw(y).compose(r,y,C.constant(0))
 G=div(Ar*j(y)-Ay*j(r),y-r)
 vn=div((y-1)*SF(r)*j(y)-(r-1)*SF(y)*j(r),y-r)
 kd=b0*j(y)*j(r)
 kn=vn-b0*j(y)*Ar
 def subK(E):
  n=2
  assert E.degrees()[2]<=n
  return sum((int(v)*r**ir*y**iy*kn**ik*kd**(n-ik)for (ir,iy,ik),v in E.to_dict().items()),C.constant(0))
 ms=[subK(Ns[i]*Es[jj]-Ns[jj]*Es[i])for i,jj in [(0,1),(0,2),(1,2)]]

 assert G.degrees()==(2,2,0)
 assert all(q.degrees()==(10,9,0)for q in ms)
 RR=[G.resultant(a,'y')for a in ms]
 assert all(q.degrees()==(38,0,0)for q in RR)
 d=[div(q,j(r)**10)for q in RR]
 assert all(q.degrees()==(8,0,0)for q in d)
 assert d[0].gcd(d[1]).gcd(d[2]).degrees()==(0,0,0)

assert labels==[256,464,805,1146,1354] and len(pairs)==20
for c5,c7 in pairs:solve(c5,c7)
print('20 split fixed-label pairs: all actual stage-nine row identities checked')
print('60 degree-38 resultants, 60 exactly deflated degree-eight polynomials; 20 constant gcds')
print('distinct off-fixed common-ratio raw8/raw9 branch excluded; general real ERK12 remains 19–20')
