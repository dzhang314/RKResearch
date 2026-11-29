"""Exact rank-zero and rank-one exclusions for two true terminal rows and the literal fifth."""
import sys
from pathlib import Path
from functools import lru_cache
sys.dont_write_bytecode=True;sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'sdirk-eight-silent-eighth-star-four-gauss-contacts'))
from contacts import *
from flint import fmpq_poly
def pp(F):
 assert all(not(i or j or r or s) for i,j,k,r,s in F.to_dict())
 return fmpq_poly([F.to_dict().get((0,0,i,0,0),0) for i in range(F.degrees()[2]+1)])
def lft(P):return C.from_dict({(0,0,i,0,0):v for i,v in enumerate(P.coeffs())})
def pcoeff(f,D):return [pp(coeff(f,4,j))%D for j in range(f.degrees()[4]+1)]
def ptr(V):
 while V and not V[-1]:V.pop()
 return V
def iv(F,D):
 h,a,b=F.xgcd(D);assert h==1
 return a%D
def pgcd(F,G,D):
 F,G=ptr(list(F)),ptr(list(G))
 while G:
  if len(F)>=len(G):
   a=F[-1]*iv(G[-1],D)%D;j=len(F)-len(G)
   for i,v in enumerate(G):F[j+i]=(F[j+i]-a*v)%D
   F=ptr(F)
  else:F,G=G,F
 return [z*iv(F[-1],D)%D for z in F]
@lru_cache(None)
def cal():
 M,guards,(A,B,H,x,q,c)=star()
 (EA,Et,PA,PT,Q5,J,rs),(_,_,_,_,_,hs,ds,*_)=geometry('star')
 y=(3*ss-1)/2
 return M,guards,(A,B,H,x,q,c),shrink(ds),shrink(rd(4*Az(EA,5,y))),shrink(rd(4*Az(PA,5,y)))
def strip(f,guards):
 counts=[]
 for d,i in guards:
  n=0
  while (v:=try_divisor(f,d,i)) is not None:assert red(d*v)==f;f=v;n+=1
  counts.append(n)
 return f,counts
@lru_cache(None)
def rankzero():
 M,guards,(_,_,H,_,_,_),D,E,P=cal();cc=[]
 for j,f in enumerate(M[4]):
  v,nn=strip(f,guards)
  assert nn==[3 if j==0 else 2,1,1,0,0,0,0,0,0,1,1,1,0,0,0,0]
  if j<2:v,rem=divmod(v,D);assert not rem
  v,rem=divmod(v,t);assert not rem
  assert all(not(i or j or z) for i,j,g,z,s in v.to_dict());cc.append(v)
 assert [f.degrees()[2:] for f in cc]==[(4,0,5),(4,0,5),(7,0,7)]
 # Both original inputs are rational, so the raw polynomial resultant lives in Q[g].
 rr=[pp(cc[i].resultant(cc[j],4)) for i,j in combinations(range(3),2)]
 assert [f.degree() for f in rr]==[40,63,63]
 fac=sorted(rr[0].gcd(rr[1]).gcd(rr[2]).factor()[1],key=lambda q:int(q[0].leading_coefficient()))
 assert [(f.degree(),n) for f,n in fac]==[(12,1),(12,1)]
 data=[]
 for j,(G,m) in enumerate(fac):
  v=pgcd(pgcd(pcoeff(cc[0],G),pcoeff(cc[1],G),G),pcoeff(cc[2],G),G);assert len(v)==2 and v[1]==1
  sg=-v[0];s0=lft(sg);mod0=lft(G)
  vals=[red(at(h,4,s0)%mod0) for h in (H,E,P)]
  null=tuple(not q for q in vals)
  assert null==((False,True,True) if j==0 else (True,False,False))
  print('rank-zero factor',j,'increasing integer coefficients',[int(c) for c in G.coeffs()])
  print('  exact quartic-head / fifth-slope / fifth-discrepancy-slope zeros',null,'fourth polynomial degree',sg.degree())
  data.append((G,sg))
 return data
def reduced(f,label):
 M,guards,(A,B,_,x,_,c),D,E,_=cal();f,ns=strip(f,guards)
 extras=[]
 for w in [D,E,ev(L4,x),ev(L4,c),ev(L4,g*A),ev(L4,g*B)]:
  n=0
  if all(not (k[0] or k[1]) for k in w.to_dict()):
   while not f%w:f,rem=divmod(f,w);assert not rem;n+=1
  extras.append(n)
 print(label,'gaps',ns,'extra (D,E,L4(x),L4(c),L4(a),L4(b))',extras,'degree',f.degrees()[2:])
 return f
def residues(seq,p):
 f,q,a,b=seq;v=[0]*(max(len(f)+len(a),len(q)+len(b))-1)
 for u,w in ((f,a),(q,b)):
  for i,a0 in enumerate(u):
   for j,b0 in enumerate(w):v[i+j]+=a0*b0
 v[0]-=1;assert all(a>=0 and a%p==0 for a in v)
 return [f,q,a,b,[a//p for a in v]]
@lru_cache(None)
def rankone():
 M,gs,_,D,E,P=cal();Y=[];lines=[];G,ss0=rankzero()[0];F12=lft(G);sv=lft(ss0)
 for j in (0,1):
  vv=M[j];Y.append(reduced(mat_minor(M[4],[coeff(v,3,0) for v in vv],[coeff(v,3,1) for v in vv]),'terminal '+str(j)))
  lines.append(reduced(red(vv[0]*M[4][1]-vv[1]*M[4][0]),'two-column line '+str(j)))
 assert [v.degrees()[2:] for v in Y]==[(9,0,3),(9,0,3)]
 H=syl(*Y,4);assert H.degrees()[2]==46
 K,rem=divmod(H,g**7*F12);assert not rem and K.degrees()[2]==27
 Z=reduced(syl(*lines,3),'cross-ratio resultant')
 T=syl(Y[0],Z,4);assert T.degrees()[2]==147
 print('exact main Gaussian-independent rank projection: gamma^7 * G12 * K27, full companion 147')
 for p,tt,uu in ((1129,203,238),(1783,79,191)):
  def m(f):
   v=[0]*(f.degrees()[2]+1)
   for (i,j,g,z,s),q in f.to_dict().items():
    assert z==s==0 and int(q.q)%p
    v[g]=(v[g]+int(q.p)*pow(int(q.q),-1,p)*pow(tt,i,p)*pow(uu,j,p))%p
   return nmod_poly(v,p)
  k,t=m(K),m(T);h,a,b=k.xgcd(t)
  assert (k.degree(),t.degree())==(27,147) and h==1 and a*k+b*t==1
  seq=[[int(q) for q in z.coeffs()] for z in (k,t,a,b)]
  dig=sha256((';'.join(','.join(map(str,z)) for z in seq)).encode()).hexdigest()
  print('rank regular',p,tt,uu,'degree/leading',(27,int(k.leading_coefficient())),(147,int(t.leading_coefficient())),'Bezout digest',dig)
  if args.vectors and p==1129:print('VECTOR',residues(seq,p))
 cc=[]
 for y in Y:
  yy=at(y,4,sv);assert not red(yy%F12)
  v,r0=divmod(y-yy,s-sv);assert not r0
  cc.append(red(v%F12))
 assert [f.degrees()[4] for f in cc]==[2,2]
 W=red(syl(*cc,4)%F12);mat=[]
 for j in range(3):
  v=red((W*u**j)%F12);mat.append([coeff(v,1,i) for i in range(3)])
 norm=pp(red(mat_minor(*mat)%F12));assert norm.gcd(G)==1
 print('remaining G12: exact (s-s*) factors, fixed two quadratic cofactors, gamma-degree',norm.degree(),'cubic-algebra norm, gcd(G12,norm)=1')
 return K,T,G,sv,norm
if __name__=='__main__':rankone()
