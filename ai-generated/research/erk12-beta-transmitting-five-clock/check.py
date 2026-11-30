"""Literal transmitting first-nine head and exact nineteen-row flat replay.
The sibling packet supplies generic exact algebra and the same early scalar gates;
none of its physical tableau rows, output weights or Θ are used here.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'erk12-twenty-beta-protected-twin'))
from flat import *
from math import factorial

def rkhead():
 ts=list(map(q,[0,-1,2,3,1]))
 bary=lambda U:[1/prod(t-u for j,u in enumerate(U)if j!=i)for i,t in enumerate(U)]
 o0=[0]*3+bary(ts[:4])
 th=[0]*3+bary(ts)
 B=[q(1,6),q(1,3),q(1,3),q(1,6)];L=[0,0,1,0]
 row=lambda t:[a+t*(b-a)for a,b in zip(L,B,strict=True)]
 A=[[],[q(1,2)],[0,q(1,2)],[0,0,1]]
 for j,t in enumerate(ts[1:4],4):A.append(row(t)+[0]*(j-4))
 A.append([a+q(1,5)*d for a,d in zip(row(ts[4])+[0]*3,o0,strict=True)])
 r=q(4,5)
 A.append([2*r**3/3-3*r**2/2+r,-2*r**3/3+r**2,-2*r**3/3+r**2,2*r**3/3-r**2/2]+[0]*4)
 A=[[E*v for v in rr]for rr in A]
 assert A[7][6]==q(1,210)
 OA=[sum(th[i]*A[i][j]for i in range(j+1,8))for j in range(7)]
 assert OA==[E*q(1,5)*th[7]*v for v in o0]
 T=catalog(10);F=tree_rows(A[:8],T)
 evr=lambda w,t:sum(a*b for a,b in zip(w,F[t]))
 assert all(not evr(th,t)for t in T)
 assert all(not evr(o0,t)for t in T if size(t)<=9)
 t3=((),());u=(t3,)*3
 h2=[0]*3+bary(ts[:3])
 assert all(not evr(h2,t)for t in T if size(t)<=5)
 assert evr(h2,(t3,t3))!=0
 assert evr(o0,u)!=0
 v=(u,)
 F[v]=[10*sum(a*b for a,b in zip(row,F[u]))for row in A[:8]]
 assert evr(th,v)==10*E*q(1,5)*th[7]*evr(o0,u)!=0
 assert len(T)==1205
 a,b=s.symbols('a b')
 S=s.solve([q(1,4)-a/3+b/2,q(1,5)-a/4+b/3],[a,b])
 assert S=={a:q(6,5),b:q(3,10)}
 assert s.factor(integ(X*(X-1)*(X*X-S[a]*X+S[b])))==X**2*(X-1)**2*(4*X-3)/20
 assert s.gcd(s.cancel(R/X),s.cancel(R.subs(X,3*X/4)/(3*X/4)))==1
 print('Transmitting head: all 1205 true Θ10 nulls; A[8,7]=1/210; nonzero ΘA ∝ Ω₀; literal size-eleven Θ failure.',flush=True)
 return [[K.from_sympy(q(v))for v in row]for row in A]

def entrance(A):
 F=tree(A,TT,K)
 assert len(basis([F[t]for t in T4],[Z]*len(T4),K))==6
 assert len(basis(list(F.values()),[Z]*len(TT),K))==6
 assert len(basis([v+[O if j+1==size(t)else Z for j in range(5)]for t,v in F.items()],[Z]*len(TT),K))==9
 A.append(solve([F[t]for t in T4],[x**size(t)/size(t)for t in T4],K))
 F=tree(A,TT,K)
 M={}
 for t in TT:
  n=size(t);d=(ae(A[7],F,t,K)-e**n/n)/gamma(e);g=(ae(A[9],F,t,K)-x**n/n)/gamma(x)
  k=(g-d)/(x-e);M[t]=[d-e*k,k]
  if n<=4:assert d==Z==g
 assert len(basis(list(M.values()),[Z]*len(M),K))==2
 for c in (y,z):
  A.append(solve(list(F.values()),[c**size(t)/size(t)+gamma(c)*pe(M[t],c,K)for t in TT],K))
  F=tree(A,TT,K)
 assert len(A)==12
 assert len(basis(list(F.values()),[Z]*len(TT),K))==9
 for i,c in zip([0,7,9,10,11],[Z,e,x,y,z],strict=True):
  assert sum(A[i],Z)==c
  for t in TT:
   assert F[t][i]==c**(size(t)-1)
   assert ae(A[i],F,t,K)==c**size(t)/size(t)+gamma(c)*pe(M[t],c,K)
 coeff=[solve(list(F.values()),[O/j if size(t)==j else Z for t in TT],K)for j in range(1,6)]
 act=[solve(list(F.values()),[M[t][j]for t in TT],K)for j in range(2)]
 print('Literal twelve-row entrance: old V5 rank 6, true donor rank 9 after x,y,z, two independent actual affine errors.',flush=True)
 return A,F,M,trans(coeff+act)

def scalar():
 psi=prep_ref(FF,RR,K);zb=boxZ()
 bounds=[(q(a,1000),q(b,1000))for a,b in [(84,86),(265,267),(499,501),(734,735),(915,916)]]
 assert shape(R,bounds)
 edge=[e,x,y,z];eps=K.from_sympy(q(1,1000))
 fixed=[Z]+edge+[v+eps for v in edge]
 for v in edge:
  if v==z:a,b=zb
  else:a=b=K.to_sympy(v)
  for u,l in bounds:assert b+q(1,1000)<u or a>l
 B9=polyroots(fixed,K)
 mom=[psi([Z]*j+B9)for j in range(6)]
 assert signI(mom[0],zb)==1 and signI(mom[0]*mom[2]-mom[1]**2,zb)==1
 Q=solve([[mom[i+j]for j in range(3)]for i in range(3)],[-m for m in mom[3:]],K)+[O]
 assert all(psi([Z]*j+pmul(Q,B9,K))==Z for j in range(3))
 guesses=s.nroots(sum(K.to_sympy(c).evalf(55)*X**j for j,c in enumerate(Q)))
 box=[(q(int(t*100000)-1,100000),q(int(t*100000)+2,100000))for t in guesses]
 for j,(a,b) in enumerate(box):
  assert signI(pe(Q,K.from_sympy(a),K),zb)*signI(pe(Q,K.from_sympy(b),K),zb)==-1
  if j:assert box[j-1][1]<a
 N=pmul(B9,Q,K);Np=derive(N,K)
 mom=[psi([Z]*j+[O])for j in range(15)]
 C=[sum((N[i+j+1]*mom[j]for j in range(len(N)-1-i)),Z)for i in range(len(N)-1)]
 f=[pe(FF,c,K)**2*pe(C,c,K)/pe(Np,c,K)for c in fixed]
 assert all(f)
 # A polynomial in the cubic suffix quotient simultaneously represents
 # each of the three remaining real rows. No complex orientation is used.
 def rem(a):return divp(a,Q,K)[1]
 def mm(a,b):return rem(pmul(a,b,K))
 def mp(a,n):
  v=[O]
  for _ in range(n):v=mm(v,a)
  return v
 B=mm(mm(C,mp(FF,2)),inverse(Np,Q,K));inverse(B,Q,K)
 a=Q[-2];b=Q[-3];trace=[K(3),-a,a*a-2*b]
 def tr(a):return sum((x*y for x,y in zip(a,trace)),Z)
 for j in range(15):
  got=sum((p*c**j/pe(FF,c,K)**2 for p,c in zip(f,fixed,strict=True)),Z)
  got+=tr(mm(mm(B,mp([Z,O],j)),inverse(mp(FF,2),Q,K)))
  assert got==mom[j]
 print('Exact ψ through degree 14; all twelve p masses live; three separate last clock brackets:',box,flush=True)
 return fixed,f,Q,B,rem,mm,mp,tr

def check():
 A,F,M,coeff=entrance(rkhead())
 fixed,p,Q,tailP,rem,mm,mp,tr=scalar()
 for c in fixed[5:]:
  h=gamma(c);w=[c**j for j in range(1,6)]+[h,c*h]
  A.append([sum((a*b for a,b in zip(r,w,strict=True)),Z)for r in coeff]+[Z]*(len(A)-12))
 assert len(A)==16 and all(len(r)==i for i,r in enumerate(A))
 inds=[0,7]+list(range(9,16))
 assert [sum(A[i],Z)for i in inds]==fixed
 F=tree(A,TT,K)
 invF=inverse(FF,Q,K);rf=mm(RR,invF)
 w=[mp([Z,O],j)for j in range(1,6)]+[rf,mm(rf,[Z,O])]
 def modsum(L):return rem(sum_poly(L))
 def sum_poly(L):
  a=[Z]
  for v in L:a=padd(a,v,K)
  return a
 tailA=[modsum(sc(a,V)for a,V in zip(row,w,strict=True))for row in coeff]
 assert modsum(tailA)==[Z,O]  # each of the three strict new row clocks
 d={t:[size(t)*ae(A[i],F,t,K)for i in inds]for t in TT}
 d2={t:modsum(sc(size(t)*u,a)for u,a in zip(F[t][:12],tailA,strict=True))for t in TT}
 for t in T4:
  assert d[t]==[c**size(t)for c in fixed]
  assert d2[t]==mp([Z,O],size(t))
 allT=catalog(11);cache=set();nfl=0
 for t in allT:
  if any(size(k)>5 for k in t):continue
  h=sum(size(u)for u in t if size(u)<=4);ls=tuple(u for u in t if size(u)==5);nfl+=1
  if (h,ls) in cache:continue
  cache.add((h,ls));n=size(t)
  f0=[x0**h*prod((d[t][i]for t in ls),start=O)for i,x0 in enumerate(fixed)]
  f1=mp([Z,O],h)
  for u in ls:f1=mm(f1,d2[u])
  assert sum((a*b for a,b in zip(p,f0,strict=True)),Z)+tr(mm(f1,tailP))==O/n/(n+1)
 print('19 strict physical rows, independent exact leaf graft of',nfl,'first-Beta flats through 11;',len(cache),'distinct products. Full Θ10 is literal early, not a flat check.',flush=True)

if __name__=='__main__':check()
