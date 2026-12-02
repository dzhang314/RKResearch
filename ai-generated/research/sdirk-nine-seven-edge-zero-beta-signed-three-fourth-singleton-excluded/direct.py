"""Independent literal strict prefix, projected 8-tap reconstruction and scalar Sylvesters; stdlib only."""
from math import comb,factorial
from itertools import combinations,product
from fractions import Fraction
from pathlib import Path
from math import prod
import json
def at(p,q,z,sw):
 inv=lambda n:pow(n%p,-1,p);t,c,a,e=[j*q%p for j in(2,3,4,5)];T=(7*q+2)%p;Y=lambda h:(h*h-2*h-1)*inv(2)%p
 u,v=[i for i in range(p)if (i*i-2*i-1)%p==0]
 if sw:u,v=v,u
 x=(q+2*z-2)%p;hs=[0,u,v,t,z,c,x,a]
 def prod(A,B):
  rr=[0]*(len(A)+len(B)-1)
  for i,f in enumerate(A):
   for j,g in enumerate(B):rr[i+j]=(rr[i+j]+f*g)%p
  return rr
 def mu(j,A):
  f=[]
  for d,w in enumerate(A):
   while len(f)<=d:f.append(0)
   for k in range(d+1):f[k]=(f[k]+w*comb(d,k)*(-1)**(d-k))%p
  for _ in range(j):f=[(y-x)%p for x,y in zip(f+[0],[0]+[w*inv(i+1)for i,w in enumerate(f)])]
  return sum(w*pow(T,i,p)*inv(i+1)for i,w in enumerate(f))%p
 def solve(A,y): # rectangular with unique solution, including overdetermined compatibility
  b=[[x%p for x in row]+[w%p]for row,w in zip(A,y)];r=0
  for j in range(len(A[0])):
   k=next((k for k in range(r,len(b))if b[k][j]),None)
   if k is None:return None
   b[r],b[k]=b[k],b[r];v=inv(b[r][j]);b[r]=[k*v%p for k in b[r]]
   for k in range(len(b)):
    if k!=r:
     v=b[k][j];b[k]=[(t-v*m)%p for t,m in zip(b[k],b[r])]
   r+=1
  if any(row[-1]for row in b[r:]):return None
  return [row[-1]for row in b[:r]]
 def lag(n):return[sum(comb(n,i)*(-1)**(n-i)*comb(i,j)*inv(factorial(i))for i in range(j,n+1))%p for j in range(n+1)]
 L3,L4=lag(3),lag(4);one=[1]
 rr4=[0]+solve([[pow(h,j,p)for h in hs[1:6]]for j in range(5)],[mu(4,[0]*j+one)for j in range(5)])+[0,0];lam=mu(7,one);Fc=lam*inv(rr4[5])%p
 # Scalar weights plus the independent c product from a two-mark projected path.
 II=hs[1:];Z=prod([-x,1],[-a,1]);Qcc=mu(3,prod(Z,L3));wc=Qcc*inv((c-a)*(c-x)*Fc)%p
 rr3=[0]+solve([[pow(h,j,p)for h in II]for j in range(6)]+[[int(h==c)for h in II]],[mu(3,[0]*j+one)for j in range(6)]+[wc]);Fx=mu(3,prod(prod([-c,1],[-a,1]),L3))*inv((x-c)*(x-a)*rr3[6])%p
 A=[[0]*8 for _ in range(8)];A[1][0],A[2][0]=u,v
 for i,F in [(3,0),(4,0),(5,Fc),(6,Fx)]:
  h=hs[i];N3=F
  if i in (3,4):T1,T2=0,0
  else:
   T1,T2=solve([[Y(t),Y(z)],[t*Y(t)%p,z*Y(z)%p]],[F,2*h*F*inv(3)%p]);assert i!=5 or not T2
  sm=solve([[1,1,1],[0,u,v],[0,u*u,v*v]],[h-T1-T2,Y(h)-t*T1-z*T2,(F+h*Y(h))*inv(2)-t*t*T1-z*z*T2]);A[i][:3]=sm
  if i in(5,6):A[i][3],A[i][4]=T1,T2
 for j in range(8):A[7][j]=(rr4[j]-sum(w*r[j]for w,r in zip(rr3[:7],A[:7])))*inv(rr3[7])%p
 assert [sum(row)%p for row in A]==hs and not A[7][6]
 F=[[1]*8]
 for _ in range(4):F.append([sum(t*v for t,v in zip(row,F[-1]))%p for row in A])
 return hs,A,F,rr3,prod,mu,lag,solve
def go(p,q,z):
 inv=lambda v:pow(v%p,-1,p);ev=lambda a,h:sum(v*pow(h,i,p)for i,v in enumerate(a))%p
 archive=json.loads((Path(__file__).resolve().parent.parent/'sdirk-nine-seven-edge-zero-beta-signed-three-free-fifth-product/original-field.json').read_text())
 def fld(v):
  cs=list(map(Fraction,v));assert all(a.denominator%p for a in cs);return ev([a.numerator*inv(a.denominator)%p for a in cs],z)
 s5=fld(archive['sigma5']);s6=fld(archive['sigma6']);q5=list(map(fld,archive['product_cubic']));pis=[i for i in range(p)if not ev(q5,i)];assert len(pis)==3
 def rows(A): # independent row indices, uncomplicated integer elimination
  b=[];ids=[];piv=[]
  for j,r0 in enumerate(A):
   r=r0[:]
   for v,k in zip(b,piv):
    c=r[k]%p;r=[(t-c*x)%p for t,x in zip(r,v)]
   k=next((i for i,t in enumerate(r)if t%p),None)
   if k is None:continue
   c=inv(r[k]);r=[c*t%p for t in r];b.append(r);piv.append(k);ids.append(j)
  return ids
 def det(A):
  b=[r[:]for r in A];ret=1
  for j in range(len(b)):
   k=next((k for k in range(j,len(b))if b[k][j]%p),None)
   if k is None:return 0
   if k!=j:ret=-ret;b[k],b[j]=b[j],b[k]
   t=b[j][j]%p;ret=ret*t%p
   for k in range(j+1,len(b)):
    v=b[k][j]*inv(t)%p;b[k]=[(y-v*x)%p for x,y in zip(b[j],b[k])]
  return ret
 out=[]
 for sw in(False,True):
  hh,N,F,r3,mul,mu,lag,solve=at(p,q,z,sw)
  # The names r3 and F are ordinary strictly lower outputs, not any original b normalization.
  P=lambda j:[0]*j+[1];f3,f4=F[3:5];m3,m4,m5=[lag(j)for j in (3,4,5)]
  old=[[pow(h,j,p)for h in hh]for j in range(5)]+[f3,[h*t%p for h,t in zip(hh,f3)],f4,[inv(2)]+[0]*7];models=[P(j)for j in range(5)]+[m3,[0]+m3,m4,[0]]
  J=rows(old);assert len(J)==8
  vs={():[1]*8};ss={():[1]};comps=[]
  for j in range(1,6):
   for w in product('NH',repeat=j):
    v=vs[w[:-1]];f=ss[w[:-1]]
    if w[-1]=='H':v=[a*b%p for a,b in zip(v,hh)];g=[0]+f
    else:
     v=[sum(a*b for a,b in zip(v,r))%p for r in N];ip=[0]+[a*inv(i+1)%p for i,a in enumerate(f)];g=[(a-(f[i]if i<len(f)else 0))%p for i,a in enumerate(ip)];g[0]=(g[0]-ev(ip,-1))%p
    vs[w]=v;ss[w]=g
    if 'N'in w:
     k=w[::-1].index('N');comps.append(([(a-ev(g,h))%p for a,h in zip(v[:6],hh)],k,vs[w[:-k-1]],g))
  ii=rows([z[0]for z in comps]);assert len(ii)==6;mat=list(map(list,zip(*(comps[j][0]for j in ii))))
  relations=[solve(mat,v)for v,k,b,g in comps];assert all(x is not None for x in relations)
  for pi in pis:
   poly=[pi,-s5,1];d=[ev(poly,h)for h in hh];assert all(d)
   w=solve([[old[j][k]*d[k]%p for k in range(8)]for j in J],[mu(2,mul(poly,models[j]))for j in J]);assert w is not None
   ns=[h for h in range(p)if not ev(poly,h)];assert len(ns)==2
   for yy in(ns,ns[::-1]):
    h1,h2=yy;tail=lambda z0,z1:solve([[1,1],yy],[z0,z1])
    def pay(j,f,v):return (mu(2,[0]*j+f)-sum(s*pow(h,j,p)*a for s,h,a in zip(w,hh,v)))%p
    W=tail(pay(0,[1],[1]*8),pay(1,[1],[1]*8));assert all(W)
    target=[tail(pay(0,f,v),pay(1,f,v))for f,v in ((m3,f3),(m4,f4),(m5,[0]*8))]
    tt=[]
    for j,h in enumerate(yy):
     # Subtract six explicit fixed producer words. This yields a different 8x8 actual-tap system,
     # not the primary's 14x14 augmented calibration with six free combination coefficients.
     lead=[[pow(h,k,p)*a%p for a in b]for _,k,b,g in comps];rhs=[ev(g,h)for _,k,b,g in comps];A=[];Y=[]
     for i,cl in enumerate(relations):
      if i in ii:continue
      A.append([(v-sum(l*lead[k][a]for l,k in zip(cl,ii)))%p for a,v in enumerate(lead[i])]);Y.append((rhs[i]-sum(l*rhs[k]for l,k in zip(cl,ii)))%p)
     A+=[[1]*8,hh,F[2],F[3],F[4]];Y+=[h,(h*h-2*h-1)*inv(2)%p]+[u[j]*inv(W[j])%p for u in target]
     idx=rows(A);assert len(idx)==8;tap=solve([A[i]for i in idx],[Y[i]for i in idx]);assert all((sum(a*b for a,b in zip(tap,r))-g)%p==0 for r,g in zip(A,Y))and tap[-1]
     tt.append(tap)
    N10=[r+[0,0]for r in N+tt];hs=hh+yy;r2=w+W;assert [sum(a*b for a,b in zip(r2,r))%p for r in zip(*N10)]==r3+[0,0]
    V=[1]*10
    for j in range(3):V=[sum(a*b for a,b in zip(r,V))%p for r in N10]
    cols=[[pow(h,j,p)for h in hs[1:]]for j in range(6)]+[[pow(h,j,p)*v%p for h,v in zip(hs[1:],V[1:])]for j in range(3)]
    pf=[P(j)for j in range(6)]+[[0]*j+m3 for j in range(3)];assert det(cols)
    # Interpolate first two separate 3x3 Grams on a fresh set of ten scalar inputs,
    # using the unmodified physical weight coordinates rather than prebuilt cofactors.
    samples=[]
    for v in range(p-1,-1,-1):
     Q=[v,-s6,1];de=[ev(Q,h)for h in hs[1:]]
     if not all(de):continue
     w6=[0]+solve([[k*d%p for k,d in zip(r,de)]for r in cols],[mu(1,mul(Q,f))for f in pf])
     feat=[([1]*10,[1]),(hs,[0,1]),(V,m3),([h*y%p for h,y in zip(hs,V)],[0]+m3)]
     def reading(i,j):
      a,f=feat[i];b,g=feat[j];return(mu(1,mul(f,g))-sum(t*r*s for t,r,s in zip(w6,a,b)))%p
     RR=[det([[reading(i,j)for j in [0,1,k]]for i in(0,1,2)])*prod(de)%p for k in(2,3)]
     samples.append((v,RR))
     if len(samples)==10:break
    A=[[pow(h,i,p)for i in range(10)]for h,r in samples];qq=[solve(A,[r[j]for h,r in samples])for j in range(2)];assert all(not any(v[5:])and v[4]for v in qq)
    Syl=[[0]*i+v[:5][::-1]+[0]*(3-i)for v in qq for i in range(4)];su=det(Syl);assert su;out.append((pi,su))
 print('independent integer cardinal solves, 51 projected word rows, 8-tap solves / reversed tenth-sample Grams; place',p,'12 literal 8x8 Sylvesters',out)
if __name__=='__main__':go(1663,1430,1592);go(4073,1218,2995)
