"""Exact chronological geometry for genuine grade-five cubic-release extension."""
from sympy import QQ, Rational as Q0,Poly, factor, symbols
from sympy.polys.fields import field
from itertools import combinations,product
from math import prod

def trim(P):
 out=list(P)
 while len(out)>1 and not out[-1]:out.pop()
 return out
def padd(P,Q,K):
 z=K.zero;n=max(len(P),len(Q))
 return trim([(P[i]if i<len(P)else z)+(Q[i]if i<len(Q)else z)for i in range(n)])
def sc(P,h):return trim([x*h for x in P])
def mul(P,Q,K):
 z=K.zero;out=[z]*(len(P)+len(Q)-1)
 for i,a in enumerate(P):
  for j,b in enumerate(Q):out[i+j]+=a*b
 return trim(out)
def ev(P,y,K):
 out=K.zero
 for x in reversed(P):out=out*y+x
 return out
def nodal(y,K):
 out=[K.one]
 for x in y:out=mul(out,[-x,K.one],K)
 return out
def ip(P,K):return [K.zero]+[x/(j+1)for j,x in enumerate(P)]
def interpolation(y,vals,K):
 out=[K.zero]
 for i,(x,h) in enumerate(zip(y,vals)):
  t=nodal(y[:i]+y[i+1:],K)
  out=padd(out,sc(t,h/ev(t,x,K)),K)
 return out
def exquo(P,Q,K):
 z=K.zero; P=trim(P);Q=trim(Q);d=len(Q)-1
 out=[z]*max(1,len(P)-d)
 for j in range(len(P)-1,d-1,-1):
  c=P[j]/Q[d];out[j-d]=c
  for i,q in enumerate(Q):P[j-d+i]-=q*c
 assert not any(P)
 return trim(out)
def gauss(M,Y):
 A=[list(r)+[y]for r,y in zip(M,Y)];n=len(A)
 for j in range(n):
  i=next(i for i in range(j,n)if A[i][j])
  A[j],A[i]=A[i],A[j]
  div=A[j][j]; A[j]=[x/div for x in A[j]]
  for k in range(n):
   if k==j:continue
   r=A[k][j]
   if r:A[k]=[a-r*b for a,b in zip(A[k],A[j])]
 return [r[-1]for r in A]
def dot(a,b,K):return sum((x*y for x,y in zip(a,b)),K.zero)
def V(y,C,late=False):
 R=[1/a for a in C]
 F=[[a**j for a in y]for j in (1,2,3)]+[[q*a**j for a,q in zip(y,R)]for j in (0,1,2)]
 if late:F+=[[a**4 for a in y],[q*a**3 for a,q in zip(y,R)]]
 return F
def cho(A,K,restrict=None):
 n=len(A[0]);k=len(A)if restrict is None else restrict
 for z in combinations(range(k),n):
  try:
   gauss([A[j]for j in z],[K.zero]*n);return list(z)
  except StopIteration:pass
 raise ValueError('rank')
def forms(y,C,K,late=False,restrict=None,count=None):
 A=V(y,C,late); ix=cho(A,K,restrict)
 rows=list(map(list,zip(*(A[i]for i in ix))))
 n=len(A)
 L=[]
 if count is None:count=min(len(y),5 if late else 4)
 for j,a in enumerate(A):
  if j in ix:continue
  v=[K.zero]*n;v[j]=K.one
  for i,c in zip(ix,gauss(rows,a)):v[i]=-c
  assert all(not dot(v,col,K)for col in zip(*A))
  I=[K.zero,K.zero,v[0]/2,v[1]/3,v[2]/4]
  if late:I.append(v[6]/5)
  I=trim(I)
  J=interpolation(y[:count],[g*ev(I,x,K)for x,g in zip(y,C)],K)
  assert all(not (ev(J,x,K)-g*ev(I,x,K))for x,g in zip(y,C))
  L.append((I,J,j))
 return A,ix,L
def cross(y,I,J,L,M,K):
 p=padd(mul(I,M,K),sc(mul(J,L,K),-1),K)
 return exquo(p,[K.zero,K.zero,*nodal(y,K)],K)
def valratio(a,aliases,K):
 k=next((ev(J,a,K)/ev(I,a,K)for I,J,*z in aliases if ev(I,a,K)),None)
 if not k:raise ValueError("missing ratio")
 assert all(not (ev(J,a,K)-k*ev(I,a,K))for I,J,*z in aliases)
 return k
def tgt(K,qq,x,c,late=False):
 return [x**(j+1)/(j+1)+ev(qq[j-1],x,K)/c for j in (1,2,3)] + [ev(qq[j],x,K)/c for j in (3,4,5)]+(
   [x**5/5+ev(qq[6],x,K)/c,ev(qq[7],x,K)/c]if late else [])
def quadruple(K,s,u,t,hs,hu,ht,k):
 o,z=K.one,K.zero
 d=[(k-o)/2,-k/2];rho=o-o/k
 y=[o,s,u,t];v=[-o/2,hs,hu,ht]
 cr=[ev(d,a,K)/q for a,q in zip(y,v)]
 vs=V(y,cr);G=[[],[s*s/2+hs]]
 f=sc([-o,o],-G[1][0]/(2*hs*(s-o)))
 G.append(gauss([y[:2],v[:2]],[u*u/2+hu,hu*ev(f,u,K)]))
 E=interpolation(y[:3],[(dot(r,vs[1],K)-x**3/3)*q for r,x,q in zip(G,y,cr)],K)
 if not ev(E,rho,K):raise ValueError('rank2')
 G.append(gauss([y[:3],vs[1][:3],v[:3]],[t*t/2+ht,t**3/3+ev(E,t,K)/cr[3],ht*ev(f,t,K)]))
 C=[d,E,interpolation(y,[(dot(g,vs[2],K)-x**4/4)*r for g,x,r in zip(G,y,cr)],K)]
 C.extend(interpolation(y,[dot(g,vs[j],K)*x for g,x in zip(G,cr)],K)for j in (3,4,5))
 assert padd(sc(C[3],d[0]),sc(C[4],d[1]),K)==mul(d,f,K)
 A,ix,[(I,J,_),(L,M,_)]=forms(y,cr,K)
 p=cross(y,I,J,L,M,K)
 if len(p)!=2:raise ValueError('v cross')
 x=-p[0]/p[1]
 c=valratio(x,[(I,J,0),(L,M,0)],K)
 res=tgt(K,C,x,c)
 gg=gauss([A[j]for j in ix],[res[j]for j in ix])
 assert all(not (dot(gg,a,K)-b)for a,b in zip(A,res))
 return [*y,x],[*cr,c],[*G,gg],C,f

def fifth(K,s,u,t,hs,hu,ht,k):
 y,C,G,bb,f=quadruple(K,s,u,t,hs,hu,ht,k)
 o,z=K.one,K.zero
 A=V(y,C,True)
 bb=bb+[interpolation(y,[(dot(g,A[6],K)-x**5/5)*c for g,x,c in zip(G,y,C)],K),
        interpolation(y,[dot(g,A[7],K)*c for g,c in zip(G,C)],K)]
 A,ix,aaa=forms(y,C,K,True,6)
 assert len(aaa)==3
 I,J,j=aaa[0]; assert j<6 and len(J)<=4
 assert [f[2] for f in aaa[1:]]==[6,7]
 lines=[cross(y,I,J,L,M,K)for L,M,_ in aaa[1:]]
 lines=[r+[z]*(2-len(r))for r in lines]
 assert all(len(p)==2 for p in lines)
 c=lines[0][0]*lines[1][1]-lines[1][0]*lines[0][1]
 return c,dict(y=y,C=C,G=G,bb=bb,F=f,lines=lines,ix=ix,alias=aaa)
