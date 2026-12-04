from flint import fmpq as R, fmpq_poly as P, arb, ctx
from math import prod
from itertools import combinations
ctx.prec=256
F=P([18227406250000,-77438911125000,122344629695625,-85134686892850,22013602705269])
assert len(F.factor()[1])==1 and F.factor()[1][0][1]==1
class K:
 def __init__(s,a=0):
  s.z=a.z if isinstance(a,K) else (a if isinstance(a,P) else P([a]))%F
 def __add__(s,b):return K(s.z+K(b).z)
 __radd__=__add__
 def __neg__(s):return K(-s.z)
 def __sub__(s,b):return s+(-K(b))
 def __rsub__(s,b):return K(b)-s
 def __mul__(s,b):return K(s.z*K(b).z)
 __rmul__=__mul__
 def __truediv__(s,b):
  d,u,_=K(b).z.xgcd(F);assert d==P([1]);return K(s.z*u)
 def __rtruediv__(s,b):return K(b)/s
 def __pow__(s,n):
  a=K(1);b=s
  while n:
   if n%2:a=a*b
   n//=2;b=b*b
  return a
 def __eq__(s,b):return s.z==K(b).z
 def __bool__(s):return bool(s.z)
def fit(x,y,t):
 return sum((v*prod(((t-k)/(j-k) for k in x if k!=j),start=K(1)) for j,v in zip(x,y)),K())
def solve(A,B):
 # Exact row reduction, including all redundant rows; raise on inconsistency and free output.
 n=len(A[0]);A=[list(map(K,row))+[K(y)]for row,y in zip(A,B)];j=0
 for i in range(n):
  k=next(k for k in range(j,len(A))if A[k][i]);A[k],A[j]=A[j],A[k];u=A[j][i];A[j]=[a/u for a in A[j]]
  for k in range(len(A)):
   if k==j:continue
   u=A[k][i];A[k]=[a-u*b for a,b in zip(A[k],A[j])]
  j+=1
 assert not any(row[-1]for row in A[n:])
 return [row[-1] for row in A[:n]]
def scalar(a,b):return sum((x*y for x,y in zip(a,b)),K())
th=R(67,50);mu=[K(1)]
for j in range(1,6):mu.append(mu[-1]*j/(th+j))
w=K(P([0,1]))
h=K(P([R(83508765897323183501762613886957,351165989303171283274625592000),-R(23627509759563800086775913048598457,35116598930317128327462559200000),R(1252913847384186086852197864275359,2022845560502138728540470000000),-R(2100697453809665458610593535997677,11238030891678548491891500000000)]))
v=K(P([-R(60387764954125,7995962643372),R(553608323028449,31983850573488),-R(3519850252118543,399798132168600),R(472069480235213,2221100734270000)]))
M=[None,h]
for j in range(1,6):M.append(w*M[-1]+mu[j])
solve([[M[j],mu[j],mu[j+1]]for j in range(1,5)],[M[j+1]/(j+1)for j in range(1,5)])
solve([[v**j,M[j],mu[j]]for j in range(1,6)],[v**(j+1)/(j+1) for j in range(1,6)])
u1,u2=K(R(1,10)),K(R(1,2));H=P([0,1])*P([-u1.z[0],1])*P([-u2.z[0],1])*P([-1,1])
u3=scalar(H.coeffs(),mu[1:])/scalar(H.coeffs(),mu);us=[u1,u2,u3,K(1)]
a=solve([[x**j for x in us] for j in range(1,5)],mu[1:5]);assert scalar([x**5 for x in us],a)==mu[5]
g=[1/(aa*prod((x-y for y in us if x!=y),start=K(1)))for x,aa in zip(us,a)]
gf=w/(prod((w-y for y in us),start=K(1))*(h-sum((y*aa/(y-w) for y,aa in zip(us,a)),K())))
us=us+[w];gg=g+[gf]
for j in range(1,7):assert M[j]==sum((u**j/(f*prod((u-y for y in us if y!=u),start=K(1)))for u,f in zip(us,gg)),K())
# Interpolated numerator for Q=x+1 is genuinely quartic, coprime to Q.
Pval=lambda t:fit(us,[(u+1)*f for u,f in zip(us,gg)],t)
assert Pval(K(-1)) and (Pval(K(4))-4*Pval(K(3))+6*Pval(K(2))-4*Pval(K(1))+Pval(K(0)))
x=[K(0)]+us+[v];g=[K(0)]+gg+[K(0)]
assert all(a!=b for a,b in combinations(x,2))
sx=[[u**j for u in x]for j in range(7)];q3=[u**3/3 for u in x];ga=x[1]**3/(6*g[1])
V=[sx[0],sx[1],sx[2],sx[3],g,sx[4],[f*u for u,f in zip(x,g)]]
T=[sx[1],[u**2/2 for u in x],[a+ga*f for a,f in zip(q3,g)]]
def physical(i):
 return solve([a[:i+1]for a in V[:len(T)]],[z[i]for z in T])
rows=[physical(i)for i in range(2)]
rows.append(physical(2))
def extend(j,k,measureddegree):
 vals=[(scalar(row,V[j])-x[i]**(k+1)/(k+1) if k>=0 else scalar(row,V[j]))/g[i]for i,row in enumerate(rows)if i]
 return [(t**(k+1)/(k+1)if k>=0 else K())+f*fit(x[1:measureddegree+2],vals,t)for t,f in zip(x,g)]
T += [extend(3,3,1),extend(4,-1,1)];rows.append(physical(3))
T += [extend(5,4,2),extend(6,-1,2)]
for i in (4,5,6):rows.append(physical(i))
assert all(scalar(row,test)==expected[i]for i,row in enumerate(rows)for test,expected in zip(V,T))
assert scalar(rows[-1],sx[5])==v**6/6
assert not scalar(rows[-1],[f*y*y for f,y in zip(g,x)])
rs=[z.real for z,k in F.complex_roots()if z.imag.is_zero()];rs.sort(key=float)
def ar(a,t):return sum((arb(q)*t**i for i,q in enumerate(a.z.coeffs())),arb(0))
assert len(rs)==2
print('quartic is irreducible; two real embeddings')
for t in rs:print('w h v',*[ar(a,t).str(12)for a in (w,h,v)])
print('rational four rough sites',*[str(z.z[0])for z in us[:4]])
print('all 49 physical column tests and both additional clean tests exact in the quotient field')
