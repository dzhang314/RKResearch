import norm as ar
from norm import Q,P,M,ks,mom,X,al,be,s
from itertools import combinations
# Elements of Q[x,t] of degree <=2 in t, represented by coefficients in t.
O=Q(1);Z=P([])
def sm(p,q,minus=1):return [(p[i]if i<len(p)else Z)+(q[i]*minus if i<len(q)else Z)for i in range(max(len(p),len(q)))]
def prod(p,q):
 out=[Z]*(len(p)+len(q)-1)
 for i,u in enumerate(p):
  for j,v in enumerate(q):out[i+j]+=u*v
 return out
def scl(p,z):return [a*z for a in p]
def de(p,q,r,s):return sm(prod(p,s),prod(q,r),-1)
n=[[Z,P([O])]]
for i in range(5):n.append(sm(scl(n[-1],X),[P([mom[i]])]))
K=[v+al*X**k+be*X**(k+1)for k,v in enumerate(ks)]
raw=[]
for k,Qp in enumerate(K):
 h=[Z,Z]
 for z,p in zip(n,Qp.coeffs()):h=sm(h,scl(z,p))
 raw.append((n[k],h))
pv=[[mom[h],mom[h+1]]for h in range(2)]
mono=[]
for k in range(2,5):
 co=ar.sole(M(pv).transpose().tolist(),[mom[k],mom[k+1]]);row=[]
 for i in (0,1):row.append(sm(sm(raw[k][i],scl(raw[0][i],co[0]),-1),scl(raw[1][i],co[1]),-1))
 mono.append(row)
eq=[de(mono[i][0],mono[i][1],mono[j][0],mono[j][1])for i,j in combinations(range(3),2)]
def res(p,q):
 c,b,a=p;f,e,d=q;return (a*f-c*d)**2-(a*e-b*d)*(b*f-c*e)
rs=[res(eq[i],eq[j])for i,j in combinations(range(3),2)];gg=rs[0].gcd(rs[1]).gcd(rs[2]);fac=gg.factor_squarefree()[1]
