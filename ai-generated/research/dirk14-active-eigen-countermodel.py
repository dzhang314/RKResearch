"""Rational specialization of the isolated-cubic active-block identities.

Not an order-14 tableau, nor a realization of the full rank-nine bank.
The exact row reduction just selects a witness; assertions replay its scope.
"""
from functools import lru_cache
from hashlib import sha256
from json import dumps
import sympy as sp

n=20
c=[sp.Rational(0)] + [sp.Rational(a,12) for a in
    [4,8,-1,1,2,3,5,6,0,9,10,11,13,14,15,16,-4,4,12]]
b=[None]*n
# Signed active pool, exactly one dead output, prescribed last weight.
for i,w in {2:-sp.Rational(1,10),19:sp.Rational(1,10),11:sp.Rational(0),
            20:sp.Rational(1,56), 10:sp.Rational(1,17),3:-sp.Rational(1,13)}.items():
    b[i-1]=w
inds=[i for i,v in enumerate(b) if v is None]
assert len(inds)==14 and len(set(c[i] for i in inds))==14
M=sp.Matrix([[c[i]**k for i in inds] for k in range(14)])
rhs=sp.Matrix([sp.Rational(1,k+1)-sum(b[i]*c[i]**k for i in range(n) if b[i] is not None)
              for k in range(14)])
for i,w in zip(inds,M.inv()*rhs): b[i]=w
assert [i+1 for i,w in enumerate(b) if w==0]==[11]
lam=sp.Rational(1,3); delta=lam**3/6; kappa=(1-lam)**3/lam**3
d=[delta if i in (1,18) else sp.Rational(0) for i in range(n)]
bcol=sp.Matrix(b)
diag0={1,8,10,16,20}
hard={(i-1,i-1):sp.Rational(0) for i in diag0}
hard.update({(18,1):lam-sp.Rational(1,2),(18,10):sp.Rational(0),(11,10):sp.Rational(1,100)})
vs=[(i,j) for i in range(n) for j in range(i+1) if (i,j) not in hard]
idx={v:k for k,v in enumerate(vs)}
eq=[]; tar=[]
def add(terms,rhs):
    row={}
    for i,j,z in terms:
        if not z or j>i: continue
        if (i,j) in hard: rhs-=hard[i,j]*z
        else: row[idx[i,j]]=row.get(idx[i,j],0)+z
    eq.append(row); tar.append(rhs)
# C(2) and actual cubic: row powers 0,1,2.
# Reflected D(2) and actual reflected cubic: transpose powers 0,1,2.
for m in range(3):
    for i in range(n):
        add([(i,j,c[j]**m) for j in range(i+1)], c[i]**(m+1)/(m+1)+(d[i] if m==2 else 0))
        add([(j,i,b[j]*c[j]**m) for j in range(i,n)],
            b[i]*((1-c[i]**(m+1))/(m+1)+(kappa*d[i] if m==2 else 0)))
# Forward fourth read on the active sites is the genuine early read.
add([(18,j,c[j]**3) for j in range(19)],lam**4/2)
# Matching terminal clock moments through degree six; terminal roots through four
# also need its actual d mean, imposed separately.
for m in range(3,7):
    add([(19,j,c[j]**m) for j in range(20)],sp.Rational(1,m+1))
add([(19,j,d[j]) for j in range(20)],sp.Rational(0))
# Prescribed first dead receiver and six exact clock tests of its outgoing tap.
for m in range(3,6):
    add([(i,10,b[i]*c[i]**m) for i in range(11,n)],sp.Rational(0))
sparse={(i,j):v for i,row in enumerate(eq) for j,v in row.items()}
sparse.update({(i,len(vs)):v for i,v in enumerate(tar) if v})
mat=sp.MutableSparseMatrix(len(eq),len(vs)+1,sparse)
from sympy.polys.matrices import DomainMatrix
dr,piv=DomainMatrix.from_Matrix(mat).rref(method="GJ")
reduced=dr.to_Matrix()
print('eq',len(eq),'variables',len(vs),'rank',len(piv),flush=True)
assert len(vs) not in piv
free=[j for j in range(len(vs)) if j not in piv]
# Fixed exact specialization of the free parameters.
X=[sp.Rational(0)]*len(vs)
for j in free:
    X[j]=sp.Rational((j+44)%41-20,37)
for i,j in enumerate(piv):
    X[j]=reduced[i,-1]-sum(reduced[i,k]*X[k] for k in free)
A=sp.Matrix(n,n,lambda i,j: 0 if j>i else (hard[i,j] if (i,j) in hard else X[idx[i,j]]))
encoded=dumps([[str(v) for v in c],[str(v) for v in b],
               [[str(A[i,j]) for j in range(n)] for i in range(n)]],
              separators=(',',':')).encode()
print('tableau SHA-256:',sha256(encoded).hexdigest(),flush=True)
y=[1-x for x in c]; D=sp.diag(*b); ccol=sp.Matrix(c); dcol=sp.Matrix(d)
E=sp.ones(n,1)
def powv(v,k): return v.applyfunc(lambda t:t**k)
assert A*E==ccol and A*ccol==powv(ccol,2)/2
assert A*powv(ccol,2)-powv(ccol,3)/3==dcol
ycol=E-ccol
assert A.T*D*E==D*ycol and A.T*D*ycol==D*powv(ycol,2)/2
assert A.T*D*powv(ycol,2)-D*powv(ycol,3)/3==kappa*D*dcol
assert sp.diag(*c)*dcol==lam*dcol and powv(dcol,2)==delta*dcol
p=[1,18]; cut=A.extract(p,p); bd=D.extract(p,p)*sp.ones(2,1)
assert cut*sp.ones(2,1)==lam*sp.ones(2,1)/2
assert bd.T*cut==(1-lam)*bd.T/2
assert A[18,:]*powv(ccol,3)==A[1,:]*powv(ccol,3)
assert dcol.multiply_elementwise(A*dcol) == delta*lam*dcol/2
assert dcol.multiply_elementwise(A.T*D*dcol) == delta*(1-lam)*(D*dcol)/2
assert A[19,:]*dcol==sp.zeros(1,1)
assert bcol.T*dcol==sp.zeros(1,1)
assert A[19,18]==b[18]*(1-lam)/(2*b[19])
assert A[11,10]==sp.Rational(1,100) and A[18,10]==0
for m in range(6):
    assert powv(ccol,m).T*D*(A[:,10]-A[10,10]*sp.eye(n)[:,10])==sp.zeros(1,1)
for m in range(14):
    assert bcol.T*powv(ccol,m)==sp.Matrix([[sp.Rational(1,m+1)]])
for m in range(7):
    assert A[19,:]*powv(ccol,m)==sp.Matrix([[sp.Rational(1,m+1)]])
assert {i+1 for i in range(n) if A[i,i]==0}==diag0 and c[9]==0
print('active block',cut.tolist(),'; lambda',lam,'; d',delta,'; reverse cubic ratio',kappa,flush=True)
print('zero diagonals',sorted(diag0),'; nonliteral endpoint 10; first dead receiver 12',flush=True)
print('row-19 measured-position taps nonzero:', [i+1 for i in range(11,18) if A[18,i]!=0],flush=True)
# Demonstrate that this is NOT order 14.
bad=(bcol.T*powv(A*powv(ccol,3),2))[0]-sp.Rational(1,144)
assert bad!=0
prime = next(p for p in [101,103,107,109,113,127,131,137,139,149,151,157,1009,65537]
             if int(bad.p) % p and int(bad.q) % p)
print(f'order-9 rooted-square residual mod {prime}:',
      int(bad.p)*pow(int(bad.q),-1,prime)%prime,flush=True)

@lru_cache(None)
def all_trees(order):
    available = [(k,t) for k in range(1,order) for t in all_trees(k)]
    def forests(total, start):
        if total == 0:
            yield ()
        for j in range(start, len(available)):
            k,t = available[j]
            if k <= total:
                for tail in forests(total-k,j):
                    yield (t,)+tail
    return tuple(forests(order-1,0))

@lru_cache(None)
def size(t):
    return 1+sum(map(size,t))

@lru_cache(None)
def gamma(t):
    return size(t)*sp.prod(map(gamma,t))

@lru_cache(None)
def elementary(t):
    result=E
    for child in t:
        result=result.multiply_elementwise(A*elementary(child))
    return result

assert all(elementary(t)[1]==elementary(t)[18]
           for k in range(1,6) for t in all_trees(k))
observed=[]
for name, weights in [('output', bcol.T),('terminal', A[19,:])]:
    for order in range(1,10):
        failed=[t for t in all_trees(order) if (weights*elementary(t))[0]!=sp.Rational(1,gamma(t))]
        if failed:
            print(f'{name}: ordinary order exactly {order-1}; {len(failed)} failures at {order}',flush=True)
            observed.append((name,order-1,len(failed)))
            break
assert observed==[('output',7,52),('terminal',4,4)]
