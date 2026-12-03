"""Literal order-twelve completion of the changed nonzero-sixth-print bank."""
import contextlib
from functools import lru_cache
from hashlib import sha256
import io
from itertools import permutations
from math import prod
from pathlib import Path
from runpy import run_path

from flint import arb as Ball

pred=Path(__file__).resolve().parent.parent/"dirk14-degree-seven-nonzero-sixth-two-proper-markers"
assert sha256((pred/"SHA256SUMS").read_bytes()).hexdigest()==(
    "d95d754be421b16011966fa9bc5bbeb16a2a6c48ca72cd191a73c9bf05af2b73")
assert sha256((pred/"replay.py").read_bytes()).hexdigest()==(
    "15da5ab513d7df6f70c7498cac5c37d91d77fe890b8466e695741e36db88a87e")
with contextlib.redirect_stdout(io.StringIO()):
    base=run_path(str(pred/"replay.py"))
keys=("S","R","Z","O","E","A","c","Xo","w","XX","Bv","dp","rho","adj",
      "src","card","coeff","beta","T0","low","C6","C7","hp","cp", "OLD","ref",
      "b","nz","dot","ev","im","prodp","solve","oldw")
globals().update({k:base[k]for k in keys})
# Necessary clock pad equations before imposing any extra actions.
r6= [ -im(prodp(p,src[0]))/c for p,c in zip(card,coeff)]
rd= [ -im(prodp(p,src[1]))/c for p,c in zip(card,coeff)]
def clock_com(u):
  q=ref(E*S.Matrix([(1-x)*a for x,a in zip(c,u)]))
  f=ref(E*S.Matrix(u))
  return [x*ev(f,x)-ev(q,x)for x in XX]
g6=clock_com(rho)
gd=clock_com(adj)
mp=lambda a,x=XX:[u*v for u,v in zip(a,x)]
BB=[[a*x**j for a,x in zip(T0,XX)]for j in range(3)]
def proj(v):return [dot(g,v)for g in BB]
PA=[proj(mp(beta)),proj([a+b for a,b in zip(mp(r6),g6)]),
                    proj([a+b for a,b in zip(mp(rd),gd)])]
PB=[proj(beta),proj(r6),proj(rd)]
from itertools import permutations
def det(A):
 q=Z
 for p in permutations(range(len(A))):
  h=prod((A[i][p[i]] for i in range(len(A))),start=O)
  q+=(-1)**sum(p[i]>p[j]for i in range(len(A))for j in range(i+1,len(A)))*h
 return q
def ctr(x):
 return det([[a-x*b for a,b in zip(u,v)]for u,v in zip(PA,PB)])
def gsolve(x,use=(0,1)):
  eqs=[[a-x*b for a,b in zip(PA[i],PB[i])]for i in use]+[[u[1]for u in BB]]
  C=solve(eqs,[Z,Z,w[1]*XX[1]**3/6])
  g=[dot(C,[u[i]for u in BB])for i in range(8)]
  return C,g,[u for u in range(3)if u not in use][0]

lo,hi=R("0.2397281662115"),R("0.2397281662118")
assert ctr(b(lo))<0<ctr(b(hi))
c0=ctr(Z)
c3=-det(PB)
c1=(ctr(O)-ctr(-O))/2-c3
c2=(ctr(O)+ctr(-O))/2-c0
initial=b((lo+hi)/2)+Ball(0,b((hi-lo)/2).upper())
assert c1+2*c2*initial+3*c3*initial**2>0
for _ in range(205):
 md=(lo+hi)/2
 q=ctr(b(md))
 if q<0:lo=md
 elif q>0:hi=md
 else:raise RuntimeError("insufficient bracket precision")
ar=b((lo+hi)/2)+Ball(0,b((hi-lo)/2).upper())
rc,G,iii=gsolve(ar)
assert 0 in dot(rc,[a-ar*b for a,b in zip(PA[iii],PB[iii])])
piv=nz(dot(G,beta))
state=[]
for rr,cm in ((r6,g6),(rd,gd)):
 k=-dot(G,rr)/piv
 T=[a+k*b for a,b in zip(rr,beta)]
 assert 0 in dot(G,T)
 assert 0 in dot(G,[x*u+v for x,u,v in zip(XX,T,cm)])
 state.append(T)
gamma0,U0=state
assert b(".23972816621165")<ar<b(".23972816621167")
assert b("-.455")<piv<b("-.452")
print("An actual three-mode clock-pad cubic has a simple isolated real root, with both raw padded reads and the cardinal-null pivot paid.",flush=True)
pp=[[x**j for x in XX]for j in range(7)]

def ec(v):
 return [ev([b(z)for z in v],O-x)for x in XX]

def J(p):return [R(0)]+[v/(i+1)for i,v in enumerate(p)]
lam=nz(b(dp[-1]))
k6=[u+v for u,v in zip(gamma0,ec(C6))]
ud=ec(dp)
base7=[U0[i]-ec(J(dp))[i]+ec(C7)[i]-b(dp[-2])*k6[i]for i in range(8)]
ucd=ec(E*S.Matrix(hp(4)))
Z8=[[z*s for z,s in zip(Bv,[ev([b(f.nth(j))for j in range(3)],x)for x in XX])]
    for f in low[:2]]+[gamma0,U0]
oldin=[cp(7),hp(4),rho,adj]
zvec=[[Z]*8,[-x for x in ucd],gamma0,U0]
Aconst=[]
f7=[]
for v in oldin:
    u=E*S.Matrix(v)
    t=E*S.Matrix(OLD["act"](A,v))
    Aconst.append([a-z+k*b(u[-2]) for a,z,k in zip(ec(J(u)),ec(t),k6)])
    f7.append(b(u[-1]))
var=[(i,j)for i in range(3,8)for j in range(3,i+1)]
rhs=lambda i:[XX[i],XX[i]**2/2,XX[i]**3/3+G[i]/w[i]]
L0=[[Z]*8,[XX[1]/2,XX[1]/2]+[Z]*6]
for i in range(2,8):
    L0.append(solve([p[:3]for p in pp[:3]],rhs(i))+[Z]*5)
null=[]
for i,j in var:
    V=solve([p[:3]for p in pp[:3]],[-p[j]for p in pp[:3]])+[O if u==j else Z for u in range(3,8)]
    null.append(V)

def matrix(t):
    L=[list(a)for a in L0]
    for (i,_),x,y in zip(var,t,null):
        L[i]=[a+x*b for a,b in zip(L[i],y)]
    M=[[w[i]*a/nz(w[j])for j,a in enumerate(row)]for i,row in enumerate(L)]
    N=[list(row)for row in zip(*M)]
    k7=[(v+dot(a,ud))/lam for v,a in zip(base7,N)]
    return L,N,k7

def eqs(t):
    L,N,k7=matrix(t)
    f3=[w[i]*(dot(a,pp[3])-XX[i]**4/4)for i,a in enumerate(L)]
    f4=[w[i]*(dot(a,pp[4])-XX[i]**5/5)for i,a in enumerate(L)]
    E=[dot(f3,z)for z in Z8]+[dot(f4,Z8[0])]
    for v,c,j in zip(zvec,Aconst,f7):
        W=[z+dot(a,v)+j*k for z,a,k in zip(c,N,k7)]
        E.append(dot(G,W))
    return E

z=[Z]*len(var); f=eqs(z)
jac=list(map(list,zip(*[[v-y for v,y in zip(eqs([O if i==j else Z for i in range(len(var))]),f)]
                     for j in range(len(var))])))
assert len(f)==9 and len(var)==15
# Fixed rationally indexed pivot choice; no search in the verifier.
idx=[14,5,9,2,13,1,8,3,4]
answer=solve([[v[i]for i in idx]for v in jac],[-u for u in f])
h=[Z]*len(var)
for j,x in zip(idx,answer):h[j]=x
print("Nine original high constraints are paid by a live square affine solve in the causal reverse taps.",flush=True)
assert all(0 in x for x in eqs(h))
L,N,k7=matrix(h)
for j,targ in enumerate(([Z]*8,[Z]*8,G)):
    for i,row in enumerate(L):
        assert 0 in w[i]*(dot(row,pp[j])-XX[i]**(j+1)/(j+1))-targ[i]
oldcol=[[E[i,j]for i in range(8)]for j in range(12)]
K=[[ec(J(d))[i]-dot(N[i],ec(d))+b(d[6])*k6[i]+b(d[7])*k7[i]for d in oldcol]
    for i in range(8)]
tab=[[b(x)for x in row]+[Z]*(20-len(row))for row in A]
tab.extend((K[i]+N[i][::-1])for i in range(7,-1,-1))
c0=[b(x)for x in c]+[(O-x)for x in XX[::-1]]
w0=oldw+w[::-1]
assert all(tab[i][j].is_zero()for i in range(20)for j in range(i+1,20))
assert all(0 in sum(a)-x for a,x in zip(tab,c0))
@lru_cache(None)
def phi(tree):
    if not tree:return (O,)*20
    return tuple(prod(v,start=O)for v in zip(*(act(k)for k in tree)))
@lru_cache(None)
def act(t):
    return tuple(dot(a,phi(t))for a in tab)
count=0
for j in range(1,13):
    for tree in OLD["trees"](j):
        e=dot(w0,phi(tree))-O/OLD["den"](tree)
        assert 0 in e and abs(e).upper()<b("1e-59"),(j,tree,e)
        count+=1
assert count==7813
witness=((),)*4+(((),)*4+(((),()),),)
assert OLD["size"](witness)==13 and OLD["den"](witness)==312
e=dot(w0,phi(witness))-O/312
assert b("-1.404559e-9")<e<b("-1.404558e-9")
print("All 7,813 original rooted conditions through size 12 enclosed; strict mixed order-13 failure in (-1.404559e-9,-1.404558e-9).",flush=True)
