#!/usr/bin/env python3
"""Actual first-copy-first no-prior-exterior contact over every paid cubic place."""
from ast import For,Module,parse
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations,permutations,product
from math import prod
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType

assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(x).resolve() for x in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
def folder(suffix):
    name,digest=next((n,h) for n,h in pins.items() if n.endswith(suffix))
    return next(r/name for r in roots if (r/name/'SHA256SUMS').is_file() and
                             sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==digest)
def load(suffix,file,key):
    spec=spec_from_file_location(key,folder(suffix)/file)
    obj=module_from_spec(spec); spec.loader.exec_module(obj)
    return obj
src=folder('-three-proper-two-exterior-ingress')/'gate.py'
tree=parse(src.read_text(),filename=str(src))
assert isinstance(tree.body[-1],For) and not any(isinstance(n,For) for n in tree.body[:-1])
C=ModuleType('paid_3p2e_clock'); C.__file__=str(src)
exec(compile(Module(body=tree.body[:-1],type_ignores=tree.type_ignores),str(src),'exec'),C.__dict__)
if direct:
    E=load('-straddle-first-gap-clock','poly_engine.py','literal_modular_engine')
    RR=load('-straddle-outside-gap-exclusion','residue_ring.py','literal_quotient_engine')
else:
    from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

def syl_rows(f,g,zero):
    n,m=len(g)-1,len(f)-1
    return tuple((zero,)*i+f+(zero,)*(n-1-i) for i in range(n)) + \
           tuple((zero,)*i+g+(zero,)*(m-1-i) for i in range(m))

# Hand-derived support ledger, not inferred from finite-field examples.
S=({0:(1,2),1:(0,1,2),2:(0,1)},
   {0:(2,3),1:(1,2,3),2:(0,1,2),3:(0,1)})
sr=syl_rows(tuple(S[0][i] for i in (2,1,0)),tuple(S[1][i] for i in (3,2,1,0)),())
assert {sum(v) for p in permutations(range(5)) for v in product(*(sr[i][j] for i,j in enumerate(p)))}==set(range(2,11))
allowed=[{(i,j) for j,v in k.items() for i in v} for k in S]

def data(K,R,a,b,c):
 def p2(v):
  if isinstance(v,P):return v
  return P({(0,0): v if isinstance(v,type(K(0))) else K(v)})
 class P:
  def __init__(t,x):t.x={m:v for m,v in x.items() if v!=K(0)}
  def __add__(t,g):
   g=p2(g); out=t.x.copy()
   for m,v in g.x.items():out[m]=out.get(m,K(0))+v
   return P(out)
  __radd__=__add__
  def __neg__(t):return P({m:-v for m,v in t.x.items()})
  def __sub__(t,g):return t+-p2(g)
  def __rsub__(t,g):return p2(g)+-t
  def __mul__(t,g):
   g=p2(g);out={}
   for m,v in t.x.items():
    for n,w in g.x.items():
     k=(m[0]+n[0],m[1]+n[1]);out[k]=out.get(k,K(0))+v*w
   return P(out)
  __rmul__=__mul__
  def __truediv__(t,s):return t*(K(1)/s)
  def vcoeff(t,j):return R([t.x.get((i,j),K(0)) for i in range(4)])
  def __iter__(t):raise TypeError('need scalar coefficient explicitly')
 z=K(1);e=z/6
 U=P({(1,0):z});V=P({(0,1):z})
 def row(ts,M):
  rows=[]
  if direct:
   n=len(ts)
   mat=[[t**(i+1) for t in ts]+[K(int(i==j)) for j in range(n)] for i in range(n)]
   for i in range(n):
    u=z/mat[i][i]
    mat[i]=[q*u for q in mat[i]]
    for j in range(n):
     if j==i:continue
     v=mat[j][i]
     mat[j]=[x-v*y for x,y in zip(mat[j],mat[i])]
   return tuple(sum(x*u for x,u in zip(M,r[n:])) for r in mat)
  for t in ts:
   q=[z];den=t
   for u in ts:
    if u==t:continue
    q=[(q[i-1] if i else K(0))-u*(q[i] if i<len(q) else K(0)) for i in range(len(q)+1)]
    den*=t-u
   rows.append(sum(m*(k/den) for m,k in zip(M,q)))
  return tuple(rows)
 def interp(ts,vs,t):
  if direct:
   dd=list(vs)
   for i in range(1,len(ts)):
    for j in range(len(ts)-1,i-1,-1):dd[j]=(dd[j]-dd[j-1])/(ts[j]-ts[j-i])
   ans=dd[-1]
   for i in range(len(ts)-2,-1,-1):ans=ans*(t-ts[i])+dd[i]
   return ans
  return sum(v*prod((t-u)/(s-u) for u in ts if u!=s) for s,v in zip(ts,vs))
 T=(p2(a**3/6)-U)/(a-z); delta=p2(a/2)-T*(z/a)
 L=lambda r:interp((z,a),(U*(3*z/2),U*(z+a)+a**3*(a-2*z)/12),r)
 H=lambda r:interp((z,a),(U/2,U*delta+T*e),r)
 ga=row((z,a,b,c),(K(0),z,3*z/2,9*z*z/5))
 assert ga[-1]*(c-z)!=K(0)
 W=-(U*(ga[1]*(a-z))+V*(ga[2]*(b-z)))/(ga[3]*(c-z))
 Ya=row((z,a,b),(U*(b*b/2),U*(V+b**3/3),U*(b**4/4)+V*L(b)))
 H1=tuple((z,a,b))
 Kbar=interp(H1, (U*V/2,V*(U*delta*a+T*e),sum(Y*d*t for Y,d,t in zip(Ya,(e,U,V),H1))),c)
 B5=interp(H1,(U*V*(9*z/5),V*(T+delta*(a**4)-a**5/5),sum(Y*t**4 for Y,t in zip(Ya,H1))-U*(b**5/5)),c)
 X=row((z,a,b,c),(U*V*(c*c/2),U*V*(W+c**3/3),U*V*(c**4/4)+W*V*L(c),U*V*(c**5/5)+W*B5))
 F=sum(Y*d for Y,d in zip(Ya,(e,U,V)))-V*H(b)
 G=sum(u*d for u,d in zip(X,(e,U,V,W)))-W*V*H(c)
 H0=sum(u*d*(t-c) for u,d,t in zip(X,(e,U,V),(z,a,b)))-W*(Kbar-V*H(c)*c)
 return F,G,H0,ga[-1]*(c-z)

def gaussdet(K,M):
    a=[list(r) for r in M]; u=K(1)
    for i in range(len(a)):
        k=next((j for j in range(i,len(a)) if a[j][i]!=K(0)),None)
        if k is None:return K(0)
        if k!=i:a[i],a[k],u=a[k],a[i],-u
        v=a[i][i];u*=v
        for j in range(i+1,len(a)):
            w=a[j][i]/v
            a[j]=[x-w*y for x,y in zip(a[j],a[i])]
    return u

def ResV(K,R,F,G):
    def row(a,n):return tuple(a.vcoeff(i) for i in range(n,-1,-1))
    f,g=row(F,2),row(G,3)
    if not direct:
        ys=tuple(gaussdet(K,syl_rows(tuple(t(K(i)) for t in f),tuple(t(K(i)) for t in g),K(0)))
                 for i in range(11))
        x=R.gen()
        return sum(v*prod((x-u)/(i-u) for u in range(11) if u!=i) for i,v in enumerate(ys))
    rows=syl_rows(f,g,R(0))
    val=[R(1)]+[R(0)]*31
    for mask in range(1,32):
        inds=[i for i in range(5) if mask>>i&1]
        r=len(inds)-1
        val[mask]=sum((-1)**(r-j)*rows[r][i]*val[mask^(1<<i)] for j,i in enumerate(inds))
    return val[-1]

def ResU(K,F,G):
    if not direct:
        f,g=(tuple(t[i] for i in range(8,-1,-1)) for t in (F,G))
        return gaussdet(K,syl_rows(f,g,K(0)))
    r=K(1)
    while G.degree()>0:
        H=F.rem(G)
        if not H:return K(0)
        m,n,k=F.degree(),G.degree(),H.degree()
        r=r*((-1)**(m*n))*(G[n]**(m-k))
        F,G=G,H
    return r*G[0]**F.degree()

def get_parts(p,labels,key):
    a,b,c=key
    if direct:
        f=C.stdlib_cubic(a,b,c,p)
        q=E.sc(f,E.inv(f[-1]))
        lin=tuple(w for w in range(p) if C.mod_at(q,w,p)==0)
        parts=[]
        for w in lin:
            v=(-w%p,1)
            q,r=RR.quotrem(q,v)
            assert not r
            parts.append(v)
        if len(q)>1:parts.append(q)
        assert E.prodpoly(parts)==E.sc(f,E.inv(f[-1])) and sum(len(g)-1 for g in parts)==3
        return parts
    S=fmpz_mod_poly_ctx(p); z=S.gen()
    x,y,u=a+b+c,a*b+a*c+b*c,a*b*c
    def ant(t,k):
        return sum(q*t**(i+k+1)*pow(i+k+1,-1,p) for i,q in enumerate((0,-u,y,-x,1)))%p
    P,Q=([ant(t,k+1)-z*ant(t,k) for t in (a,b,c)] for k in (0,1))
    f=(b-a)*P[0]*P[1]*Q[2]+(a-c)*P[0]*P[2]*Q[1]+(c-b)*P[1]*P[2]*Q[0]
    unit,ps=f.factor()
    assert f.degree()==3 and all(e==1 for _,e in ps) and sum(g.degree() for g,_ in ps)==3
    return tuple(g for g,e in ps)

for p in (202751,202987):
    if direct:
        nodes=E.set_prime(p,True)
        RR.init(E,p,(0,1))
    else:
        R0=fmpz_mod_poly_ctx(p)
        unit,fs=R0(list(C.D)).factor()
        assert int(unit)==429 and len(fs)==6 and all(f.degree()==m==1 for f,m in fs)
        nodes=tuple(sorted(int(-f[0]/f[1]) for f,m in fs))
    ps={q:get_parts(p,nodes,q) for q in combinations(nodes,3)}
    count=0; guards=[1,1,1,1]
    for a0,b0,c0 in permutations(nodes,3):
        for f in ps[tuple(sorted((a0,b0,c0)))]:
            if direct:
                k=len(f)-1; RR.init(E,p,f)
                K,R,z=RR.B,RR.Poly,RR.B((0,1))
                def norm(r): return r.norm()%p
            else:
                k=f.degree()
                K=fq_default_ctx(modulus=f,var='z',check_prime=False,check_modulus=False)
                R,z=fq_default_poly_ctx(K),K.gen()
                def norm(r): return int(r**((p**k-1)//(p-1)))%p
            a,b,c=(K(u)/z for u in (a0,b0,c0))
            assert all(t!=K(0) for t in (a,b,c,a-1,b-1,c-1,b-a,c-a,c-b))
            F,G,H,guard=data(K,R,a,b,c)
            assert set(F.x)<=allowed[0] and set(G.x)<=allowed[1] and set(H.x)<=allowed[1]
            f0,g0=ResV(K,R,F,G),ResV(K,R,F,H)
            assert f0.degree()==g0.degree()==10 and f0[0]==f0[1]==g0[0]==g0[1]==K(0)
            f1,g1=(R([v[i] for i in range(2,11)]) for v in (f0,g0))
            h=ResU(K,f1,g1)
            gs=(guard,f0[10],g0[10],h)
            assert all(r!=K(0) for r in gs)
            guards=[u*norm(r)%p for u,r in zip(guards,gs)]
            count+=k
    assert count==360 and all(guards)
    print(p,count,'complete cubic placements; pair pivot, two degree-eight leading and padded resultant norms:',*guards)

