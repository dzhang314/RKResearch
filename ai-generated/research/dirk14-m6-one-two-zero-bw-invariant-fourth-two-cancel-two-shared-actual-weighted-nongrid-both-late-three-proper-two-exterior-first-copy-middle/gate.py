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
src=folder('-three-proper-two-exterior-first-copy-first')/'gate.py'
tree=parse(src.read_text(),filename=str(src))
assert isinstance(tree.body[-1],For) and not any(isinstance(n,For) for n in tree.body[:-1])
J=ModuleType('paid_first_copy_first'); J.__file__=str(src)
exec(compile(Module(body=tree.body[:-1],type_ignores=tree.type_ignores),str(src),'exec'),J.__dict__)
C=J.C
if direct:
    E=J.E; RR=J.RR
else:
    from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

S={1:((1,2),(0,1,2),(0,1,2),(0,1)), 2:((1,2,3),(0,1,2,3),(0,1,2))}
FS=((1,2),(0,1,2),(0,1))
allowedF={(i,j) for j,s in enumerate(FS) for i in s}
for X in S.values():
    sr=J.syl_rows(tuple(reversed(FS)),tuple(reversed(X)),())
    assert {sum(v) for p in permutations(range(len(sr))) for v in product(*(sr[i][j] for i,j in enumerate(p)))}==set(range(1,10))

def data(K,R,a,b,c,mode):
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
 z=K(1);t=(a,z,b) if mode==1 else (a,b,z); P0,Q0,R0=t;e=P0**3/6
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
 T=(p2(Q0**3/6)-U)/(P0*(Q0-P0)); delta=p2(Q0/2)-T*(P0/Q0)
 L=lambda r:interp((P0,Q0),(U*(3*P0/2),U*(P0+Q0)+Q0**3*(Q0-2*P0)/12),r)
 H=lambda r:interp((P0,Q0),(U*P0/2,U*delta+T*e),r)
 ds=(e,U,V)
 ga=row(t+(c,),(z/2,z/3,z/4,z/5))
 guard=ga[-1]*(c-z)
 assert guard!=K(0)
 W=-sum((q*(g*(x-z)) for q,g,x in zip(ds,ga,t)),p2(0))/guard
 Ya=row(t,(U*(R0*R0/2),U*(V+R0**3/3),U*(R0**4/4)+V*L(R0)))
 Kbar=interp(t,(U*V*(P0**2/2),V*(U*delta*Q0+T*e*P0),sum(Y*d*x for Y,d,x in zip(Ya,ds,t))),c)
 B5=interp(t,(U*V*(9*P0**2/5),V*(T*P0**4+delta*(Q0**4)-Q0**5/5),
              sum(Y*x**4 for Y,x in zip(Ya,t))-U*(R0**5/5)),c)
 X=row(t+(c,),(U*V*(c*c/2),U*V*(W+c**3/3),U*V*(c**4/4)+W*V*L(c),U*V*(c**5/5)+W*B5))
 F=sum(Y*d for Y,d in zip(Ya,ds))-V*H(R0)
 G=sum(u*d for u,d in zip(X,ds+(W,)))-W*V*H(c)
 B=sum(u*d*(x-c) for u,d,x in zip(X,ds,t))-W*(Kbar-V*H(c)*c)
 return F,G,B,guard

def ResV(K,R,F,G,m):
    f=tuple(F.vcoeff(i) for i in (2,1,0))
    g=tuple(G.vcoeff(i) for i in range(m,-1,-1))
    if not direct:
        ys=tuple(J.gaussdet(K,J.syl_rows(tuple(t(K(i)) for t in f),tuple(t(K(i)) for t in g),K(0)))
                 for i in range(10))
        x=R.gen()
        return sum(v*prod((x-u)/(i-u) for u in range(10) if u!=i) for i,v in enumerate(ys))
    rows=J.syl_rows(f,g,R(0))
    n=len(rows); val=[R(1)]+[R(0)]*((1<<n)-1)
    for mask in range(1,1<<n):
        inds=[i for i in range(n) if mask>>i&1]
        r=len(inds)-1
        val[mask]=sum((-1)**(r-j)*rows[r][i]*val[mask^(1<<i)] for j,i in enumerate(inds))
    return val[-1]


for p in (202751,202987):
    if direct:
        nodes=E.set_prime(p,True)
        RR.init(E,p,(0,1))
    else:
        R0=fmpz_mod_poly_ctx(p)
        unit,fs=R0(list(C.D)).factor()
        assert int(unit)==429 and len(fs)==6 and all(f.degree()==m==1 for f,m in fs)
        nodes=tuple(sorted(int(-f[0]/f[1]) for f,m in fs))
    ps={q:J.get_parts(p,nodes,q) for q in combinations(nodes,3)}
    for mode,X in S.items():
        allowed={(i,j) for j,s in enumerate(X) for i in s}
        m=len(X)-1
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
                F,G,H,guard=data(K,R,a,b,c,mode)
                assert set(F.x)<=allowedF and set(G.x)<=allowed and set(H.x)<=allowed
                f0,g0=ResV(K,R,F,G,m),ResV(K,R,F,H,m)
                assert f0.degree()==g0.degree()==9 and f0[0]==g0[0]==K(0)
                f1,g1=(R([v[i] for i in range(1,10)]) for v in (f0,g0))
                h=J.ResU(K,f1,g1)
                gs=(guard,f0[9],g0[9],h)
                assert all(r!=K(0) for r in gs)
                guards=[u*norm(r)%p for u,r in zip(guards,gs)]
                count+=k
        assert count==360 and all(guards)
        print(p,mode,count,'complete cubic placements; pair pivot, two degree-eight leading and padded resultant norms:',*guards)
    
