#!/usr/bin/env python3
"""Exact affine fourth-cut pivot and the independent pure opening exclusion."""
from ast import For,Module,parse
from hashlib import sha256
from itertools import combinations,permutations
from math import prod
from os import environ,pathsep
from pathlib import Path
from sys import argv
from types import ModuleType

assert argv[1:] in ([],['direct'])
direct=bool(argv[1:])
here=Path(__file__).resolve().parent
roots=tuple(Path(s).resolve() for s in environ.get('RK_M5_INPUT_ROOTS',str(here.parent)).split(pathsep))
pins=dict(line.split('\t') for line in (here/'PINNED.tsv').read_text().splitlines()[1:])
name,h=next((n,h) for n,h in pins.items() if n.endswith('-three-proper-two-exterior-first-copy-fourth'))
src=next(r/name/'gate.py' for r in roots if (r/name/'SHA256SUMS').is_file() and
         sha256((r/name/'SHA256SUMS').read_bytes()).hexdigest()==h)
tree=parse(src.read_text(),filename=str(src))
assert isinstance(tree.body[-1],For) and not any(isinstance(n,For) for n in tree.body[:-1])
L=ModuleType('paid_fourth_cubic'); L.__file__=str(src)
exec(compile(Module(body=tree.body[:-1],type_ignores=tree.type_ignores),str(src),'exec'),L.__dict__)
C,J=L.C,L.J
if direct:
    E=J.E;RR=J.RR
else:
    from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx

def cubic_data(p,a,b,c):
    ts=(a,b,c)
    if direct:
        F=C.stdlib_cubic(a,b,c,p)
        def D(X):
            S=(0,1)
            for t in (a,b,c,X):S=C.mul(S,(-t,1),p)
            I=(0,)+tuple(v*pow(i+1,-1,p)%p for i,v in enumerate(S))
            q=tuple((t**4*(t-X),t**5*(t-X),C.mod_at(I,t,p)) for t in ts)
            return sum((-1)**sum(u[i]>u[j] for i,j in combinations(range(3),2))*
                       prod(q[i][u[i]] for i in range(3)) for u in permutations(range(3)))%p
        vals=[D(x) for x in range(4)]
        G=[0]*4; M=(1,)
        for i in range(4):
            d=vals[0]*pow(prod(range(1,i+1)),-1,p)
            for j,v in enumerate(M):G[j]=(G[j]+d*v)%p
            vals=[(y-x)%p for x,y in zip(vals,vals[1:])]
            M=C.mul(M,(-i,1),p)
        assert G[-1]
        return F[-1],G[-1],C.stdlib_res(F,tuple(G),p)
    R=fmpz_mod_poly_ctx(p);X=R.gen()
    s=a+b+c;v=a*b+a*c+b*c;u=a*b*c
    def I(t,k):
        return sum(w*t**(i+k+1)*pow(i+k+1,-1,p) for i,w in enumerate((0,-u,v,-s,1)))%p
    J0,J1=(tuple(I(t,k+1)-X*I(t,k) for t in ts) for k in (0,1))
    def comb(A,B):
        return (b-a)*A[0]*A[1]*B[2]+(a-c)*A[0]*A[2]*B[1]+(c-b)*A[1]*A[2]*B[0]
    F=comb(J0,J1)
    G=comb(tuple((t-X)*pow(t,4,p) for t in ts),J0)
    assert F.degree()==G.degree()==3
    return int(F[3]),int(G[3]),int(F.resultant(G))

for p in (202751,202987):
    if direct:
        nodes=E.set_prime(p,True); RR.init(E,p,(0,1))
    else:
        R=fmpz_mod_poly_ctx(p)
        unit,factors=R(list(C.D)).factor()
        assert int(unit)==429 and len(factors)==6 and all(m==f.degree()==1 for f,m in factors)
        nodes=tuple(sorted(int(-f[0]/f[1]) for f,m in factors))
    parts={q:J.get_parts(p,nodes,q) for q in combinations(nodes,3)}
    ords=tuple(permutations(nodes,3))
    norms=[1]*3
    for a,b,c in ords:
        q=cubic_data(p,a,b,c)
        assert all(v%p for v in q)
        norms=[u*v%p for u,v in zip(norms,q)]
    print(p,len(ords),'pure first exterior guard: two cubic leading coefficients and resultant norms:',*norms,flush=True)
    for mode in range(4):
        i=0; norms=[1]*4
        for a,b,c in ords:
            for f in parts[tuple(sorted((a,b,c)))]:
                if direct:
                    k=len(f)-1; RR.init(E,p,f)
                    K,R,z=RR.B,RR.Poly,RR.B((0,1))
                    def norm(r):return r.norm()%p
                else:
                    k=f.degree()
                    K=fq_default_ctx(modulus=f,var='z',check_prime=False,check_modulus=False)
                    R,z=fq_default_poly_ctx(K),K.gen()
                    def norm(r):return int(r**((p**k-1)//(p-1)))%p
                ns=[K(a),K(b),K(c)]; ns.insert(mode,z)
                u=ns[-1]
                assert u!=K(0)
                F,G,v=L.data(K,R,*(t/u for t in ns[:3]))
                assert F.degree()==G.degree()==3
                q=(v,F[3],G[3],L.det(K,F,G))
                assert all(t!=K(0) for t in q)
                norms=[u*norm(r)%p for u,r in zip(norms,q)]
                i+=k
        assert i==360 and all(norms)
        print(p,mode,i,'fourth-contact pivot: pure tap, cubic leading and resultant norms:',*norms,flush=True)

