"""Exact fixed interpolation operator on actual alias models."""
from fractions import Fraction as Q
from importlib.util import module_from_spec,spec_from_file_location
from itertools import permutations
from math import prod
from pathlib import Path
from flint import nmod_poly
import sys

sys.dont_write_bytecode=True
source=(Path(__file__).resolve().parents[1]
        /"erk12-nineteen-quiet-complementary-packed-donors"/"replay.py")
spec=spec_from_file_location("packed_donors",source)
A=module_from_spec(spec)
spec.loader.exec_module(A)


def solve(M,b,p):
    m=[[A.md(x,p) for x in row]+[v%p] for row,v in zip(M,b)]
    n=len(b)
    for i in range(n):
        j=next(j for j in range(i,n) if m[j][i])
        m[i],m[j]=m[j],m[i]
        u=pow(m[i][i],-1,p)
        m[i]=[a*u%p for a in m[i]]
        for j in range(n):
            if i!=j:
                v=m[j][i]
                m[j]=[(a-v*b)%p for a,b in zip(m[j],m[i])]
    return [row[-1] for row in m]


def check(prime,expected):
    roots,_,f,_=A.fixed(prime)
    jF={a:A.J(A.divlin(A.F,a)) for a in roots}
    rows=[]
    for x,y in permutations(roots,2):
        sites=[a for a in roots if a!=x]
        K={a:A.unit(A.ev(jF[a],y)/f[y]-A.ev(jF[a],x)/f[x],prime) for a in sites}
        U=[[0]*(i+2)+[Q(1,i+2)] for i in range(5)]
        JU=[A.J(u) for u in U]
        H={a:[A.ev(w,a)-f[a]*A.ev(w,x)/f[x] for w in JU] for a in sites}
        I={a:[K[a]*A.ev(w,a)/A.unit(a*(a-x),prime) for w in U] for a in sites}
        model=[ [A.ev(u,x) for u in U],H[y] ]+[I[a] for a in sites[:3]]
        d=A.det(model,prime)
        assert d
        T,l=[],[]
        for i in range(3):
            q=solve(model,[0,0]+[a**i for a in sites[:3]],prime)
            assert [A.md(sum(t*u for t,u in zip(q,I[a])),prime)
                    for a in sites]==[a**i%prime for a in sites]
            l.append(sum(q[k]*x**(k+1) for k in range(5))%prime)
            out=A.interp(sites,[sum(u*v for u,v in zip(q,H[a]))*K[a]/(a*(a-x))
                                for a in sites],prime)
            assert A.md(A.ev(out,y),prime)==0
            T.append(nmod_poly([A.md(u,prime) for u in A.divlin(out,y)],prime))
        X=nmod_poly([0,1],prime)
        p,q=T[1]-X*T[0],T[2]-X*X*T[0]
        assert (p.degree(),q.degree())==(3,4)
        pa,pb=[int(p[i]) for i in range(4)],[int(q[i]) for i in range(5)]
        syl=A.det([[0]*i+pa+[0]*(3-i) for i in range(4)]
                 +[[0]*i+pb+[0]*(2-i) for i in range(3)],prime)
        ending=int(T[0][2] or T[1][2])
        advance=lambda r:[sum(r[i]*int(T[j][i]) for i in range(3))%prime for j in range(3)]
        obs=A.det([l,advance(l),advance(advance(l))],prime)
        assert syl and ending and obs
        rows.append((d,syl,ending,obs))
    assert len(rows)==20 and tuple(prod(x)%prime for x in zip(*rows))==expected
    print(f"20 actual first10 invariant-geometry tests: {expected} mod {prime}")


if __name__=="__main__":
    A.SPLITS[1013]=(347,468,507,546,667)
    A.SPLITS[1549]=(238,392,775,1158,1312)
    for p,expected in ((181,(75,172,139,179)),(479,(257,225,236,40)),
                       (1013,(909,168,704,458)),(1549,(603,1434,831,1155))):
        check(p,expected)
