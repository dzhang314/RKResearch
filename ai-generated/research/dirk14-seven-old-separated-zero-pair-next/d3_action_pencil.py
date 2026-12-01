"""Test all four true next action rows after the exact D3 shallow repair."""
from itertools import combinations,permutations
from operator import mul
from fractions import Fraction
from functools import reduce
from sympy.polys.rings import ring
from scout import space

def det(mat,P):
    n=len(mat)
    return sum(((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n))*
                reduce(mul,[row[i]for i,row in zip(p,mat)],P.one)
                for p in permutations(range(n))),P.zero)

def go():
    T,N,E,W=space()
    G=T.G;O=G.O;Z=G.Z
    assert W[:2]==(42,42) and len(W[3])==3
    d3=T.defect(N,3)
    rows=[T.dual(e,3)for e in T.coord]
    u=next(w for w in W[3]if any(G.dot(r,w)for r in rows))
    d3rho=[G.dot(r,u)for r in rows]
    print("D3 direction live indices",[j for j,v in enumerate(d3rho)if v],flush=True)
    sol=G.affine(E+rows,[Z]*(len(E)+13))
    assert sol[:2]==(43,43) and len(sol[3])==2
    k=sol[3]
    nu=[[a-b for a,b in zip(p,q)]for p,q in zip(T.add(N,u),N)]
    P,s=ring("s",G.K)
    M=[];B=[]
    for z in T.rep[0]:
        d=[T.duald(z,v)for v in (d3,d3rho)]
        M.append([sum((a*G.dot(b,c)for a,b in zip((P.one,s),d)),P.zero)for c in k])
        p=[T.act(v,z)for v in (N,nu)]
        B.append(-sum((s**(i+j)*G.dot(a,b)for i,a in enumerate((d3,d3rho))
                      for j,b in enumerate(p)),P.zero))
    minors=lambda W,n:[det([list(r)for r in sel],P)for sel in combinations(W,n)]
    g=lambda ps:reduce(lambda a,b:a.gcd(b),ps,P.zero)
    deg=lambda p:max((i for (i,)in p),default=-1)
    assert all(not v for v in minors(M,2))
    cp=[v for row in M for v in row]
    ap=[M[i][k]*B[j]-M[j][k]*B[i]
        for i,j in combinations(range(len(M)),2)for k in range(2)]
    c=g(cp)
    a=g(ap)
    assert all(deg(p)==1 for p in cp) and all(deg(p)==2 for p in ap)
    assert a==c and deg(c)==1
    print("True D3 action coefficient rank is at most one; all augmented minors share exactly the affine coefficient pole.",flush=True)
    x=-c.get((0,),Z)/c[(1,)]
    val=lambda p:sum((v*(x**i if i else O)for (i,),v in p.items()),Z)
    assert not any(val(v)for v in cp) and any(val(v)for v in B)
    p=T.add(N,[x*t for t in u])
    q=T.defect(p,3)
    E2=E+rows+[T.duald(z,q)for z in T.rep[0]]
    rhs=[Z]*(len(E)+len(rows))+[-G.dot(q,T.act(p,z))for z in T.rep[0]]
    new=G.affine(E2,rhs)
    assert new[:2]==(43,Fraction(87,2)) and new[2] is None
    print("At that sole pole the actual coefficient matrix is zero and its right side is nonzero.",flush=True)
    return T,N

if __name__=="__main__":
    go()
