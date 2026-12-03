"""Actual contact-family sensitivities; no derivative from an off-contact limit."""
from itertools import combinations
from flint import arb_mat
from dep import eq,bd

def audit():
    U,G=bd.read()
    bd.N=10
    X=bd.lift(U[:-1])+[bd.J(bd.Z)]
    F,T=eq(X,bd.J(bd.O),True)
    assert 0 in F[3].x
    piv=[0,4,2]
    free=[j for j in range(10)if j not in piv]
    A=arb_mat([[H.d[i]for i in piv]for H in F[:3]])
    B=arb_mat([[-H.d[i]for i in free]for H in F[:3]])
    V=A.solve(B)
    def direction(t,j):return t.d[free[j]]+sum(t.d[i]*V[k,j]for k,i in enumerate(piv))
    J=[[direction(t,i)for i in range(len(free))]for t in F[4:6]]
    def det(L):return arb_mat([[r[i]for i in L]for r in J]).det()
    W=max(combinations(range(len(free)),2),key=lambda t:abs(det(t)).lower())
    assert 0 not in det(W)
    name=["rho","u=a","x","y","b","h","e","w","theta","la"]
    print("literal-contact actual E2,H1",*[v.x.str(18)for v in F[4:6]])
    for i,j in enumerate(free):
        print("free",name[j],*[a[i].str(16)for a in J],
              "scalar dz / safe pivot slopes",direction(T["dz"],i).str(12),direction(T["dh"],i).str(12))
    print("true contact E2/H1 independent on",*[name[free[i]]for i in W],det(W).str(17))
    return [free[i]for i in W]

if __name__=="__main__":audit()
