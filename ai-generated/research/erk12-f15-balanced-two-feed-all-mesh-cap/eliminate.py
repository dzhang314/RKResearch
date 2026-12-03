"""Real outward elimination of the exact cubic pencil at every possible w."""
from itertools import combinations
from flint import arb_mat,arb_poly,fmpq_mat
from dep import read,ar,Z,O,I,val,mul,nodal,zr,nz

def primitive(P):return [Z]+[v/(i+1)for i,v in enumerate(P)]

def sylvester(f,g,n,m):
    assert f.degree()==n and g.degree()==m
    nz(f[n]);nz(g[m])
    rows=[[Z]*j+list(P)+[Z]*(ind-1-j)
          for P,ind in ((f,m),(g,n))for j in range(ind)]
    return arb_mat(rows)

def certify_inv(A):
    nd=A.nrows()
    inv=fmpq_mat([[A[i,j].mid().fmpq()for j in range(nd)]for i in range(nd)]).inv()
    assert inv.det()!=0
    w=arb_mat(inv)*A
    err=max(sum(abs(w[i,j]-int(i==j)).upper()for j in range(nd))for i in range(nd))
    assert err<ar("1e-35")
    return err

def test(w,K):
    func=(lambda p:val(p,w),lambda p:I(p,w),lambda p:I([Z]+p,w))
    M=arb_mat([[f([Z]*i+K)for i in range(3)]for f in func])
    dd=nz(M.det())
    V=M.inv()
    P=[[sum(([Z]*i+K+[Z]*(2-i))[k]*V[i,j]for i in range(3))
        for k in range(8)]for j in range(3)]
    for j,p in enumerate(P):
        for i,f in enumerate(func):zr(f(p)-int(i==j))
    T=[O,-O]
    N=[[I(mul([Z]*j+T,p),O)for p in P]for j in range(4)]
    L=[[I(mul([Z]*j+T,primitive(p)),O)for p in P]for j in range(3)]
    zero_branch=nz(L[0][0])
    X=arb_poly([Z,O]); W=w-X
    F=[]
    for j in range(3):
        l,m,n=L[j],N[j],N[j+1]
        F.append((l[0],W*(l[1]+l[2]*X)-n[0]+X*m[0],
                  -(n[1]+n[2]*X)+X*(m[1]+m[2]*X)))
    def reduced_resultant(f,g):
        a,b,c=f;d,e,k=g
        return W*(a*k-c*d)**2-(a*e-b*d)*(b*k-c*e)
    R01=reduced_resultant(F[0],F[1])
    R02=reduced_resultant(F[0],F[2])
    Y=sylvester(R01,R02,6,6)
    out=nz(Y.det())
    assert abs(out).lower()>ar("1e-102")
    rem=certify_inv(Y)
    print(w.str(21),"old normalized moment pivot",dd.str(17),
          "; zero-primitive coefficient",zero_branch.str(17))
    print("two reduced degree-six resultants, Sylvester determinant",out.str(17),
          "; rational-center inverse error",rem.str(8))

def all_roots():
    _,G=read()
    nodes=[Z]+G["old"][1:5]
    K=nodal(nodes)
    d=(ar(120)**2-4*528*5).sqrt()
    p=((120+d)/1056).sqrt();q=((120-d)/1056).sqrt()
    ww=(O/2-p,O/2-q,O/2,O/2+q,O/2+p)
    for a,b in combinations([O]+nodes+list(ww),2):nz(a-b)
    for w in ww:
        assert 0<w<1
        test(w,K)
    print("all five exact real Jacobi horizons, including both conjugate pairs")

if __name__=="__main__":all_roots()
