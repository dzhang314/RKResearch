"""Outward derivative of H1 on the already paid E2/low/safe manifold."""
from flint import arb_mat
from dep import chain_read,bd,c2root,eq,simple
from no_h1_tap import formulas
from itertools import combinations

def run():
    U,G=chain_read();bd.N=11
    X=bd.lift(U[:-1]); O=bd.J(bd.O)
    d,disc=c2root(X,O,1);Y=X+[d]
    f,g=eq(Y,O,True)
    h,hh,ed=formulas(Y,O,True)
    assert 0 in h.x-f[5].x
    a=f[:3]+[simple(Y,O)]
    piv=[0,8,2,9];free=[i for i in range(11)if i not in piv]
    J=arb_mat([[F.d[i]for i in piv]for F in a])
    R=arb_mat([[-F.d[i]for i in free]for F in a])
    VV=J.solve(R)
    def get(y,k):return y.d[free[k]]+sum(y.d[i]*VV[j,k]for j,i in enumerate(piv))
    h0=[get(h,j)for j in range(len(free))]
    phys=h*g["detpair"]
    ys=(h,hh,f[7])
    A=[[get(y,j)for j in range(len(free))]for y in ys]
    def determinant(I):return arb_mat([[a[i]for i in I]for a in A]).det()
    I=max(combinations(range(len(free)),3),key=lambda i:abs(determinant(i)).lower())
    DD=determinant(I);assert 0 not in DD
    names=("rho","u","x","y","a","b","h","e","z","w","Theta")
    mx=max(range(len(free)),key=lambda i:abs(h0[i]).lower())
    assert 0 not in h0[mx]
    print("actual H1 and underlying safe bush7 double-unary w gap",h.x.str(19),phys.x.str(19))
    for k,i in enumerate(free):print("paid-manifold direction",names[i],h0[k].str(17),
                                   "literal gap'",get(phys,k).str(17), "lowdet",get(g["guards"][3],k).str(12),"disc",get(disc,k).str(12))
    print("three actual remaining gates locally independent on",
          *[names[free[i]]for i in I],DD.str(18))
    print("largest real H1 direction",names[free[mx]],h0[mx].str(19))

if __name__=="__main__":run()
