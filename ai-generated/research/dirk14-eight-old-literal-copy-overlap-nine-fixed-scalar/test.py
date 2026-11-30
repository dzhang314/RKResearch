"""Two necessary exact scale polynomials for the fixed ninth head."""
from pathlib import Path
import importlib.util
from itertools import permutations
from math import prod
from flint import arb as B, arb_poly as P, arb_mat, ctx

D=Path(__file__).resolve().parent.parent/"dirk14-eight-old-literal-copy-overlap-nine"
spec=importlib.util.spec_from_file_location("shared_copy_ninth",D/"replay.py")
m=importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
ctx.dps=250
S=P([0,1])
N=range(6)
Signs=[((-1)**sum(p[i]>p[j] for i in N for j in range(i+1,6)),p)
       for p in permutations(N)]
def deter(A):
    return sum((s*prod(A[i][p[i]] for i in N) for s,p in Signs),P([0]))
def nz(x):
    assert 0 not in x,x
    return x
def moment2(ys,hs,mu):
    y,h=ys[2:],hs[2:]
    assert len(y)==7
    w=[-v*nz(1+mu*v)/(nz(h[i])*prod(nz(v-w) for j,w in enumerate(y) if j!=i))
       for i,v in enumerate(y)]
    moment=[sum(b*x**j for b,x in zip(w,y)) for j in range(7)]
    G=lambda j:P([B(1)/(j+3)-B(1)/(j+4),-B(1)/(j+2)+B(1)/(j+3)])
    ff=[]
    for j in (5,6):
        ff.append(deter([[G(i+k) for k in range(5)]+[S**i*moment[i]]
                         for i in [0,1,2,3,4,j]]))
    return ff,moment
def resultant(f,g):
    df,dg=f.degree(),g.degree()
    assert (df,dg)==(10,11)
    a,b=list(f.coeffs())[::-1],list(g.coeffs())[::-1]
    a=[u/nz(a[0]) for u in a]
    b=[u/nz(b[0]) for u in b]
    r=[]
    for row,k in [(a,dg),(b,df)]:
        for i in range(k):
            r.append([B(0)]*i+row+[B(0)]*(k-i-1))
    return arb_mat(r).det()
if __name__=="__main__":
    y,h,_,u,_=m.ninth(digits=120)
    (f,g),mom=moment2(y,h,u)
    r=resultant(f,g)
    print("Scalar scale polynomial degrees",f.degree(),g.degree(),
          "leading normalized contact moments",mom[5].str(14),mom[6].str(14))
    print("Normalized Sylvester determinant",r.str(20))
    nz(r)
