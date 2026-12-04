"""The two characteristic-zero univariate pencils in the retained honest nodes."""
import sys
from pathlib import Path
from itertools import permutations
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-one-raw-later"))
from exactbase import *
from polynomial import P0
def aspoly(f):
    cc=[{} for _ in range(f.degrees()[0]+1)]
    for (i,j,k),v in f.terms():
        assert j==0;cc[i][k]=v
    return P0([K(fmpq_poly([r.get(i,0) for i in range(max(r)+1)])) if r else K(0) for r in cc])
def run(pi,verbose=False):
    clear();v=[roots[i] for i in pi];s=[1-c for c in v];a,b=v[:2];y,x=s[3:]
    full=[K(0),*roots,K(1)];F=monic(full[:-1]);G=[J(F,i) for i in v]
    def card(i,nd):
        f=monic(k for k in nd if k!=i);return [w/ev(f,i) for w in f]
    L=[card(i,full) for i in v];beta=[J(p,K(1)) for p in L]
    def bary(ii):
        return [1/prod([s[i]-s[j] for j in ii if i!=j],start=K(1)) if i in ii else K(0) for i in range(5)]
    Z=bary(range(1,5));u=bary(range(2,5));rho=Q(T)
    f6=[[J(p,i)-G[j]*J(p,a)/G[0] for p in L] for j,i in enumerate(v)]
    mat=[[sp(beta[j]*Z[i]*f6[j][i]/beta[i])-(T*sp(u[j]) if i==j else 0) for i in range(1,5)] for j in range(1,5)]
    W=bary(range(2,5));c=v[2]
    row7=[sp(beta[2]*W[i]*(J(L[i],c)-G[2]*(J(L[i],a)*(c-b)/(G[0]*(a-b))+J(L[i],b)*(c-a)/(G[1]*(b-a))))/beta[i]) for i in range(1,5)]
    tab=mat+[row7]
    def det(z):
        if len(z)==1:return z[0][0]
        out=ZERO
        for i,val in enumerate(z[0]):
            if val:out+=(-1)**i*rem(val*det([r[:i]+r[i+1:] for r in z[1:]]))
        return out
    f=[aspoly(det([r for j,r in enumerate(tab) if j!=i])) for i in range(5)]
    g0=reduce(lambda a,b:a.gcd(b),f)
    print('LATE',''.join(map(str,pi)),[x.degree() for x in f],g0.degree(),flush=True);assert g0.degree()==0
if __name__=='__main__':
    from itertools import permutations
    for p in orbits()[:int(sys.argv[1]) if len(sys.argv)>1 else 15]:run(p,True)
