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
    def det(z):
        if len(z)==1:return z[0][0]
        out=ZERO
        for i,val in enumerate(z[0]):
            if val:out+=(-1)**i*rem(val*det([r[:i]+r[i+1:] for r in z[1:]]))
        return out
    delta=det(mat);dp=aspoly(delta);assert dp.degree()==3;mod=rem(delta*sp(1/lead(delta)[1]))
    cof=[(-1)**i*det([r[:i]+r[i+1:] for r in mat[:3]]) for i in range(4)]
    print('cof',pi,[aspoly(f).gcd(dp).degree() for f in cof],flush=True)
    assert all(aspoly(f).gcd(dp).degree()==0 for f in cof)
    g=[Q(0)]+[Q(f)/Q(cof[3]) for f in cof]
    for cv in cof:en(cv)
    z=Q(M);ss=list(map(Q,s));zz=[s0-z for s0 in ss]
    for j in range(5):en(zz[j].n)
    Hd=g[3]*Q(y*y*(y/x-K(3)/2));He=-Q(x*x)/2
    def l(v):return (Hd*(Q(y)-z)*(v-Q(x))-He*(Q(x)-z)*(v-Q(y)))/Q(y-x)
    H=[l(ss[i])/zz[i] for i in range(5)]
    f7=[[J(p,i)-G[j]*(J(p,a)*(i-b)/(G[0]*(a-b))+J(p,b)*(i-a)/(G[1]*(b-a))) for p in L] for j,i in enumerate(v)]
    forms=[]
    for nn in [(2,3,4)]:
        W=bary(nn);Wout=[Q(0),Q(0)]
        for j in range(2,5):
            Wout.append(sum(g[i]*Q(beta[j]*W[i]*f7[j][i]/beta[i]) for i in range(1,5))/g[j])
        eq=sum(H[i]*Wout[i] for i in range(2,5))
        f=rem(sat(eq.n)%mod)
        forms.append(f)
    f=forms[0]
    cf=ctx.from_dict({(i,0,k):v for (i,j,k),v in f.terms() if j==1})
    c0=ctx.from_dict({(i,0,k):v for (i,j,k),v in f.terms() if j==0})
    assert f.degrees()[1]==1 and dp.gcd(aspoly(cf)).degree()==0
    assert not rem(rem(cf*sp(s[1])+c0)%mod)
    print('PASS',''.join(map(str,pi)),'cubic pencil; affine exterior equation forces the second fixed reflected clock',flush=True)
if __name__=='__main__':
    from itertools import permutations
    for p in orbits()[:int(sys.argv[1]) if len(sys.argv)>1 else 15]:run(p,True)
