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
def run(pi,no_raw):
    clear();v=[roots[i] for i in pi];s=[1-c for c in v];a,b=v[:2];y,x=s[3:]
    full=[K(0),*roots,K(1)];F=monic(full[:-1]);G=[J(F,i) for i in v]
    def card(i,nd):
        f=monic(k for k in nd if k!=i);return [w/ev(f,i) for w in f]
    L=[card(i,full) for i in v];beta=[J(p,K(1)) for p in L]
    def bary(ii):
        return [1/prod([s[i]-s[j] for j in ii if i!=j],start=K(1)) if i in ii else K(0) for i in range(5)]
    Z=bary(range(5) if no_raw else range(1,5));u=bary(range(1,5) if no_raw else range(2,5))
    f6=[[J(p,i)-G[j]*J(p,a)/G[0] for p in L] for j,i in enumerate(v)]
    f7=[[J(p,i)-G[j]*(J(p,a)*(i-b)/(G[0]*(a-b))+J(p,b)*(i-a)/(G[1]*(b-a))) for p in L] for j,i in enumerate(v)]
    mat=[[sp(beta[j]*Z[i]*f6[j][i]/beta[i])-(T*sp(u[j]) if i==j else 0) for i in range(5)] for j in range(1,5)]
    def det(z):
        if len(z)==1:return z[0][0]
        out=ZERO
        for i,val in enumerate(z[0]):
            if val:out+=(-1)**i*rem(val*det([r[:i]+r[i+1:] for r in z[1:]]))
        return out
    if not no_raw:
        gd=1/(y*y*(y/x-K(3)/2));ge=-2/(x*x);rr=gd/ge
        tab=[[r[1],r[2],rem(sp(rr)*r[3]+r[4])] for r in mat]
        fs=[aspoly(det([r for j,r in enumerate(tab) if j!=i])) for i in range(4)]
        g0=reduce(lambda a,b:a.gcd(b),fs)
        print('LATE',''.join(map(str,pi)),[u.degree() for u in fs],g0.degree(),flush=True)
        assert g0.degree()==0
        return
    ds=[(-1)**i*det([r[:i]+r[i+1:] for r in mat]) for i in range(5)]
    gcd0=reduce(lambda a,b:a.gcd(b),[aspoly(f) for f in ds])
    print('pencil',pi,gcd0.degree(),[aspoly(f).degree() for f in ds],flush=True)
    assert gcd0.degree()==0
    g4=Q(-2/(x*x));g=[g4*Q(f)/Q(ds[4]) for f in ds]
    for d in ds:en(d)
    tau=(g[3]*Q(y*y*(y/x-K(3)/2))-1)/Q(y-x)
    hs=[Q(1)+tau*Q(v-x) for v in s]
    sel=bary(range(1,5))
    W=[Q(0),Q(0)]
    for j in range(2,5):
        raw=sum(g[i]*Q(beta[j]*sel[i]*f7[j][i]/beta[i]) for i in range(5))
        W.append(raw/g[j])
    gd=aspoly(sat(sum(h*w for h,w in zip(hs,W)).n))
    assert gd.degree()==6
    # The physical p,z ordering of two Q-roles is NOT a Galois orbit reduction of those roles.
    # Test each ordered choice of Q roles not both occupying final two scores.
    for i,j in permutations(range(5),2):
        if {i,j}=={3,4}:continue
        pp=v[i];other=v[j];D0=monic([K(0),K(0),pp,pp]);P=monic([v[k] for k in range(5) if k not in (i,j)])
        cf1=J(D0,pp)*ev(P,pp)*beta[i];cf2=J(D0,other)*ev(P,other)*beta[j]
        co=(hs[i]*Q(cf1)/g[i]+hs[j]*Q(cf2)/g[j])
        eq=aspoly(sat(co.n));sg=gd.gcd(eq)
        assert sg.degree()==0
        print('PASS',''.join(map(str,pi)),i,j,'sextic and degree',eq.degree(),'unit gcd',flush=True)
if __name__=='__main__':
    for p in orbits()[:int(sys.argv[1]) if len(sys.argv)>1 else 15]:
        run(p,True);run(p,False)
