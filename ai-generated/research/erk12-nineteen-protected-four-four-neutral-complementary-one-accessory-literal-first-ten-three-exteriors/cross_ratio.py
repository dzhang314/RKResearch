"""Two-exterior calibrated four-node pencil and cross-ratio obstruction."""
import sys
from pathlib import Path
from functools import reduce
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-complete"))
from certificate import K,roots,monic,J,ev,orbits,sp,rem,T,M,ZERO,ONE,lead,DT,det,norm,P0

def scalar_det(ar):
    if len(ar)==1:return ar[0][0]
    return sum((-1)**i*c*scalar_det([r[:i]+r[i+1:] for r in ar[1:]])
               for i,c in enumerate(ar[0]))

def run(pi):
    a,*r=[roots[k] for k in pi];s=[1-j for j in r];n=[K(0),*roots]
    f=monic(n);G=lambda v:J(f,v)
    def column(k):
        p=monic(q for q in n if q!=k)
        return [(J(p,x)-G(x)*J(p,a)/G(a))/ev(p,k) for x in r]
    H=[column(k) for k in r];ka=column(a)
    assert scalar_det(H)
    ah=[[(-1)**(i+j)*scalar_det([v[:i]+v[i+1:] for l,v in enumerate(H) if l!=j])
         for j in range(4)] for i in range(4)]
    def cr(mu):
        th=[sum((rem(sp(t)*v) for t,v in zip(row,mu)),ZERO) for row in ah]
        dd=lambda i,j:rem(th[i]*mu[j]-th[j]*mu[i])
        return rem(sp((s[0]-s[2])*(s[1]-s[3]))*rem(dd(0,1)*dd(2,3))
                  -sp((s[0]-s[1])*(s[2]-s[3]))*rem(dd(0,2)*dd(1,3)))
    def build(z0):
        return [[sp(H[j][i])-(M*sp(s[j])+z0 if i==j else ZERO)
                 for i in range(4)] for j in range(4)]
    def cof(mat):
        return [(-1)**i*det([row[:i]+row[i+1:] for row in mat[:3]]) for i in range(4)]
    # T is intercept, M is slope. D is monic in T.
    mat=build(T);d=det(mat);d=rem(d*sp(1/lead(d)[1]));assert DT(d)[-1]==ONE
    tab=mat+[[sp(v) for v in ka]]
    gs=[norm(d,det([row for i,row in enumerate(tab) if i!=j])) for j in range(4)]
    assert all(g.degree()==9 for g in gs)
    g=reduce(lambda u,v:u.gcd(v),gs);assert g.degree()==6
    assert g.gcd(norm(d,cr(cof(mat)))).degree()==0
    # If a first, zero-input h-peer was also present, the independent h-selector
    # fixes the intercept to -M*s_h instead.  Keep only M.
    from certificate import tout
    tab=build(-M*sp(s[0]));d=tout(det(tab));assert d.degree()==3
    assert d.gcd(tout(cr(cof(tab)))).degree()==0
    print('PASS',''.join(map(str,pi)),'sextic 6->0; h-peer cubic 3->0')

if __name__=='__main__':
    for pi in orbits():run(pi)
