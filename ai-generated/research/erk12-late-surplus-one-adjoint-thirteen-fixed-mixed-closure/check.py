"""Double algebraic place certificate: remove only exact collision factors, then test original row gates."""
import itertools,runpy
from collections import Counter
from functools import reduce
from math import prod
from pathlib import Path
from flint import fmpz_mod_poly_ctx,fq_default_ctx,fq_default_poly_ctx
from sympy.polys.rings import ring
up=runpy.run_path(str(Path(__file__).resolve().parent.parent/'erk12-late-surplus-one-adjoint-thirteen-six-dirty-grid/check.py'))
s=up['s'];p=s['p'];K=s['K'];R=s['R'];v=s['X'];U,e=ring('e',R.to_domain())
F=fmpz_mod_poly_ctx(p)
def data(t,u):
    tau=1-u*s['half'];co=s['fit'](t,R(0),v);H=sum(f*tau**i*s['rat'](1,i+2) for i,f in enumerate(co))
    assert H.degree()==s['red'](H).degree()==2
    E=H.monic();l=s['red'](E);assert l.degree()==2 and l.gcd(l.derivative()).degree()==0
    labs=[*s['gauss'](t),R(0),v]; ee=[*[U.ground_new(x) for x in labs],e]
    coeff=[U.ground_new(f) for f in co]; amp=[(coeff[2]*x+coeff[1])*x+coeff[0] for x in ee]
    return tau,co,E,l,labs,ee,amp
def places(poly):
    for f,n in poly.factor()[1]:
        assert n==1
        yield fq_default_ctx(modulus=F([int(c) for c in f]),var='v')
def exact_div(f,k,E):
    # f has ascending coefficients in K[v]/(E), k has no e dependence; monic synthetic division
    y=[f[-1]]
    for a in reversed(f[1:-1]):y.append((a+k*y[-1])%E)
    return y[::-1],(f[0]+k*y[-1])%E
def spec(co,L):
    q=s['red'](co)
    return reduce(lambda x,c:x*L.gen()+L(int(c)),reversed(q.coeffs()),L.zero())
def main():
    n=Counter()
    for t,u in itertools.product(s['roots'],repeat=2):
        tau,co,E,g,labs,ee,amp=data(t,u)
        local=[]
        for L in places(g):
            A=fq_default_poly_ctx(L); C=lambda y:A([spec(y,L)])
            l=[*map(C,labs),A.gen()];z=list(map(C,co));m=[(z[2]*x+z[1])*x+z[0] for x in l]
            I=[x*x*(z[0]*pow(2,-1,p)+z[1]*x*pow(3,-1,p)+z[2]*x*x*pow(4,-1,p)) for x in l]
            assert all(m);local.append((L,A,l,m,I,C(tau)));n['places']+=1
        for J in itertools.permutations(range(6),3):
            if 5 not in J or not ee[J[0]]:continue
            f=s['inlet'](*[ee[j] for j in J],*[amp[j] for j in J])
            raw=3 if J[-1]==5 else 5; cropped=1 if J[-1]==5 else 2
            assert f.degree()==raw
            h=[f.get((i,),R.zero)%E for i in range(raw+1)]
            for k in labs:
                while len(h)>1:
                    y,r=exact_div(h,k,E)
                    if r:break
                    h=y;n['removed']+=1
            assert len(h)-1==cropped
            for L,A,xx,dd,I,T in local:
                x=[xx[j] for j in J];d=[dd[j] for j in J];Q=A([spec(y,L) for y in h])
                assert Q.degree()==cropped
                # With only three distinct dirty predecessors the first clean clock is tau.
                a,b,c=[sum(x[i]**k*d[(i+1)%3]*d[(i+2)%3]*(x[(i+2)%3]-x[(i+1)%3]) for i in range(3)) for k in (1,2,3)]
                assert Q.gcd(3*b-2*T*a).gcd(9*b*b-8*a*c).degree()==0;n['first']+=1
                for j in set(range(6))-set(J):
                    B=[*J,j]
                    H=sum((-1)**k*I[ii]*prod(dd[jj] for jj in B if jj!=ii)*
                          s['vdm']([xx[jj] for jj in B if jj!=ii]) for k,ii in enumerate(B))
                    assert Q.gcd(H).degree()==0;n['fourth']+=1
            n['inlets']+=1
    assert n==dict(places=37,inlets=1300,removed=3500,first=1924,fourth=5772),n
    print('25 quadratic pencils; all 37 reduced residue factors accounted for and squarefree.')
    print('1,300 original inlets; 3,500 linear collision divisions exact in characteristic zero.')
    print('Degrees at all places: 2 when sixth dirty clock is first/second, 1 when third.')
    print('Every one of 1,924 first-clean and 5,772 fourth-dirty gcds is one.')
if __name__=='__main__':main()
