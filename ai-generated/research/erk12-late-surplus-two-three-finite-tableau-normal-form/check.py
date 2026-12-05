#!/usr/bin/env python3
"""Clock transport on all inputs and original necessary inlet obstruction."""
import pathlib,importlib.util
import sympy as sp
from flint import nmod_poly
def paired():
    theta,T,b,B,x=sp.symbols('theta T b B x',nonzero=True)
    n=5;I=sp.eye(n);one=sp.ones(n,1);e=[I[:,j] for j in range(n)]
    f=(e[1]-e[0]).T;a=(e[3]-e[1]).T;u=e[1]+e[3];rho=T/theta;tau=-(T-theta)*b/((1-T)*B)
    S=I+(rho-1)*u*f+tau*e[4]*a
    Sinv=I+(1/rho-1)*u*f-tau*e[4]*a
    C=sp.diag(0,theta,x,theta,1);Cp=sp.diag(0,T,x,T,1)
    br=sp.Matrix([[1,-b,3,b,B]]);z=(T-theta)*e[3]+tau*(1-T)*e[4]
    D=(rho-1)*theta*u*f+z*a
    zero=lambda M:assertzero(M)
    for expr in [S*Sinv-I,S*one-one,S*C*one-Cp*one,Sinv*Cp*S-C-D,
            a*S-a,C*u-theta*u,(C+D)*u-T*u,a*C-theta*a,a*(C+D)-T*a,br*D,
            br*Sinv*Cp*S-br*C,br*Sinv*e[3]-sp.Matrix([[b*(1-theta)/(1-T)]]),
            br*Sinv*e[4]-sp.Matrix([[B]])]:zero(expr)
    v0,v2,v3,v4,w0,w2,w3,w4=sp.symbols('v0 v2 v3 v4 w0 w2 w3 w4')
    v=sp.Matrix([v0,v2,v3,v2,v4]);w=sp.Matrix([w0,w2,w3,w2,w4]);had=lambda l,r:l.multiply_elementwise(r)
    zero(Sinv*had(S*v,S*w)-had(v,w)-(rho-1)*(v2-v0)*(w2-w0)*u)
    ss=I+(rho-1)*e[1]*f;si=I+(1/rho-1)*e[1]*f
    zero(si*sp.diag(0,T,x,theta,1)*ss-C-(rho-1)*theta*e[1]*f)
    print('paired and singleton pullbacks; both invariant eigenlines; grade-ten product and grade-eleven output; protected penultimate: exact')
def assertzero(M):assert all(sp.factor(entry)==0 for entry in M),M
def old(n):
    path=pathlib.Path(__file__).resolve().parent.parent/('erk12-late-surplus-two-three-'+n)/'check.py'
    spec=importlib.util.spec_from_file_location('src_'+n.replace('-','_'),path);mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);return mod
def inlet():
    mod=old('z3-row-rank');dd=mod.original_polynomials();p=1009;c=lambda u:nmod_poly([0,1],p)[1]*u
    specs=lambda tag,n,vs:mod.specialize(dd[tag],n,vs,p)
    M=specs('M',1,[6,0,0,0]);assert not M(187) and M.derivative()(187)
    first=[specs(v,2,[6,187,0,0]) for v in ['fr','R3']];g=first[0].gcd(first[1])
    assert [v.degree() for v in first]==[5,10] and g.degree()==1 and not g(1004)
    second=[specs(v,3,[6,187,1004,0]) for v in ['A','Zq']];g=second[0].gcd(second[1])
    assert [v.degree() for v in second]==[2,3] and g.degree()==1 and not g(230)
    q=mod.scalar(p,*map(c,[6,187,1004,230]));assert q[:11]==[6,187,1004,230,113,258,555,834,687,163,118]
    print('simple point (6,187) mod 1009; geometric t,x unique with unit-leading original equations; both charge roots 258,555 with nonzero original readings')
    old('two-clock-pole-filter').generic()
if __name__=='__main__':paired();inlet()
