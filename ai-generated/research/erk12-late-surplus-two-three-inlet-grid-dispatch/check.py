#!/usr/bin/env python3
"""Original-row commutator, endpoint dispatch, and an independent finite-place moment test."""
from math import factorial
import sympy as sp
import flint

def formal():
    x,y,k,h,l,m,a,b,c = sp.symbols('x y k h l m a b c')
    T=sp.Matrix([[0,0,0],[h,0,0],[l,m,0]])
    C=sp.diag(x,y,k)
    R=T*T+T*C-C*T
    assert sp.expand((R*sp.Matrix([a,b,c]))[1]-(x-y)*h*a)==0
    assert sp.expand((R*sp.Matrix([0,b,c]))[2]-(y-k)*m*b)==0
    A,B,S=sp.symbols('A B S',nonzero=True);V=sp.symbols('V')
    # Vieta works without choosing a sign, and a repeated candidate must be rejected.
    u=sp.Poly(A*V**2+B*V-A*S**2-B*S,V)
    assert sp.rem(u.as_expr(),V-S,V)==0
    assert sp.expand(u.as_expr()-A*(V-S)*(V+S+B/A))==0
    assert sp.factor(u.discriminant())==(2*A*S+B)**2
    d1,d2,d3=sp.symbols('d1:4')
    v=sp.Matrix([[1,3*d,8*d*d] for d in [d1,d2,d3]])
    assert sp.factor(v.det()-24*(d2-d1)*(d3-d1)*(d3-d2))==0
    print('strict three-stage commutator on both genuine input supports; Vieta including multiplicity; three moment directions independent')

def generic():
    # This is a reduction of the pinned original inlet, not a numerical RK tableau.
    p=1009;X=flint.nmod_poly([0,1],p);c=lambda u:X[1]*u
    J=lambda f:flint.nmod_poly([0]+[int(a/(c(j+1))) for j,a in enumerate(f)],p)
    moment=lambda f,j:sum((a*c(factorial(i)*factorial(j)*pow(factorial(i+j+1),-1,p)%p) for i,a in enumerate(f)),c(0))
    t,z,r,x=map(c,[1004,6,187,230])
    D5=lambda v:132*v**5-330*v**4+300*v**3-120*v**2+20*v-1
    Pz=3*z*z-15*z+20;l0=D5(2*t);lm=(8*D5(z*t)/(z*z*Pz)-l0)/(z-2)
    wd=3*(l0+(X-2)*lm);wn=-2*X*D5(t*X)
    K=X*(X-2)*(X-z);Er=(X-1)*K;E=(X-r)*Er;Br=J(Er)
    S5=-(X*(z-2)**2+z*z-7*z+12)*c(1/Pz);D=S5+(3+z+r)/5
    Bs=J(X*Er)+(5*S5+3+z)*Br
    M=wn-5*Br*wd;mr,mx=M(r)/wd(r),M(x)/wd(x)
    assert D(r)*D(x)*mr*E(x)*wd(r)*wd(x)!=0
    cs=K(r)**2/(2*mr);V=r+r*(r-1)*(2*z+1-3*r-5*cs);tau=V*(r-2)*(r-z)/mr
    P=-K*K.derivative()-5*cs*Er;delta=(P(x)-tau*(mx-5*E(x)))/E(x)
    phi=cs-(X-r)*tau-delta*D
    U,rem=divmod(phi*M-(K*K*c(1)/2+delta*Bs)*wd,K*(X-r)*(X-x))
    assert not rem and sorted(int(a) for a,n in U.roots())==[258,555] and U.degree()==2
    pf=P+5*tau*Br+(5*tau-delta)*E
    assert pf(0)==0 and pf(2)==tau*(-c(4)/3)!=0
    H=J(pf);assert H[0]==0 and H[1]==0 and H!=0
    S=flint.nmod_poly([int(q/(t**i)) for i,q in enumerate(H)],p)
    a,b,e,f=[moment(S,j) for j in range(2,6)]
    res=[9*a*e-8*b*b, 6*a*f-5*b*e, 16*b*f-15*e*e]
    print('original 1009-place: stage-11 roots 258,555; explicit primitive moments', [int(v) for v in (a,b,e,f)], 'Hermite residuals', [int(v) for v in res])
    assert [int(q) for q in (a,b,e,f)]==[364,396,847,490] and [int(q) for q in res]==[690,518,806]
    # Verify the alternative tap-zero would contradict the original tenth equations here.
    # At these values both available roots of A2 and Zq must be actual roots.
    from pathlib import Path
    import importlib.util
    src=Path(__file__).resolve().parent.parent/'erk12-late-surplus-two-three-no-early-clean-terminal'/'check.py'
    spm=importlib.util.spec_from_file_location('original_early',src);orig=importlib.util.module_from_spec(spm);spm.loader.exec_module(orig)
    dat=orig.original(False)
    def xs(d):
        aa=[0]*(1+max(k[3] for k in d))
        for (i,j,k,e),v in d.items():
            aa[e]=(aa[e]+int(v)*pow(6,i,p)*pow(187,j,p)*pow(1004,k,p))%p
        return flint.nmod_poly(aa,p)
    a,zq=[xs(dat[name]) for name in ['A','Zq']]
    assert a.degree()==2 and zq.degree()==3 and a.gcd(zq)==X-230
    print('original same-donor tenth equations have gcd X-230; the zero-tap alternative also fails at this place')

if __name__=='__main__':formal();generic()
