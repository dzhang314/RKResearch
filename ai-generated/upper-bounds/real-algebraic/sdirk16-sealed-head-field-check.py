#!/usr/bin/env python3
"""Validate a finite-free algebra for the literal sealed SDIRK head."""
assert __debug__
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
from itertools import permutations
from math import prod
from sympy import Poly, symbols

def head_cubic():
    from sympy import Poly, QQ, Rational, cancel, gcd, integrate, invert, symbols
    sealed=run_path(str(Path(__file__).resolve().with_name("sdirk16-triple-port.py")))
    sealed["triple"].setup()
    d0,v0,w0,_,G,_,_=sealed["replay_root"](sealed["packet"]/"root.json")
    assert not (49*v0**3-201*v0**2+122*v0-14).contains0()
    assert not (51*d0-95).contains0()
    assert not (w0-v0).contains0()
    assert not G.contains0()

    d,v,w,x=symbols("d v w X")
    a=Rational(3,5);b=2*a-1
    _,g,_,h,_,_=sealed["family"].front(a,d)
    Hh=sum(c*x**j for j,c in enumerate(h))
    assert Hh==147*x*x/106-54*x/53+Rational(7,53)
    Qh=(x-1)*(x-a)*(x-b)
    mu=lambda F,x0:(integrate(F,x)-F).subs(x,x0)
    lam=cancel((g[-1]-Hh.subs(x,d))/Qh.subs(x,d))
    assert lam==-2450/(53*(51*d-95))
    dv=cancel(mu(x*Hh,v)/mu(Hh,v))
    V=49*v**4-464*v**3+1048*v*v-544*v+56
    # The full rational numerator is the checked nonzero cubic times V.
    VN,VD=cancel(mu(Hh,v)+lam.subs(d,dv)*mu(Qh,v)).as_numer_denom()
    assert VN==(49*v**3-201*v*v+122*v-14)*V or Poly(VN-(49*v**3-201*v*v+122*v-14)*V,v).is_zero
    assert gcd(V,dv.as_numer_denom()[1],v)==1
    assert gcd(V,cancel(51*dv-95).as_numer_denom()[0],v)==1
    assert gcd(V,VD,v)==1

    V2=(Hh+lam*Qh)/lam
    V1=x*Hh+lam*d*Qh-(Poly(Hh,x).nth(2)+lam*d)*V2
    WN,WD=cancel(mu(V2.subs(x,v)*V1-V1.subs(x,v)*V2,w).subs(d,dv)).as_numer_denom()
    assert gcd(V,WD,v)==1
    mod=Poly(V,v,domain=QQ)
    red=lambda c:Poly(c,v,domain=QQ).rem(mod).as_expr()
    W=Poly(WN,w)
    assert W.degree()==4
    ilc=invert(red(W.nth(4)),V,v)
    cc=[red(W.nth(j)*ilc)for j in range(5)]
    cubic=[0,0,0,1]
    for j in reversed(range(3)):
        cubic[j]=red(cc[j+1]+v*cubic[j+1])
    assert cc[0]==red(-v*cubic[0]) # division by the forbidden w=v copy
    assert gcd(V,cubic[0],v)==1
    return tuple(tuple(Q(Poly(c,v).nth(j))for j in range(4))for c in cubic[:3])


x=symbols("X")
PV=[56,-544,1048,-464,49] # ascending
SCALAR_PLACE=(1019,(600,933,873,734))
WC=head_cubic()

def data(p,v,w,z):
    def rat(c):
        c=Q(c)
        return c.numerator*pow(c.denominator,-1,p)%p
    def poly(c):
        return Poly.from_list(c[::-1],x,modulus=p)
    WP=poly([sum(rat(c)*pow(v,j,p)for j,c in enumerate(f))%p for f in WC]+[1])
    ZP=poly([-v*w,v*w+3*(v+w),-v-w-5,1])
    P=poly([-v,1])*poly([-w,1])*poly([-z,1])
    J=[poly([0])for j in range(5)]
    for j in range(5):
        J[j]=sum((P.nth(k)*(poly([0]*k+[rat(Q(1,j+k+1))])
                           -poly([0]*(k+1)+[rat(Q(1,(j+k+1)*(j+k+2)))]))
                  for k in range(4)),poly([0]))
    H=sum(((-1)**sum(a[i]>a[j]for i in range(3)for j in range(i+1,3))
           *J[2-a[0]]*J[3-a[1]]*J[4-a[2]] for a in permutations(range(3))),poly([0]))
    assert H.degree()==12 and int(H.LC())%p==rat(Q(1,177811200))
    assert int(H.nth(0))%p==rat(-Q(P.nth(0)**3,2160))
    return (poly(PV),WP,ZP,H)

def simple(F,t):
    assert F.eval(t)==0 and F.diff().eval(t)!=0

def irreducible(F):
    p=F.get_modulus(); n=F.degree(); X=Poly(x,x,modulus=p)
    # Frobenius order plus proper prime-divisor checks, with monic reductions.
    def power(S,k):
        A=Poly(1,x,modulus=p)
        while k:
            if k&1:A=(A*S).rem(F)
            S=(S*S).rem(F);k>>=1
        return A
    assert power(X,p**n)==X.rem(F)
    for k in (2,3):
        if n%k==0:
            assert (power(X,p**(n//k))-X).gcd(F).degree()==0

def _scalar_moment_rows(v,w,z,h,p):
    def mul(A,B):
        y=[0]*(len(A)+len(B)-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B):y[i+j]=(y[i+j]+a*b)%p
        return y
    P=mul(mul([v-h,h],[w-h,h]),[z-h,h])
    m=[sum(c*pow(i+j+1,-1,p)for i,c in enumerate(P))*pow(h,j-3,p)%p for j in range(7)]
    A=[m[j:j+5]for j in range(3)]+[
        [m[i+j+1]*pow(j+1,-1,p)%p for j in range(5)]for i in range(2)]
    return m,A

def _det5(A,p):
    return sum((-1)**sum(a[i]>a[j]for i in range(5)for j in range(i+1,5))
               *prod(A[i][a[i]]for i in range(5))
               for a in permutations(range(5)))%p

def scalar_moment_det(v,w,z,h,p):
    _,A=_scalar_moment_rows(v,w,z,h,p)
    return _det5(A,p)

def scalar_moment_model(v,w,z,h,p):
    """Protected moments and the three coefficient lists of R0+T R1+T^2 R2."""
    m,A=_scalar_moment_rows(v,w,z,h,p)
    det=_det5(A,p)
    inv=pow(det,-1,p)
    targets=((1,0,0,1,0),(0,1,0,0,1),(0,0,1,0,0))
    basis=[[_det5([[B[i] if k==j else A[i][k] for k in range(5)]
                   for i in range(5)],p)*inv%p for j in range(5)]
           for B in targets]
    return m,basis,det

def main():
    cases=((17,(),0),(19,(3,),1),(29,(1,7),2),(103,(43,60,49),3))
    for p,roots,stage in cases:
        F=data(p,*(roots+(0,)*(3-len(roots))))
        for P,t in zip(F,roots): simple(P,t)
        irreducible(F[stage])
    p,roots=SCALAR_PLACE
    Fs=data(p,*roots[:3])
    residual=[]
    for P,t in zip(Fs,roots):
        simple(P,t)
        residual.append(int(P.diff().eval(t))%p)
    assert residual==[707,308,360,190]
    D=scalar_moment_det(*roots,p)
    assert D
    print("Degree-432 field: irreducibility witnesses 17/19/29/103; simple scalar 1019 branch, model determinant",D)

if __name__=="__main__":
    main()
