#!/usr/bin/env python3
"""Original graph, rank-two scale, and trace over the regular affine h branch."""
from arithmetic_distinct_axis_core import *
from arithmetic_fast import tr,add,scal,mul,divide,m as trace_m
from arithmetic_high_h_line import by_h,normalized_line,project
from flint import fmpq_poly
from sys import argv
from time import monotonic
assert not (m-trace_m)

def true_rows(role):
    assert role in ('A2','A3')
    d,y,rd,ry=(Rsites[1],Rsites[2],rres[1],rres[2]) if role=='A2' else (Rsites[2],Rsites[1],rres[2],rres[1])
    l3=[Z,-3*m*m/5,Z,Rat(1)]
    fa,fd=ev(l3,a)/ell(a),ev(l3,d)/ell(d)
    f=interp((a,d),(fa,fd));N,rem=divide(add(l3,scal(mul(f,Lf),-1)),D:=mul([-a,Rat(1)],[-d,Rat(1)]))
    assert not rem
    x,z=Fsites[1:];M=interp((b,y),(2*ev(N,b),ev(N,y)/ry));ln,ld=fres[1]*ev(M,x),ev(N,x)
    t1,t2=top(T,1),top(T,2);r1,r2=top(R,1),top(R,2)
    f1,f2=top(P,1),top(P,2);q1,q2=top(Q,1),top(Q,2)
    a0,b0= f1*r2-f2*r1,t1*f2-t2*f1
    c0,d0= q1*r2-q2*r1,t1*q2-t2*q1
    j0=ln*a0-ld*c0
    raw={ 'graph':fres[2]*ev(M,z)*ld-ln*ev(N,z),
       'scale':a0*ln**2+(b0-c0)*ln*ld-d0*ld**2,
       'trace':piv*(ln*tr(mul(f,P),P)+ld*tr(mul(D,M),[]))-j0*tr(mul(f,T),T) }
    guards=gu+tuple(x.n for x in (ell(d),fa-fd,*(ev(N,c) for c in (x,z,b,y)),ln,j0,
        j0+4*ln*piv*ell(a),j0*ln*rd**2+piv*ld**2*ell(d)))
    assert all(guards)
    def normalize(F):
        assert F and strip(F.d,guards).is_constant()
        return strip(F.n,guards)
    return {k:normalize(F) for k,F in raw.items()}

def sign_pair(F):
    G=swap(F);H,R,S=C.gens()
    minus,rem=divmod(F-G,R-S);assert not rem
    E=symmetric(F+G)/2 if F+G else C0.constant(0)
    O=symmetric(minus)/2 if minus else C0.constant(0)
    x=E.compose(H,R+S,R*S,ctx=C)+(R-S)*O.compose(H,R+S,R*S,ctx=C)
    assert x==F
    return E,O

def pseudo_pair(E,O,U):
    """Degree<=5 paired pseudo reduction, same multiplier on the two signs."""
    P=by_h(U);k=len(P)-1
    n=max(deg(E)[0],deg(O)[0])
    pad=lambda f:by_h(f)+[C0.constant(0)]*(n-deg(f)[0])
    E0,O0=pad(E),pad(O)
    for r in range(n,k-1,-1):
        def step(Q):
            a=Q[-1];Q=Q[:-1]
            return [x*P[-1]-a*P[j-r+k] if j>=r-k else x*P[-1] for j,x in enumerate(Q)]
        E0,O0=step(E0),step(O0)
    return E0,O0,max(0,n-k+1)

def value(L,p,q,h):
    return sum((F(0,p,q)*h**i for i,F in enumerate(L)),0)
def check_pair(E,O,PS,U,points):
    c=by_h(U);guess=0
    for p,q in points:
        P=fmpq_poly([f(0,p,q) for f in c])
        if P.degree()!=6:continue
        A,B,t=PS
        for F,G in ((E,A),(O,B)):
            f=fmpq_poly([g(0,p,q) for g in by_h(F)])
            g=fmpq_poly([a(0,p,q) for a in G])
            assert (f*P.leading_coefficient()**t)%P==g
        guess+=1
    assert guess
if __name__=='__main__':
    U,V=fold();_,_,I,gs,W=project()
    A,B=normalized_line(U,V,W)
    points=((5,6),(7,10),(-4,3));samples=[(p,q) for p,q in points if B(0,p,q)]
    assert samples
    for role in ('A2','A3'):
        rows=true_rows(role)
        for tag,F in rows.items():
            E,O=sign_pair(F);n=max(deg(E)[0],deg(O)[0])
            for p,q in samples:
                # Both ordered roots are explicitly tested at each split rational base fixture.
                r,s={(5,6):(2,3),(7,10):(2,5),(-4,3):(-1,-3)}[p,q]
                hh=-A(0,p,q)/B(0,p,q)
                for r0,s0 in ((r,s),(s,r)):
                    raw=F(hh,r0,s0)
                    f=value(by_h(E),p,q,hh)+(r0-s0)*value(by_h(O),p,q,hh)
                    assert f==raw
            print('role',role,'original row',tag,deg(F),'even/odd',deg(E),deg(O),
                  'true homogeneous affine-line exponent',n,flush=True)
            if tag=='graph' or 'all' in argv[1:]:
                for letter,T0 in (('U',U),('V',V)):
                    tb=monotonic();PS=pseudo_pair(E,O,T0)
                    check_pair(E,O,PS,T0,points)
                    print('  rank-safe',letter,'pseudo h-degrees',[len(v)-1 for v in PS[:2]],
                          'same multiplier exponent',PS[2],'elapsed',monotonic()-tb,flush=True)
    print('Necessary regular rows verified; no point exclusion asserted.',flush=True)
