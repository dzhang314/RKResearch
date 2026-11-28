#!/usr/bin/env python3
"""Independent quadratic residual fits with one axis, singular pure fit."""
from arithmetic_proportional_rank import *
from check_other_star_rank import certificate,proved

axis=-h-b0(r)/2
assert not (top(T,1)+2*axis*top(T,2))
assert not (top(R,1)+2*axis*top(R,2))
width=xi(r)-xi(s)
def base():
    original=phase_guards()
    assert original[-3:]==tuple(lift(ev(T,p).n) for p in (b,eA,eB))
    gu=original[:-3]+(lift(width.n),)
    A=row(top(F,1)+2*axis*top(F,2),gu)
    B=row(top(Y,1)+2*axis*top(Y,2),gu)
    return A,B,gu

def role_rows(role,gu):
    d,y,rd,ry=(eA,eB,gr[1],gr[2]) if role=='A2' else (eB,eA,gr[2],gr[1])
    fa,fd=ev(L3,a)/l4(a),ev(L3,d)/l4(d)
    f=interp((a,d),(fa,fd))
    D=mul([-a,Rat(1)],[-d,Rat(1)])
    N,RR=divide(add(L3,scal(mul(f,L4),-1)),D);assert not RR
    M=interp((b,y),(2*ev(N,b),ev(N,y)/ry))
    ld,ln=ev(N,zA),gf[1]*ev(M,zA)
    guards=list(gu)+[lift(j.n) for j in (l4(d),fa-fd,*(ev(N,z) for z in (zA,zB,b,y)),ln)]
    assert all(guards)
    graph=gf[2]*ev(M,zB)*ld-ln*ev(N,zB)
    tf,rf=ev(T,axis),ev(R,axis);ta,ra=top(T,2),top(R,2)
    ff,yy=ev(F,axis),ev(Y,axis);fp,yp=top(F,2),top(Y,2)
    det0=tf*ra-ta*rf
    assert det0 and strip(lift(det0.n),guards).is_constant()
    c0,c1=ff*ra-fp*rf,tf*fp-ta*ff
    d0,d1=yy*ra-yp*rf,tf*yp-ta*yy
    quad=c0*ln**2+(c1-d0)*ln*ld-d1*ld**2
    return [row(q,guards) for q in (graph,quad)],guards

if __name__=='__main__':
    so=Path(environ.get('RK_MP_LIB','/tmp/root-hh-flint-multipoint.so'))
    backend=fast_kernel(so) if so.is_file() else None
    A,B,gu=base();gh=[p for p in gu if not deg(p)[1]]
    assert (deg(A),deg(B))==((15,8),(8,15)) and A.gcd(B).is_constant()
    P=res(A,B,backend);assert hd(P).degree()==153
    H=hd(strip(P,gh));fs=H.factor()[1]
    assert H.degree()==145 and sorted((f.degree(),j) for f,j in fs)==[(3,1),(6,1),(136,1)]
    print('parallel-axis r support',H.degree(),[(f.degree(),j) for f,j in fs],flush=True)
    for role in ('A2','A3'):
        G,gs=role_rows(role,gu)
        print(' original scope',role,'graph and quadratic-scale shapes',list(map(deg,G)),flush=True)
        for f,j in fs:
            ans=certificate(f,[A,B,*G],gs)
            print(' r-field',role,f.degree(),j,ans,flush=True)
            assert ans[0] in proved
