"""Exact weak-mean exclusion when both missing terminal labels come last."""
from math import isqrt, prod
from pathlib import Path
from runpy import run_path

assert __debug__
base=Path(__file__).resolve().parent
tab=run_path(str(base/"sdirk16-weak-mean-terminal.py"))
from witness import Ball, hull, peval

det,phi,narrow,dot,D=(tab[k] for k in ("det","phi","narrow","dot","D"))
m=tab["full_moments"]
zero,one=Ball.fromval(0),Ball.fromval(1)

def syl(p,q,d):
    assert len(p)==len(q)==d+1
    return det([[zero]*j+r+[zero]*(d-1-j) for r in (p,q) for j in range(d)])

def remove(poly,roots,d):
    assert len(poly)>=d+1 and all(c.contains0() for c in poly[d+1:])
    poly=poly[:d+1]
    for r in roots:
        out=[poly[-1]]
        for c in poly[-2:0:-1]:
            out.append(c+r*out[-1])
        assert (poly[0]+r*out[-1]).contains0()
        poly=out[::-1]
    return poly

def both_end(a,b,T,P,side,probe=None,trial=None):
    """side=0 means y=1,z=s, side=1 y=s,z=1; side=2 uses y=probe,z=s."""
    assert not (T-P).contains0()
    D2=hull([a,b])
    N=[dot(m[j:],D2) for j in range(7)]
    co=[D[1][j+1]-T*D[1][j]-T*D[0][j+1]+T*T*D[0][j] for j in range(4)]
    HH=[N[:4],N[1:5],co]
    H=[(-1)**j*det([r[:j]+r[j+1:] for r in HH]) for j in range(4)]
    Q=phi(T)
    Qu=[Q[-1]]
    for cc in Q[3:0:-1]:
        Qu.append(cc+P*Qu[-1])
    U=Qu[::-1]
    hp,ut=peval(H,P),peval(U,T)
    assert not hp.contains0() and not ut.contains0()
    zero,one=Ball.fromval(0),Ball.fromval(1)
    add=lambda p,q:[(p[j] if j<len(p) else zero)+(q[j] if j<len(q) else zero) for j in range(max(len(p),len(q)))]
    neg=lambda p:[-x for x in p]
    sub=lambda p,q:add(p,neg(q))
    scale=lambda p,c:[c*x for x in p]
    def mul(p,q):
        r=[zero]*(len(p)+len(q)-1)
        for i,x in enumerate(p):
            for j,u in enumerate(q): r[i+j]+=x*u
        return r
    def accum(ps):
        r=[zero]
        for p in ps:r=add(r,p)
        return r
    def ev(p,t):
        r=[p[-1]]
        for c in p[-2::-1]:r=add(mul(t,r),[c])
        return r
    sh=lambda p:add(neg(p),[zero]+[c/(j+1) for j,c in enumerate(p)])
    s=[zero,one]
    y,z=([one],s) if side==0 else (s,[one]) if side==1 else ([probe],s)
    zm=sub(z,y)
    def divlinear(f,lin):
        a,b=lin
        assert not b.contains0()
        v=[c for c in f]
        out=[zero]*(len(f)-1)
        for j in range(len(out)-1,-1,-1):
            out[j]=v.pop()/b
            v[j]-=a*out[j]
        assert v[0].contains0()
        return out

    dy,dz=ev(D2,y),ev(D2,z)
    # K=(X-y)D_2. Use coefficients in the polynomial variable s.
    sy=scale(mul(mul(y,y),ev([6*a*b,-2*(a+b),one],y)),-one/12)
    sz=sub(ev(sh([zero]+D2),z),mul(y,ev(sh(D2),z)))
    JT=sub([peval(sh([zero]+D2),T)],scale(y,peval(sh(D2),T)))
    JP=sub([peval(sh([zero]+D2),P)],scale(y,peval(sh(D2),P)))
    coeff=[mul(y,z),neg(add(y,z)),[one]]
    def lin_coeffs(V):
        # All components here are polynomials in s.
        A=[accum(mul(V[j],coeff[i-j]) for j in range(3) if 0<=i-j<3) for i in range(5)]
        my=sub(accum(scale(v,N[i+1]) for i,v in enumerate(V)),mul(z,accum(scale(v,N[i]) for i,v in enumerate(V))))
        mz=sub(accum(scale(v,N[i+1]) for i,v in enumerate(V)),mul(y,accum(scale(v,N[i]) for i,v in enumerate(V))))
        N0,N1,N2=[accum(scale(c,N[j+i]) for j,c in enumerate(A)) for i in range(3)]
        def gamma(W,c,val):
            n2,n3=dot(N[2:],W),dot(N[3:],W)
            # Full polynomial Bezout coefficient, includes N(A) off the scalar hyperplane.
            return scale(accum([
                scale(A[4],n3+c*n2),scale(A[3],n2),scale(N2,-W[3]),
                scale(N1,-W[2]-c*W[3]),scale(N0,-W[1]-c*W[2]-c*c*W[3]),
            ]),one/val)
        return N0,my,mz,gamma(H,P,hp),gamma(U,T,ut)
    Sf=[]; Bf=[]
    for j in range(3):
        V=[[zero]]*3; V[j]=[one]
        s0,ny,nz,gp,gt=lin_coeffs(V)
        Sf.append(s0)
        # K(y)=0 and Γ_K=0; retain both corrections Γ_JK.
        raw=sub(mul(mul(dy,nz),sz),mul(mul(dz,ny),sy))
        r=divlinear(raw,zm)
        r=accum([
            r,scale(mul(mul(mul(gp,JP),add(y,[-T])),add(z,[-T])),one/(P-T)),
            scale(mul(mul(mul(gt,JT),add(y,[-P])),add(z,[-P])),one/(T-P)),
        ])
        Bf.append(r)
    Bf=[divlinear(divlinear(p,[-a,one]),[-b,one]) for p in Bf]
    if side==2:
        Bf=[scale(p,one/peval(D2,y[0])) for p in Bf]
    V=[sub(mul(Sf[j],Bf[k]),mul(Sf[k],Bf[j])) for j,k in ((1,2),(2,0),(0,1))]
    if side in (0,2):
        # The degree-four term before removing D(s) is a cross of parallel rows.
        assert all(all(c.contains0() for c in v[2:]) for v in V)
        V=[v[:2] for v in V]
    if trial is not None:
        V=[[v] for v in trial]
    _,ny,nz,gp,gt=lin_coeffs(V)
    def gamma(x, pp,tt):
        return add(scale(mul(gp,add(x,[-T])),pp/(P-T)),
                   scale(mul(gt,add(x,[-P])),tt/(T-P)))
    B=accum([
        mul(mul(dy,nz),ev(sh(D2),z)),
        neg(mul(mul(dz,ny),ev(sh(D2),y))),
        neg(mul(dy,gamma(z,peval(sh(D2),P),peval(sh(D2),T)))),
        mul(dz,gamma(y,peval(sh(D2),P),peval(sh(D2),T))),
    ])
    def gate(j):
        K = [zero]*j+[one]
        gy=gamma(y,P**j,T**j)
        muy,muz=gamma(y,peval(sh(K),P),peval(sh(K),T)),gamma(z,peval(sh(K),P),peval(sh(K),T))
        return accum([
            mul(mul(mul(mul(dy,dy),ny),nz),ev(sh(K),z)),
            neg(mul(mul(mul(mul(dy,dz),ny),ny),ev(sh(K),y))),
            neg(mul(mul(B,ny),ev(K,y))),
            neg(mul(mul(mul(dy,dy),ny),muz)),
            mul(mul(mul(dy,dz),ny),muy),
            mul(B,gy),
        ])
    return gate(0),gate(1),V,Bf



seen=exceptional=0
minimum=Ball.unit
assert len(tab["terminal_old_fibers"])==12
for label,a,b,T in tab["terminal_old_fibers"]:
    if T is a:
        b=narrow(lambda v:peval(phi(T),v),b,115)
        P=b
    else:
        assert T is b
        P=a
    assert all(not (a-c).contains0() for c in (0,1,b))
    assert all(not (b-c).contains0() for c in (0,1))

    for side in (0,1):
        f,g,V,_=both_end(a,b,T,P,side)
        d=side+1
        assert all(len(v)==d+1 and not v[-1].contains0() for v in V)
        assert any(not syl(V[j],V[k],d).contains0() for j,k in ((0,1),(0,2),(1,2)))
        guards=[one,a,b]+([a,b] if side else [])
        deg=6+2*side
        res=syl(remove(f,guards,deg),remove(g,guards,deg),3)
        assert min(abs(res.lo),abs(res.hi))>=Ball.unit>>148 and not res.contains0()

    # Cross product is (2,1) in (y,z); interpolate its value at X=1.
    vals={}
    for j in (-1,0,1):
        V=both_end(a,b,T,P,2,Ball.fromval(j))[2]
        vals[j]=[sum(v[k] for v in V) for k in range(2)]
    C0,C1=[[c,(p-n)/2,(p+n)/2-c] for n,c,p in zip(vals[-1],vals[0],vals[1])]
    assert not syl(C0,C1,2).contains0()
    y=-2*one
    z=-peval(C0,y)/peval(C1,y)
    assert all(not (x-c).contains0() for x,cs in ((y,(1,a,b)),(z,(1,a,b,y))) for c in cs)
    f=both_end(a,b,T,P,2,y)[0]
    assert not peval(f,z).contains0()

    # The scalar equation could lose its coefficient and constant in w.
    N=[dot(m[j:],hull([a,b])) for j in range(5)]
    r=[N[j+1]-N[j] for j in range(4)]
    den=r[0]*r[2]-r[1]*r[1]
    s=(r[0]*r[3]-r[1]*r[2])/den
    p=(r[1]*r[3]-r[2]**2)/den
    delta=s*s-4*p
    assert delta.lo>0
    sq=Ball(isqrt(delta.lo*Ball.unit),isqrt(delta.hi*Ball.unit)+1)
    for y,z in (((s-sq)/2,(s+sq)/2),((s+sq)/2,(s-sq)/2)):
        assert all(not (x-c).contains0() for x in (y,z) for c in (1,a,b))
        Q=both_end(a,b,T,P,2,y)[3]
        assert not (peval(Q[1],z)-peval(Q[0],z)).contains0()

    def F_at(y,z,v):
        f,g,_,_=both_end(a,b,T,P,2,y,trial=v)
        return peval(f,z),peval(g,z)

    for y,z in (((s-sq)/2,(s+sq)/2),((s+sq)/2,(s-sq)/2)):
        Q=both_end(a,b,T,P,2,y)[3]
        f0,f1,f2=(peval(v,z) for v in Q)
        w=(f2-f1)/(f1-f0)
        G=F_at(y,z,[w,-(one+w),one])
        assert any(not e.contains0() for e in G),(seen,label,y,z,w)
        exceptional+=1

    def gate_pair(y):
        c1=peval(C1,y)
        if c1.contains0():return None
        z=-peval(C0,y)/c1
        if any((x-u).contains0() for x,us in ((y,(one,a,b)),(z,(one,a,b,y))) for u in us):return None
        e=peval([p,-s,one],y)
        if e.contains0():return None
        r0=r[2]-(y+z)*r[1]+y*z*r[0]
        r1=r[3]-(y+z)*r[2]+y*z*r[1]
        fs=F_at(y,z,[r1,-(r0+r1),r0])
        div=(z-y)*peval(hull([a,b]),y)**2*peval(hull([a,b]),z)
        norm=c1**3/(div*e**2)
        return [v*norm for v in fs]
    assert not C1[2].contains0()
    assert all(not (C0[2]+u*C1[2]).contains0() for u in (a,b))
    samples=[]
    for ui in (2,-2,3,-3,4,-4,5,-5,6,-6,7,-7,8,-8):
        vals=gate_pair(Ball.fromval(ui))
        if vals is None:continue
        samples.append((ui,vals))
        if len(samples)==5:break
    assert len(samples)==5
    def interp(j):
        coef=[zero]*4
        for x,val in samples[:4]:
            nodes=[t for t,_ in samples[:4] if t!=x]
            dd=prod(x-t for t in nodes)
            hh=hull([Ball.fromval(t) for t in nodes])
            for k,c in enumerate(hh):coef[k]+=val[j]*c/dd
        return coef
    f,g=interp(0),interp(1)
    assert all((peval(F,Ball.fromval(samples[-1][0]))-s).contains0() for F,s in zip((f,g),samples[-1][1])), (seen,label)
    result=syl(f,g,3)
    assert not result.contains0(),(seen,label)
    minimum=min(minimum,min(abs(result.lo),abs(result.hi)))
    seen+=1
assert (seen,exceptional)==(12,24)
assert minimum >= Ball.unit >> 235
print("Both missing labels last: 24 first-two, 24 exceptional and 12 ordinary exclusions.")
