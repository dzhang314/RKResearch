"""Mixed terminal clocks in the weak-mean, two-old-zero SDIRK10 chart."""
from math import prod
from pathlib import Path
from runpy import run_path

assert __debug__
tab=run_path(str(Path(__file__).with_name("sdirk16-weak-mean-terminal.py")))
from witness import Ball,hull,peval

m,D,narrow,phi,penul,dot,det=(tab[k] for k in ("full_moments","D","narrow","phi","penul","dot","det"))
zero,one=Ball.fromval(0),Ball.fromval(1)
M=lambda Q:dot(m,Q)
mu=lambda K,x:peval([zero]+[v/(j+1) for j,v in enumerate(K)],x)-peval(K,x)

def refine(f,x,steps):
    # Every successful signed bisection keeps the already isolated root.
    for bits in steps:
        try:
            x=narrow(f,x,bits)
        except AssertionError:
            break
    return x

def mixed_cases():
    assert len(tab["terminal_old_fresh_penul_fibers"])==22
    for label,a,b,T,P in tab["terminal_old_fresh_penul_fibers"]:
        if T is a:
            b=narrow(lambda v:peval(phi(T),v),b,110)
        else:
            assert T is b
        P=narrow(lambda v:penul(a,b,T,v),P,92)
        yield (label,a,b,T,P,True)
    assert len(tab["terminal_fresh_fibers"])==10
    for label,a,b,T in tab["terminal_fresh_fibers"]:
        T=refine(lambda v:peval(phi(v),a),T,range(116,131))
        b=refine(lambda v:peval(phi(T),v),b,range(87,113))
        for P in (a,b):
            yield (label,a,b,T,P,False)

seen=nonmissing=exceptional=0
minimum=Ball.unit
for label,a,b,T,P,old_T in mixed_cases():
    C=T if old_T else P
    c=b if C is a else a
    xi=P if old_T else T
    assert all(not (u-v).contains0() for u,v in ((C,c),(C,xi),(c,xi),(one,xi),(zero,C),(zero,c)))
    D2=hull([a,b])
    N=[dot(m[j:],D2) for j in range(7)]
    if old_T:
        R=phi(T)
        out=[R[-1]]
        for x in R[-2:0:-1]:
            out.append(x+c*out[-1])
        H=out[::-1]
    else:
        co=[D[1][j+1]-c*D[1][j]-T*D[0][j+1]+T*c*D[0][j] for j in range(4)]
        rows=[N[:4],N[1:5],co]
        H=[(-1)**j*det([r[:j]+r[j+1:] for r in rows]) for j in range(4)]
    HC=peval(H,C)
    assert not HC.contains0()
    t=[dot(m[j:],hull([a,b,xi])) for j in range(4)]
    r0,r1,r2=[t[i+1]-t[i] for i in range(3)]
    assert not (r0*r2-r1*r1).contains0()
    def pair(u):
        return (r1*u-r2)/(r0*u-r1)
    def gamma(u,v):
        A=hull([one,xi,u,v])
        n0,n1,n2=[dot(N[j:],A) for j in range(3)]
        h2,h3=dot(N[2:],H),dot(N[3:],H)
        # Literal Bezout evaluation at C, also valid off scalar exactness.
        return (A[4]*(h3+C*h2)+A[3]*h2-H[3]*n2-(H[2]+C*H[3])*n1-(H[1]+C*H[2]+C*C*H[3])*n0)/HC
    def cardinal(x,u,v):
        return M(hull([p for p in (a,b,xi,one,u,v) if p is not x]))

    # If the second label is missing, it must be c.
    assert not (c*c-2*c*(C+one)+6*C).contains0()
    yc=c*(2*C-c)/(6*C-2*c)
    vc=pair(yc)
    test=(yc-c)*(1-gamma(yc,vc)/cardinal(yc,yc,vc))*mu(D2,c)/peval(D2,yc)+c*c/2
    assert not test.contains0()


    assert not r0.contains0()
    assert all(not (r1-r0*v).contains0() for v in (C,c))
    def probes(u,v,chi,exception=False):
        y,z=((one,u),(u,one),(u,v))[chi]
        dy,dz=peval(D2,y),peval(D2,z)
        ny,nz=cardinal(y,u,v),cardinal(z,u,v)
        g0=gamma(u,v)
        la=(z-y)*(y-c)*(z-c)/(C-c)
        ey=(y-c)/(C-c)
        ds=(z-y)*(z-C)
        p=hull([y,a,b])
        def B0(Q):
            return dy*nz*mu(Q,z)-dz*ny*mu(Q,y)+g0*la*mu(Q,C)
        b0=B0(p)
        if exception:return b0
        mc=mu(p,c)
        e=lambda Q:mc*B0(Q)-mu(Q,c)*b0
        f=ds*mc
        eD=e(D2)
        def G(Q):
            return f*dy*ny*e(Q)-eD*(f*(ny*peval(Q,y)-g0*ey*peval(Q,C))+peval(Q,c)*b0)
        divisor=(z-y)**2*(z-C)**2*(y-C)**2*(y-c)**2*(z-c)
        assert not divisor.contains0()
        d=r0*u-r1
        W=d**(1 if chi==2 else 2)/divisor
        return [W*G(Q) for Q in ([one],[zero,one])]

    for chi in (1,2):
        assert not probes(yc,vc,chi,True).contains0(),(seen,label,chi)
        exceptional+=1
    def interp(samples,j):
        vals=[zero]*(len(samples))
        for x,fx in samples:
            xs=[t for t,_ in samples if t!=x]
            dd=prod(x-t for t in xs)
            hh=hull([Ball.fromval(t) for t in xs])
            for i,cc in enumerate(hh):
                vals[i]+=cc*fx[j]/dd
        return vals

    for chi,dg in enumerate((3,3,2)):
        samples=[]
        for ui in (2,-2,3,-3,4,-4,5,-5,6,-6,7,-7,8,-8):
            u=Ball.fromval(ui)
            if (r0*u-r1).contains0():continue
            v=pair(u)
            q=(one,u,v)
            if any((x-y).contains0() for x in q for y in (a,b,xi)):continue
            if any((x-y).contains0() for j,x in enumerate(q) for y in q[j+1:]):continue
            samples.append((ui,probes(u,v,chi)))
            if len(samples)==dg+2:break
        assert len(samples)==dg+2
        f,g=(interp(samples[:dg+1],j) for j in (0,1))
        ui,q=samples[-1]
        assert all((f-qq).contains0() for f,qq in zip((peval(f,Ball.fromval(ui)),peval(g,Ball.fromval(ui))),q)), (seen,label,chi,'degree')
        R=det([[zero]*j+r+[zero]*(dg-1-j) for r in (f,g) for j in range(dg)])
        assert not R.contains0(),(seen,label,chi)
        minimum=min(minimum,min(abs(R.lo),abs(R.hi)))
        nonmissing+=1
    seen+=1
assert (seen,nonmissing,exceptional)==(42,126,84)
assert minimum >= Ball.unit >> 143
print('Mixed terminal labels: 42 missing-second, 84 exceptional and 126 ordinary exclusions.')
