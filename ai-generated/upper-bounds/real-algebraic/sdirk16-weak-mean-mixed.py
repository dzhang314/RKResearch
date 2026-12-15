"""Mixed terminal clocks in the weak-mean, two-old-zero SDIRK10 chart."""
from pathlib import Path
from runpy import run_path

assert __debug__
tab=run_path(str(Path(__file__).with_name("sdirk16-weak-mean-terminal.py")))
from witness import Ball,hull,peval

m,D,narrow,phi,penul,dot,det=(tab[k] for k in ("full_moments","D","narrow","phi","penul","dot","det"))
zero,one=Ball.fromval(0),Ball.fromval(1)
M=lambda Q:dot(m,Q)
mu=lambda K,x:peval([zero]+[v/(j+1) for j,v in enumerate(K)],x)-peval(K,x)

def mixed_cases():
    assert len(tab["terminal_old_fresh_penul_fibers"])==22
    for label,a,b,T,P in tab["terminal_old_fresh_penul_fibers"]:
        if T is a:
            b=narrow(lambda v:peval(phi(T),v),b,110)
        else:
            assert T is b
        P=narrow(lambda v:penul(a,b,T,v),P,72)
        yield (label,a,b,T,P,True)
    assert len(tab["terminal_fresh_fibers"])==10
    for label,a,b,T in tab["terminal_fresh_fibers"]:
        b=narrow(lambda v:peval(phi(T),v),b,87)
        for P in (a,b):
            yield (label,a,b,T,P,False)

seen=nonmissing=0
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

    # Nonmissing first two labels, with 1 in first, second, or neither.
    for chi in (0,1,2):
        good=False
        for ui in (2,-2,3,-3,4,-4,5,-5,6,-6,7,-7,8,-8):
            u=Ball.fromval(ui)
            if (r0*u-r1).contains0():
                continue
            v=pair(u)
            q=(one,u,v)
            if any((x-y).contains0() for x in q for y in (a,b,xi)):
                continue
            if any((x-y).contains0() for j,x in enumerate(q) for y in q[j+1:]):
                continue
            y,z=((one,u),(u,one),(u,v))[chi]
            dy,dz=peval(D2,y),peval(D2,z)
            ny,nz=cardinal(y,u,v),cardinal(z,u,v)
            if ny.contains0() or nz.contains0():
                continue
            g0=gamma(u,v)
            la=(z-y)*(y-c)*(z-c)/(C-c)
            lb=(z-y)*(y-C)*(z-C)/(c-C)
            def B(K,g):
                return dy*nz*mu(K,z)-dz*ny*mu(K,y)+g0*la*mu(K,C)+g*lb*mu(K,c)
            K=hull([y,a,b])
            B1=lb*mu(K,c)
            if B1.contains0():
                continue
            g=-B(K,zero)/B1
            gy=g0*(y-c)/(C-c)+g*(y-C)/(c-C)
            G1=dy*ny*B([one],g)-B(D2,g)*(ny-gy)
            if not G1.contains0():
                good=True
                break
        assert good,(label,a,b,T,P,chi)
        nonmissing+=1
    seen+=1
assert (seen,nonmissing)==(42,126)
print("Mixed terminal labels: 42 missing-second exclusions and 126 finite first-two fibers.")
