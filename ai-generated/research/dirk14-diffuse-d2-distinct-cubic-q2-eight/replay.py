#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
import runpy

D0=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-distinct-cubic-q2-seven"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="7cf3463d5e4f4bdf157259f41a622f3933adfb599aa45260211a9cd754dce127"
for line in M0.read_text().splitlines():
    h,name=line.split(maxsplit=1)
    assert sha256((D0/name).read_bytes()).hexdigest()==h
P0=runpy.run_path(str(D0/"replay.py"))
for k in ("S","Y","X","Q","Z","poly","prim","pfit","hull","val","dot","integ","power_row","cubic_head"):
    globals()[k]=P0[k]

def octic(t,y,head):
    ys,A,g,l,ps,qs,k=head
    R=Y*(Y**2-t*Y+t*t/5)/(6*(1-t+t*t/5))
    Dt=g[-2]-val(R,t);De=g[-1]-val(R,y)
    r=lambda j:poly(S.cancel(l*prim(R*Y**j)/R))
    hull5=hull(ys[:5]);Hp=hull(ys[1:6])
    G=S.Symbol("G")
    f0,f1,f2=[r(j)*(G-R) for j in range(3)]
    f2+=k*Hp*G
    zt=poly((f2-(y+Y)*f1+y*Y*f0)/(t-y))
    zy=poly((f2-(t+Y)*f1+t*Y*f0)/(y-t))
    zz=poly(f2-(t+y)*f1+t*y*f0)
    P=lambda p:sum(S.Poly(p,Y).nth(j)*u for j,u in enumerate(ps))
    sf=prim(Y*hull5)-Y*prim(hull5)
    sf1=P(Y*hull5)-Y*P(hull5)
    w=poly(zt*val(hull5,t)/Dt+zy*val(hull5,y)/De-l*sf-G*sf1)
    c0,c1=(S.Poly(w,G).nth(j)for j in range(2))
    gh=S.cancel(-c0/c1)
    ff=poly(-zt*val(hull5,t)*(Y-y)*(G-R)/Dt
            -zy*val(hull5,y)*(Y-t)*(G-R)/De+zz*hull5
            -(l*prim(hull5)+G*P(hull5))*(Y-t)*(Y-y)*(G-R))
    nv,dv=S.fraction(S.cancel(ff.subs(G,gh)))
    return gh,nv,dv,ff,w,zt,zy,zz


def actual_cubic_eighth(t,y,H):
    ys,AA,g,l,ps,qs,k=H
    gh,p,d,ns,nt,u,v,z=octic(t,y,H)
    q,rem=S.div(p,Y**2*hull(ys)**2*l,Y)
    q=S.Poly(q,Y).monic().as_expr()
    assert rem==0 and S.degree(q,Y)==7 and S.Poly(q,Y).is_irreducible
    def red(a):
        return S.rem(a,q,Y)
    def div(a,b):
        assert S.gcd(b,q,Y)==1
        return red(a*S.invert(b,q,Y))
    G=S.Symbol("G")
    g8=div(*S.fraction(gh))
    R=Y*(Y**2-t*Y+t*t/5)/(6*(1-t+t*t/5))
    Dt=g[-2]-val(R,t);Dy=g[-1]-val(R,y);Dz=red(g8-R)
    assert all(S.gcd(H,q,Y)==1 for H in (Y, l, hull(ys), g8, Dz))
    a=div(u.subs(G,g8),l*(t-Y)*Dt)
    b=div(v.subs(G,g8),l*(y-Y)*Dy)
    S0=div(z.subs(G,g8),l*(Y-t)*(Y-y)*Dz)
    assert all(S.gcd(w,q,Y)==1 for w in (a,b,S0))
    h8=div(g8,l)
    rhs=[red(Y**(j+1)/(j+1)+h8*p-a*t**j-b*y**j-S0*Y**j)
         for j,p in enumerate(ps[:5])]
    row=[*[red(s)for s in power_row(ys[:5],rhs)],a,b,S0]
    for j,p in enumerate(ps):
        assert red(dot(row[:7],[x**j for x in ys])+S0*Y**j-Y**(j+1)/(j+1)-h8*p)==0
    for j,p in enumerate(qs):
        assert red(dot(row[:7],[w*x**j for w,x in zip(g,ys)])+S0*g8*Y**j-h8*p)==0
    return q,g8,row

def exact8():
    from flint import arb,arb_poly,ctx
    ctx.dps=185
    def A(x):
        n,d=S.fraction(x)
        return arb(int(n))/int(d)
    one,zero=arb(1),arb(0)
    def poly(a,s):
        return arb_poly([A(k)for k in reversed(S.Poly(a,s).all_coeffs())])
    def nz(a):
        assert a>0 or a<0
        return a
    def ck(a):assert a.contains(0)
    def sign(a):
        nz(a)
        return 1 if a>0 else -1
    def bbox(a,b):
        return A(a).union(A(b))
    def cut(p,a,b,n):
        a,b=Q(a),Q(b)
        nz(p.derivative()(bbox(a,b)))
        s=sign(p(A(a)))
        assert sign(p(A(b)))==-s
        while b-a>Q(1,10**n):
            u=(a+b)/2
            if sign(p(A(u)))==s:a=u
            else:b=u
        return bbox(a,b)
    def pro(it):
        out=1
        for a in it:out*=a
        return out
    def h(ss):
        return pro(arb_poly([-s,one])for s in ss)
    t,y=Q(1,2),Q(4,5)
    H0=cubic_head(t,y)
    ys,AA,g,l,ps,qs,k=H0
    p,g8,ar=actual_cubic_eighth(t,y,H0)
    z=cut(poly(p,Y),"1.34363","1.34365",100)
    gs=[*[A(g0)for g0 in g],poly(g8,Y)(z)]
    YS=[*[A(a)for a in ys],z]
    lm=poly(l,Y)
    proper=YS[1:]
    Jp=[S.Poly(S.jacobi(j,1,1,2*X-1),X).monic().as_expr()for j in range(7)]
    J=[poly(u,X)for u in Jp]
    mm=[integ(X*(1-X)*p*p)for p in Jp]
    assert all(m>0 for m in mm)
    assert all(integ(X*(1-X)*X**j*p)==0 for k,p in enumerate(Jp)for j in range(k))
    Hn=h(proper).derivative()
    ls=[y*lm(y)/(nz(g0)*nz(Hn(y)))for y,g0 in zip(proper,gs[1:])]
    sp=arb_poly([J[6][j]*dot(ls,[y**j for y in proper])for j in range(7)])
    nz(sp[6])
    eta=cut(sp,".69663",".69666",75)
    xx=[eta*y for y in proper]
    d=sum((p*(dot(ls,[p(x)for x in xx])/A(m))for p,m in zip(J[:6],mm)),arb_poly())
    lc=nz(d[5])
    V=d*(one/lc)
    K=-eta**5/lc
    tail=[cut(V,l,r,50)for l,r in (
        (".06455",".06462"),(".20567",".20574"),(".39563",".39569"),
        (".60225",".60232"),(".79608",".79615"))]
    pp=[zero,one,*xx,*tail]
    assert len(pp)==14 and all(zero<z<one for z in pp[2:])
    for i,v in enumerate(pp):
        assert abs(lm(v/eta))>arb(".15")
        for z0 in pp[:i]:
            assert abs(v-z0)>arb(".034")
    O=h(pp)
    for j in range(15):
        ck(O[j]-(arb_poly([0,-1,1])*h(xx)*V)[j])
    ip=arb_poly([sum(O[j]/(j-i)for j in range(i+1,15))for i in range(14)])
    Ed=O.derivative()
    W=[nz(ip(x))/nz(Ed(x))for x in pp]
    H=[K*x/nz(Ed(x))if i not in (0,1,12)else zero for i,x in enumerate(pp)]
    b=pp[12]
    assert all(abs(w)>arb(".008")for w in W)
    for x,y,g in zip(xx,proper,gs[1:]):
        ck(ip(x)*g-K*x*lm(y))
    for j in range(14):
        ck(dot(W,[x**j for x in pp])-one/(j+1))
    for j in range(10):
        ck(dot(H,[(x-one)*(x-b)*x**j for x in pp]))
    defect=-sum(O[j]/(j+1)for j in range(15))
    ck(dot(W,[x**14 for x in pp])-one/15-defect)
    print("Actual degree-seven eighth root in (1.34363,1.34365); true scalar sextic scale in (.69663,.69666).")
    print("14 sites in [0,1], gaps > .034, all individual scalar weights > .008 in magnitude.")
    print("All 14 scalar and 10 marked cardinal moments; strict scalar order-15 defect sign:",sign(defect))
    ra=[*[ [A(x)for x in row]for row in AA], [poly(p,Y)(z)for p in ar]]
    assert all(abs(x)>arb(".0001")for x in ra[-1][-3:])
    w=[W[0],*W[2:9]]
    h0=[H[0],*H[2:9]]
    assert len(w)==8 and len(h0)==8
    j=0
    for i,(y,h1) in enumerate(zip(YS,h0)):
        aa=[eta*w[i]*p/nz(w[k])for k,p in enumerate(ra[i])]
        for k,p in enumerate(ps):
            ck(dot(aa,[u*t**k for u,t in zip(w,YS)])-eta*(w[i]*y**(k+1)/(k+1)+h1*poly(p,Y)(y)))
            j+=1
        for k,p in enumerate(qs):
            ck(dot(aa,[u*g*t**k for u,g,t in zip(w,gs,YS)])-eta*h1*poly(p,Y)(y))
            j+=1
    assert j==80
    print("All 80 literal signed raw comparisons, including true scalar-six, on eight distinct reverse rows.")
    print("No old orientation, ninth, forward restoration, or ordinary order-fourteen claim.")
if __name__=="__main__":
    exact8()
