#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from types import FunctionType
import runpy
from flint import arb, arb_mat, arb_poly

R=Path(__file__).resolve().parents[1]
D0=R/"dirk14-diffuse-d2-direct-signed-degree-five-quadratic-seventh-scale"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="4ae1fb67aef292b11346844c26cf4f7e325d174226f5314d33968f43d045ec79"
for line in M0.read_text().splitlines():
    h0,f0=line.split(maxsplit=1)
    assert sha256((D0/f0).read_bytes()).hexdigest()==h0
with redirect_stdout(StringIO()) as cap:
    P=runpy.run_path(str(D0/"replay.py"))
assert cap.getvalue()==(D0/"expected.txt").read_text()
lin_seven,H,S,pai=(P[n0]for n0 in ("lin_seven","H","S","pai"))
V=P["P"]
for n0 in ("Q","B","I","Z","X","D","W","t6","jacs","norms","pe","pp","pd","pm","psub","hull","der","dot","det","row",
           "int0","nz","eq","root","monic_div","old0"):
    globals()[n0]=V[n0]

def pol8_maker(linseven,t0,oldA,oldB,J,norm,one,zero,pos):
    # pos selects the larger/smaller E zero by the original quadratic sign.
    def intg(p):return [zero]+[x*one/(i+1)for i,x in enumerate(p)]
    def ps(listp):
        b=[zero]
        for a in listp:b=pai(b,a)
        return b
    Q4=ps(pm(p,(pe(p,oldA)*pe(J[6],oldB)-pe(p,oldB)*pe(J[6],oldA))/u)
            for p,u in zip(J[:5],norm[:5]))
    AB=hull([oldA,oldB])
    def fn(tau,eta,x,full=False):
        f=linseven(t0,tau)
        C0,B0,A0=f["E"]
        # The shared sqrt operation works for Arb and mpmath.
        gam=B0*B0-4*C0*A0
        sg=pos
        srt=sqr(gam)
        d=(-B0+sg*srt)/(2*A0)
        D0=pe(f["Delta"],d)
        s,q=pe(f["S"],d)/D0,pe(f["Q"],d)/D0
        Ql=[one,s,q]
        lam=lambda t:pe(Ql,t)
        z=pe(f["z"],d)/pe(f["l"],d)
        a=[*f["ys"][1:],tau];h=[*f["gs"][1:],z]
        dp=der(hull(a))
        cv=[t*lam(t)/(g*pe(dp,t))for t,g in zip(a,h)]
        phi=sum(w*pe(Q4,eta*t)for w,t in zip(cv,a))
        u=ps(pm(p,-sum(w*pe(p,eta*t)for w,t in zip(cv,a))/(u*eta**4))for p,u in zip(J[:6],norm[:6]))
        lc=-pe(u,oldB)/pe(J[6],oldB);K=one/lc;V0=pai(u,pm(J[6],lc))
        H0=hull([eta*t for t in a])
        Om=pp([zero,-K,K],pp(H0,V0))
        Is=[sum(Om[k]*one/(k-j)for k in range(j+1,len(Om)))for j in range(14)]
        Iy=[t*eta**j for j,t in enumerate(Is)]
        L5=f["L5"];F6=f["F6"]
        l=[pp(Ql,v)for v in f["ps"][:5]]+[pd(pp(Ql,f["ps"][5]),L5)[1]]
        v=[pp(Ql,H),pp(Ql,S),pd(pp(Ql,f["Q2"]),L5)[1]]
        rr=f["rj"];jr=f["jr"]
        U=[psub(q,ps(pm(p,c)for p,c in zip(l,r)))for q,r in zip(v,rr)]
        d0=[z*tau**j-pe(r,tau)for j,r in enumerate(rr)]
        F7=pp(F6,[-tau,one])
        De,Re=[],[];rm=[];rrA=[];targetY=x/eta
        F6t=pe(F6,tau);it=pe(Iy,tau)
        for j in range(3):
            d1,k1=pd(psub([zero]*(j+1)+pm(Ql,K*eta),pp(Iy,rr[j])),F7)
            r1,k2=pd(psub([zero]+pm(U[j],K*eta),pp(Iy,jr[j])),F7)
            De.append(pe(d1,targetY));Re.append(pe(r1,targetY))
            rm.extend(psub(k1,pm(F6,it*d0[j]/F6t)))
            rrA.extend(psub(k2,pm(F6,it*d*d0[j]/F6t)))
        ee=det([d0,De,Re]);poly,remain=pd(pm(V0,K),AB)
        ret=[phi,pe(poly,x),ee]
        if full:
            return ret,dict(d=d,s=s,q=q,height=z,lam=lam,F7=F7,F6=F6,Om=Om,Is=Is,poly=poly,pr=remain,
                            V0=V0,K=K,d0=d0,D=De,As=Re,rr0=rm,rr1=rrA,ys=a,gg=h,
                            x=x,y=targetY,f=f,PP=l,QQ=v,U=U,rj=rr,jr=jr)
        return ret
    return fn

sqr=lambda a:a.sqrt()
((l,h),mul)=W["ints"][1]
ss=W["B"](l).union(W["B"](h));DD=W["P"](W["di"])(ss).sqrt()
a,b=(ss-DD)/2,(ss+DD)/2
AB=(X-a)*(X-b)
def oldr(p,l,r,n):
    assert (l,r)==("1.54","1.555")
    return root(p,"1.4851","1.4855",Q("1e-31"))
oldo=FunctionType(old0.__code__,{**old0.__globals__,"root":oldr})
assert B(".20664")<a<B(".20666") and B(".60846")<b<B(".60848")
cases=[
    (1,("2.01016087003791679565841500340694777314892",
        ".0713019296775522687501024480787526535300143",
        ".0618955325201186331398462838567461741652033")),
    (-1,("2.11943173101688389524520185939407252766341",
         ".0641575468706522194564450252888420589931314",
         ".17562150050971484661212081777194674811348")),
]
def cert(k,seeds):
    f=pol8_maker(lin_seven,t6,a,b,jacs,norms,I,Z,k)
    def raw(*z):return f(*z)
    def j(z):
        z1=[D(t,[I if i==k else Z for i in range(6)])for k,t in enumerate(z)]
        return arb_mat([r.d[:3]for r in raw(*z1)])
    cen=[B(v).mid()for v in seeds]
    for i in range(6):
        d=j(cen).inv()*arb_mat([[u]for u in raw(*cen)])
        assert all(abs(z)<B("1e-6")for z in d)
        cen=[(t-r).mid()for t,r in zip(cen,d)]
    r0=B("1e-42");box=[t+arb(0,r0.upper())for t in cen]
    PP=j(cen).inv()
    H=arb_mat([[PP[i,j].mid()for j in range(3)]for i in range(3)])
    assert all(H[i,j].is_exact()for i in range(3)for j in range(3))
    nz(H.det())
    dj=arb_mat([[I if i==j else Z for j in range(3)]for i in range(3)])-H*j(box)
    q0=B("1e-6")
    assert all(sum(abs(dj[i,j])for j in range(3))<q0 for i in range(3))
    ev=H*arb_mat([[u]for u in raw(*cen)])
    assert all(abs(v)+q0*r0<r0 for v in ev)
    tau,e,x=box
    v,o=f(*box,full=True)
    for d in (*v,*o["rr0"],*o["rr1"],*o["pr"]):eq(d)
    d7=o["d"];ns=o["s"];nq=o["q"];K=o["K"];g7=o["height"];lam=o["lam"]
    info=o["f"];F6=o["F6"];F7=o["F7"]
    eq(pe(info["E"],d7));eq(I+ns*tau)
    nz(pe(info["Delta"],d7));nz(d7);nz(nq);nz(g7);nz(pe(F7,x/e))
    assert nq<0
    for p in (*o["ys"],x/e):nz(lam(p))
    R=arb_poly(o["poly"])
    extra=[root(R,l,r,Q("1e-29"))for l,r in ((".398",".404"),(".796",".800"),(".935",".938"))]
    for r in (x,*extra):eq(R(r));nz(R.derivative()(r))
    y=x/e
    Int=nz(pe(o["Is"],x));g8=nz(K*x*lam(y)/Int)
    d0=o["d0"];d1=[g8*y**j-pe(r,y)for j,r in enumerate(o["rj"])]
    target=[g8*pe(p,y)/lam(y)-pe(r,y)for p,r in zip(o["U"],o["jr"])]
    eq(det([d0,d1,target])-v[2]*pe(F7,y)**2/(Int*Int))
    rho=info["rho"]
    f0=target[1]-rho*target[0];f1=target[2]-rho*target[1]
    p8=(y*f0-f1)/(nz(y-tau)*nz(d0[1]-rho*d0[0]))
    d8=(f1-tau*f0)/(nz(y-tau)*nz(d1[1]-rho*d1[0]))
    for a0,b0,h in zip(d0,d1,target):eq(p8*a0+d8*b0-h)
    nz(p8);nz(d8)
    ys=[*info["ys"],tau,y]
    E0=[e*y for y in ys]
    XX=[*E0,I,b,a,*extra]
    assert len(XX)==14 and all(0<t<1 for j,t in enumerate(XX)if j not in (0,8))
    for j,t in enumerate(XX):
        nz(lam(t/e))
        for s0 in XX[:j]:assert abs(s0-t)>B(".0059" if k==1 else ".0053"),(j,t,s0)
    OM=arb_poly(hull(XX))
    for h in (OM-arb_poly(o["Om"])).coeffs():eq(h)
    Iv=[nz(pe(int0(hull(XX[:j]+XX[j+1:])),I))for j in range(14)]
    w=[u/nz(OM.derivative()(t))for t,u in zip(XX,Iv)]
    gl=[Z if j in (0,8,9)else nz(K*t*lam(t/e)/u)for j,(t,u) in enumerate(zip(XX,Iv))]
    eq(gl[6]-g7);eq(gl[7]-g8)
    for a0,b0 in zip(gl[1:8],[*o["gg"],g8]):eq(a0-b0)
    for j in (*range(1,8),*range(10,14)):eq(Iv[j]*gl[j]-K*XX[j]*lam(XX[j]/e))
    for j in range(14):eq(dot(w,[t**j for t in XX])-I/(j+1))
    err=nz(dot(w,[t**14 for t in XX])-I/15)
    rat=lambda y:[pe(p,y)/lam(y)for p in o["PP"]]
    sva=lambda y,g:[y**(j+1)/(j+1)+g*v for j,v in enumerate(rat(y))]
    mar=lambda y:[pe(p,y)/lam(y)for p in o["QQ"]]
    rows=[*info["rows"]]
    rows.append(row([v-d7*tau**m for m,v in enumerate(sva(tau,g7))],ys[:6])+[d7])
    rows.append(row([v-p8*tau**m-d8*y**m for m,v in enumerate(sva(y,g8))],ys[:6])+[p8,d8])
    r6=psub([0,0,0,0,0,0,1],F6)[:6]
    for i,(rk,t,g) in enumerate(zip(rows,ys,gl)):
        assert len(rk)==i+1
        rw=[e*w[i]*p/nz(w[j])for j,p in enumerate(rk)]+[Z]*(7-i)
        assert len(rw)==8 and all(v==0 for v in rw[i+1:])
        sc=lambda f:dot(rw,[w[j]*f(ys[j],gl[j])for j in range(8)])/(e*w[i])
        for j,v in enumerate(sva(t,g)):eq(sc(lambda u,h:u**j)-v)
        v0=pe(int0(r6),t)+g*dot(r6,rat(t))+sum(rk[j]*pe(F6,ys[j])for j in range(6,len(rk)))
        eq(sc(lambda t,g:t**6)-v0)
        for j,v in enumerate(mar(t)):eq(sc(lambda u,h:h*u**j)-g*v)
    assert B("1.4851")<oldo((I-a)/(I-b),I-b,[*XX[1:8],*extra])<B("1.4855")
    J5,J6=arb_poly(jacs[5]),arb_poly(jacs[6])
    P0,rr=monic_div(J6-J5*(J6(b)/nz(J5(b))),AB)
    for r in rr:eq(r)
    HP=arb_poly(hull([*XX[1:8],*extra]))
    G=arb_poly(o["Is"])
    _,gm=monic_div(P0*G*(1/K),HP)
    for r in gm[5:]:eq(r)
    GG=arb_poly(gm[:5]);nz(GG[4])
    _,r0=monic_div(GG,arb_poly([e*e/nq,ns*e/nq,1]))
    nz(r0[0]*r0[0]+r0[1]*r0[1])
    return dict(box=box,nq=nq,d7=d7,p8=p8,d8=d8,gs=gl,w=w,XX=XX,err=err,rows=rows,extra=extra,
                F7y=pe(F7,y),gam=r0,ratio=rat,sva=sva,mar=mar,data=o)
leaves=[cert(k,s)for k,s in cases]

for k,u in enumerate(leaves):
    assert all(abs(v)>B("3.05e-5" if k==0 else ".000238")for v in u["w"])
    gl,gh=("5.571e-9","5.573e-9")if k==0 else ("5.620e-9","5.623e-9")
    assert B(gl)<u["err"]<B(gh)
    lo,hi=(".01341",".01343")if k==0 else ("-125.71","-125.69")
    assert B(lo)<u["F7y"]<B(hi)
    for v,l,r in zip((u["p8"],u["d8"]),("-.000572",".91380")if k==0 else (".94252",".61748"),
                         ("-.000571",".91382")if k==0 else (".94255",".61751")):
        assert B(l)<v<B(r)
    nz(u["gam"][1])
print("Two outward common roots at the old auxiliary pole, with genuine nonzero previous-seven hull at each eighth.")
print("Each passes all fourteen scalar moments, eleven cofactor identities, eighty original reverse comparisons and live old restore tests.")
print("Both are separated signed scalar-plus-eight prefixes, with strict scalar size-fifteen defects. No ninth or ordinary-order claim.")
