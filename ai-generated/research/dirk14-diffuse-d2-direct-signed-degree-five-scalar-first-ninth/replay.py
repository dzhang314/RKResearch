#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from types import FunctionType
from flint import arb,arb_mat,arb_poly
import runpy

R=Path(__file__).resolve().parents[1]
D0=R/"dirk14-diffuse-d2-direct-signed-degree-five-receiver-uniform-ninth"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="8aaa122667653b5f7fd9deb1407558eb246e6beec198325606ae3a027103ee80"
for ln in M0.read_text().splitlines():
    hh,f0=ln.split(maxsplit=1)
    assert sha256((D0/f0).read_bytes()).hexdigest()==hh
with redirect_stdout(StringIO()) as cap:
    P0=runpy.run_path(str(D0/"replay.py"))
assert cap.getvalue()==(D0/"expected.txt").read_text()
E=P0["E"];V=E["V"];A=V["A"]
for k in ("I","Z","B","Q","D","dot","pe","pp","pd","pm","psub","der","hull","row","fit","det","int0","eq","nz","old0","monic_div"):
    globals()[k]=V[k]
H,S=(E[k]for k in ("H","S"))
pai,psum,Jall=(P0[k]for k in ("pai","psum","Jall"))
norms=V["norms"]
def lv(w):
    nz(w.x if isinstance(w,D) else w)
    return w
def quadratic(c,b,a,lo,hi):
    d=b*b-4*a*c
    assert (d.x if isinstance(d,D) else d)>0
    k=(-b+d.sqrt())/(2*lv(a))
    lv(k)
    return k
lo=FunctionType(V["lo0"].__code__,{**V["lo0"].__globals__,"quad":quadratic})
ln0=E["lin_seven"]
lin_seven=FunctionType(ln0.__code__,{**ln0.__globals__,"low":lo,"nz":lv})
cr0=P0["cram"]
cram=FunctionType(cr0.__code__,{**cr0.__globals__,"nz":lv})
nr=P0["ninth_residues"]
ninth_residues=FunctionType(nr.__code__,{**nr.__globals__,"nz":lv,"cram":cram},argdefs=nr.__defaults__)
D.__init__.__globals__["n"]=7

def shape(t6,tau,d,e,x8,a,b):
    """Regular true seventh + signed scale-first attachment, including the J5 term."""
    f=lin_seven(t6,tau);Delta=lv(pe(f["Delta"],d))
    s,q=(pe(f[j],d)/Delta for j in ("S","Q"))
    lv(q);lv(e)
    ll=[I,s,q];lam=lambda x:pe(ll,x)
    zz=lv(pe(f["z"],d)/lv(pe(f["l"],d)))
    xs=[*f["ys"][1:],tau];gs=[*f["gs"][1:],zz];eh=hull([e*t for t in xs]);D=der(hull(xs))
    coeffs=[x*lv(lam(x))/(lv(g)*lv(pe(D,x)))for x,g in zip(xs,gs)]
    U=psum(pm(p,-sum(c*pe(p,e*x)for c,x in zip(coeffs,xs))/(m*e**4))
            for p,m in zip(Jall[:6],norms))
    lc=lv(-pe(U,b)/lv(pe(Jall[6],b)));K=I/lc
    den=pai(U,pm(Jall[6],lc))
    Om=pp([Z,-K,K],pp(eh,den))
    Is=[sum(Om[k]*I/(k-j)for k in range(j+1,len(Om)))for j in range(14)]
    R4,rest=pd(pm(den,K),hull([a,b]))
    P=[pp(ll,p)for p in f["ps"][:5]]+[pd(pp(ll,f["ps"][5]),f["L5"])[1]]
    Q=[pp(ll,H),pp(ll,S),pd(pp(ll,f["Q2"]),f["L5"])[1]]
    rj,jr=f["rj"],f["jr"]
    Us=[psub(q,psum(pm(p,c)for p,c in zip(P,r)))for q,r in zip(Q,rj)]
    dy=x8/e;h8=lv(K*x8/lv(pe(Is,x8)));g8=h8*lv(lam(dy))
    d0=[zz*tau**j-pe(p,tau)for j,p in enumerate(rj)]
    d1=[g8*dy**j-pe(p,dy)for j,p in enumerate(rj)]
    A8=[h8*pe(p,dy)-pe(q,dy)for p,q in zip(Us,jr)]
    m8=det([d0,d1,A8])
    p0=[K*pe(den,a),pe(R4,x8),m8]
    return p0,dict(f=f,K=K,Om=Om,Is=Is,poly=R4,pr=rest,s=s,q=q,height=zz,ys=xs,gg=gs,
                  F6=f["F6"],d=d,d0=d0,PP=P,QQ=Q,rj=rj,jr=jr,U=Us,lam=lam,
                  qJ=den,h8=h8,g8=g8,d1=d1,A8=A8)

t6=V["t6"]
fifth_cofactor=B(Q(".001122051433493554"))
def f(tau,d,e,x8,x9,a,b,full=False):
    r,u=shape(t6,tau,d,e,x8,a,b)
    g=ninth_residues(u,tau,e,x8,a,b)
    al=[pe(p,x9)for p in g["al"]];be=[pe(p,x9)for p in g["be"]]
    d9=be[2]/lv(al[2])
    f0=[*r,pe(g["RR"],x9),g["chi"],al[0]*d9-be[0],u["lam"](4*I/3)-fifth_cofactor]
    if full:
        return f0,u,g,al,be,d9
    return f0

def lift(root_hint):
    def jac(z):
        v=[D(w,[I if i==k else Z for i in range(7)])for k,w in enumerate(z)]
        return arb_mat([r.d for r in f(*v)])
    cen=[B(p).mid()for p in root_hint]
    for _ in range(7):
        v=jac(cen).inv()*arb_mat([[r]for r in f(*cen)])
        assert all(abs(t)<B(".0001")for t in v),v
        cen=[(w-r).mid()for w,r in zip(cen,v)]
    rad=B("1e-55")
    box=[t+arb(0,rad.upper())for t in cen]
    old=jac(cen).inv()
    PC=arb_mat([[old[i,j].mid()for j in range(7)]for i in range(7)])
    assert all(PC[i,j].is_exact()for i in range(7)for j in range(7))
    nz(PC.det())
    E=arb_mat([[I if i==j else Z for j in range(7)]for i in range(7)])-PC*jac(box)
    q=B("1e-8")
    assert all(sum(abs(E[i,j])for j in range(7))<q for i in range(7))
    assert all(abs(p)+q*rad<rad for p in PC*arb_mat([[p]for p in f(*cen)]))
    return box

def replay(box):
    tau,d,e,x8,x9,a,b=box
    r,u,g,al,be,d9=f(*box,full=True)
    for v in (*r,*g["identity"],*g["audit"],*u["pr"]):eq(v)
    nz(g["Et"]*g["Ey"]*g["sep"]);nz(g["cc"][2]);nz(d9)
    yz=x9/e;F6=u["F6"];ts=g["donors"]
    R2,h0=pd(g["RR"],[-x9,I]);eq(h0[0])
    disc=R2[1]**2-4*R2[0];assert disc>0
    tail=[(-R2[1]+sg*disc.sqrt())/2 for sg in (-1,1)]
    XX=[*[e*v for v in ts],I,b,a,x9,*tail]
    assert len(XX)==14
    for j,v in enumerate(XX):
        assert abs(u["lam"](v/e))>B(".0011")
        for t in XX[:j]:assert abs(v-t)>B(".005")
    Om=arb_poly(hull(XX))
    for q in (Om-arb_poly(u["Om"])).coeffs():eq(q)
    iw=[nz(pe(int0(hull(XX[:j]+XX[j+1:])),I))for j in range(14)]
    w=[v/nz(Om.derivative()(t))for v,t in zip(iw,XX)]
    assert all(abs(p)>B(".00025")for p in w)
    gg=[Z if j in (0,8,9) else nz(u["K"]*v*u["lam"](v/e)/q)for j,(q,v) in enumerate(zip(iw,XX))]
    for v,p in zip(g["gauges"],gg[:8]):eq(v-p)
    for j in (*range(1,8),*range(10,14)):eq(iw[j]*gg[j]-u["K"]*XX[j]*u["lam"](XX[j]/e))
    for j in range(14):eq(dot(w,[p**j for p in XX])-I/(j+1))
    nz(dot(w,[p**14 for p in XX])-I/15)
    ys=[*ts,yz];ids=[*range(8),11,12,13];Gt=[gg[k]for k in ids[:9]]
    g9=gg[11];xu,xv=pe(g["AL"],x9)-d9*pe(g["DL"],x9),pe(g["AR"],x9)-d9*pe(g["DR"],x9)
    d7,p8,d8=g["ds"]
    for j,v in enumerate(u["A8"]):eq(p8*g["d0"][j]+d8*g["d1"][j]-v)
    L0,L1=(yz-ts[7])/(ts[6]-ts[7]),(yz-ts[6])/(ts[7]-ts[6])
    xp=pe(F6,yz)/iw[11]
    xi=pe(g["Xi"],yz)
    p0=xp*(L0*g["mt"]*(d7-d9)+L1*g["my"]*p8+xi*xu)
    p1=xp*(L1*g["my"]*(d8-d9)+xi*xv)
    mark0=[[t0*t**j-pe(p,t)for t,t0 in zip(ys[6:],Gt[6:])]for j,p in enumerate(u["rj"])]
    z9=cram(mark0,[g9*pe(p,yz)/lv(u["lam"](yz))-pe(r,yz)for p,r in zip(u["U"],u["jr"])])
    for v,t in zip(z9,(p0,p1,d9)):eq(v-t)
    sv=g["sv"];mo=g["mo"]
    r9=row([v-dot(z9,[t**j for t in ys[6:]])for j,v in enumerate(sv(yz,g9))],ts[:6])+z9
    rows=[*g["rows"],r9]
    r6=psub([Z]*6+[I],F6)[:6]
    for i,(r0,y,h) in enumerate(zip(rows,ys,Gt)):
        assert len(r0)==i+1
        rw=[e*w[ids[i]]*v/nz(w[ids[j]])for j,v in enumerate(r0)]+[Z]*(8-i)
        assert all(v==0 for v in rw[i+1:])
        read=lambda f:dot(rw,[w[k]*f(x,g)for k,x,g in zip(ids,ys,Gt)])/(e*w[ids[i]])
        for j,v in enumerate(sv(y,h)):eq(read(lambda y,h:y**j)-v)
        eq(read(lambda y,h:y**6)-dot(r6,sv(y,h))-sum(r0[k]*pe(F6,ys[k])for k in range(6,i+1)))
        for j,v in enumerate(mo(y)):eq(read(lambda y,h:h*y**j)-h*v)
    F0=pp(hull([I,a,b]),hull([I,a,b]))
    Uold=[der(F0),[Z]+der(F0),F0];cols=ids[8:]
    Mx=[[pe(p,XX[j])for j in cols]for p in Uold]
    nz(det(Mx))
    hp=[h/lv(u["lam"](t/e))for h,t in zip(gg,XX)]
    Df=[]
    for f0,J0 in ((hp,[Z]),([h*t/e for h,t in zip(hp,XX)],[Z]),([(t/e)**6 for t in XX],[Z]*7+[I/7])):
        actual=[f0[k]for k in ids[:9]]
        B0=fit([(dot(rows[j],actual[:j+1])-pe(J0,ys[j]))/hp[j]for j in range(1,7)],ys[1:7])
        dep=dot(rows[7],actual[:8])-pe(J0,ys[7])-hp[7]*pe(B0,ys[7])
        df=cram(Mx,[-w[7]*dep*pe(p,x8)for p in Uold])
        Df.append(dot(r9,actual)-pe(J0,yz)-hp[11]*pe(B0,yz)-df[0]/w[11])
    eq(Df[2]);ga,gb=g["gam"];proj=(gb*Df[0]-ga*Df[1])/g["nm"]
    eq(ga*Df[0]+gb*Df[1]-e**6*g["cc"][2]/g["cc"][1]*Df[2])
    eq(proj/(xp*xi)-(al[1]*d9-be[1]));nz(proj)
    def old_root(p,lo,hi,width):
        assert (lo,hi)==("1.54","1.555")
        A=nz(p[2]);B=p[1];C=p[0];D=B*B-4*A*C;assert D>0
        u,v=(-B-D.sqrt())/(2*A),(-B+D.sqrt())/(2*A)
        assert u<v or v<u
        return u if u>v else v
    old=FunctionType(old0.__code__,{**old0.__globals__,"root":old_root})
    assert B("1.4")<old((I-a)/(I-b),I-b,[*XX[1:8],*XX[11:]])<B("1.6")
    assert B("-781500")<proj<B("-781300")
    assert B(".0326")<g["cc"][2]/g["cc"][1]<B(".0327")
    assert all(Z<z<I for k,z in enumerate(XX) if k not in (0,8))
    assert B(".2066")<a<B(".2072") and B(".60914")<b<B(".60915")
    return dict(proj=proj,Df=Df,al=al,box=box,w=w,XX=XX,gg=gg,g=g,u=u)

point=lift(("2.37482683278065937","1.24495056846163382",".06576221609400130",
            ".18107024064418607",".93659362334727887",".20711164914032053",".60914511198346106"))
proof=replay(point)
print("Actual moved-old scalar-first ninth: original 14 scalar, 11 cofactor, 90 chronological, and old restoration guards pass.")
print("The independent scalar-six target is exactly met; the projected h comparison is strictly below -781300.")
print("The fifth cofactor is fixed positive; no polar continuation or order/stage bound is claimed.")
