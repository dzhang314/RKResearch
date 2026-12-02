#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy

R=Path(__file__).resolve().parents[1]
D0=R/"dirk14-diffuse-d2-direct-signed-degree-five-polar-old-continuation"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="15e2abb637147144243c282a3945854b2a767247f3b892a164625e433dc74fb5"
for line in M0.read_text().splitlines():
    hs,fn=line.split(maxsplit=1)
    assert sha256((D0/fn).read_bytes()).hexdigest()==hs
with redirect_stdout(StringIO()) as cap:
    C=runpy.run_path(str(D0/"replay.py"))
assert cap.getvalue()==(D0/"expected.txt").read_text()
E=C["E"];T=C["T"];V=E["V"];A=V["A"]
for key in ("I","Z","B","pe","pp","pd","pm","psub","der","hull","dot","det","row","int0","nz","eq"):
    globals()[key]=V[key]
fit=V["fit"];pai=A["pai"]
orientation,Jall=map(T.get,("orientation","Jall"))

def psum(polys):
    r=[Z]
    for p in polys:r=pai(r,p)
    return r

def cram(M,H):
    d=nz(det(M))
    return [det([[H[i]if j==k else M[i][j]for j in range(3)]for i in range(3)])/d for k in range(3)]

def ninth_residues(u,tau,e,x8,a,b,J=Jall):
    """True divided three-row affine system alpha*d9 = beta modulo the receiver cubic.

    The input u is the scale-first rule with first seven rows already paid.
    Requires its degree-four receiver to vanish at an actual eighth paying
    all three marks, plus the signed cardinal, orientation and projection guards.
    """
    f=u["f"];RR,r8=pd(u["poly"],[-x8,I]);y=x8/nz(e)
    AB=hull([a,b]);B3=pp(AB,[-I,I])
    F6,lam,rj,jr,U,PP,QQ=(u[k] for k in ("F6","lam","rj","jr","U","PP","QQ"))
    K=nz(u["K"]);d7,g7,s,q=(u[k] for k in ("d","height","s","q"));nz(q)
    IY=[p*e**j for j,p in enumerate(u["Is"])]
    d0=u["d0"];g8=nz(K*x8*lam(y)/nz(pe(u["Is"],x8)))
    d1=[g8*y**j-pe(r,y) for j,r in enumerate(rj)]
    v8=[g8*pe(p,y)/nz(lam(y))-pe(t,y) for p,t in zip(U,jr)]
    rho=f["rho"];Et=nz(d0[1]-rho*d0[0]);Ey=nz(d1[1]-rho*d1[0]);sep=nz(y-tau)
    E0,E1=v8[1]-rho*v8[0],v8[2]-rho*v8[1]
    p8,d8=(y*E0-E1)/(sep*Et),(E1-tau*E0)/(sep*Ey)
    donors=[*f["ys"],tau,y];gauges=[*f["gs"],g7,g8]
    sv=lambda t,g:[t**(j+1)/(j+1)+g*pe(p,t)/nz(lam(t))for j,p in enumerate(PP)]
    rows=[*f["rows"],
          row([v-d7*tau**j for j,v in enumerate(sv(tau,g7))],f["ys"])+[d7],
          row([v-p8*tau**j-d8*y**j for j,v in enumerate(sv(y,g8))],f["ys"])+[p8,d8]]
    chi,cc,pstar,remainder=orientation(a,b,J,I,Z)
    nz(cc[1])
    tests=[der(B3),[Z]+der(B3),B3]
    alloc=[pd(p,RR)[1]if len(p)>=len(RR)else p+[Z]*(3-len(p))for p in tests]
    z0,z1,z2=cram(alloc,[Z,3*I,I])
    Xi=hull([tau,y]);mt=pe(IY,tau)/nz(pe(F6,tau));my=pe(IY,y)/nz(pe(F6,y))
    C8=pm([RR[1]*z0+RR[2]*z1+z2,RR[2]*z0+z1,z0],e*my/sep)
    rem=lambda p:pd(p,RR)[1]if len(p)>=len(RR)else p+[Z]*(3-len(p))
    inX=lambda p:[v/e**j for j,v in enumerate(p)]
    remainders=[]
    def take(p):
        Q0,R0=pd(p,F6);Q1,R1=pd(Q0,Xi)
        remainders.extend(R0)
        return rem(inX(Q1)),R1
    cols=[];right=[];dleft=[*d0];dright=[*d1]
    for j,r in enumerate(rj):
        d0q,d0r=take(psub([Z]*(j+1)+pm([I,s,q],K*e),pp(IY,r)))
        a0q,a0r=take(psub([Z]+pm(U[j],K*e),pp(IY,jr[j])))
        cols.append(d0q);right.append(a0q)
        remainders.extend((pe(d0r,tau)-mt*d0[j],pe(d0r,y)-my*d1[j],
                           pe(a0r,tau)-mt*d7*d0[j],pe(a0r,y)-my*(p8*d0[j]+d8*d1[j])))
    h=[g/nz(lam(t))for g,t in zip(gauges,donors)]
    high=[h,[g*t for g,t in zip(h,donors)],[t**6 for t in donors]]
    Hcols=[];Hout=[];hl=[];hr=[];baselines=[]
    for j,v in enumerate(high):
        Jf=[Z] if j<2 else [Z]*7+[I/7]
        base=fit([(dot(rows[k],v[:k+1])-pe(Jf,donors[k]))/nz(h[k])for k in range(1,7)],donors[1:7])
        rf=fit(v[:6],donors[:6]);Jrf=int0(rf)
        dep=dot(rows[7],v)-pe(Jf,y)-h[7]*pe(base,y)
        hl.append(v[6]-pe(rf,tau));hr.append(v[7]-pe(rf,y));baselines.append((base,dep,Jf))
        BC=psub(pp(IY,psub(Jrf,Jf)),[Z]+pm(psub(psum(pm(p,r)for p,r in zip(PP,rf)),base),-K*e))
        BQ,BR=take(BC)
        remainders.extend((pe(BR,tau)+mt*d7*hl[-1],pe(BR,y)-my*(dep-p8*hl[-1]-d8*hr[-1])))
        if j<2:
            DQ,DR=take(psub([Z]*(j+1)+[K*e],pp(IY,rf)))
        else:
            for a0 in psub(rf,psub([Z]*6+[I],F6)):remainders.append(a0)
            Q,DR=pd(IY,Xi);DQ=rem(inX(Q))
        remainders.extend((pe(DR,tau)-mt*hl[-1],pe(DR,y)-my*hr[-1]))
        Hcols.append(DQ);Hout.append(psub(pm(BQ,-I),pm(C8,dep)))
    _,gfull=pd(pm(pp(pstar[1:],u["Is"]),I/K),pp(hull([e*t for t in donors[1:]]),RR))
    _,gg=pd(gfull[:5],[e*e/q,s*e/q,I])
    ga,gb=gg[0],e*gg[1];norm=nz(ga*ga+gb*gb)
    proj=lambda x,y:(gb*x-ga*y)/norm
    projp=lambda px,py:[proj(x,y) for x,y in zip(px,py)]
    cols.extend((projp(Hcols[0],Hcols[1]),Hcols[2]))
    right.extend((projp(Hout[0],Hout[1]),Hout[2]))
    dleft.extend((proj(hl[0],hl[1]),hl[2]));dright.extend((proj(hr[0],hr[1]),hr[2]))
    def mix(ps):
        a0=psub(ps[1],pm(ps[0],rho));a1=psub(ps[2],pm(ps[1],rho))
        return pm(psub(pm(a0,y),a1),I/(sep*Et)),pm(psub(a1,pm(a0,tau)),I/(sep*Ey))
    DL,DR=mix(cols);AL,AR=mix(right)
    keep=(0,3,4)
    al=[psub(psub(cols[i],pm(DL,dleft[i])),pm(DR,dright[i]))for i in keep]
    be=[psub(psub(right[i],pm(AL,dleft[i])),pm(AR,dright[i]))for i in keep]
    ae=psub(rj[1],pm(rj[0],rho))
    mixed=psub(psub(rj[2],pm(rj[1],rho)),[Z]+ae)
    return dict(al=al,be=be,DL=DL,DR=DR,AL=AL,AR=AR,RR=RR,marks=cols,rhs=right,
        aa=dleft,bb=dright,mt=mt,my=my,Xi=Xi,ds=(d7,p8,d8),Et=Et,Ey=Ey,sep=sep,chi=chi,cc=cc,
        identity=mixed,audit=[*remainders,*r8,*remainder,*gfull[5:]],d0=d0,d1=d1,
        gam=(ga,gb),nm=norm,sv=sv,mo=lambda t:[pe(p,t)/nz(lam(t))for p in QQ],rows=rows,
        baselines=baselines,donors=donors,gauges=gauges,step=lambda x:pe(F6,x/e)*pe(Xi,x/e)/nz(pe(u["Is"],x)))

def check_one(raw,a,b,leaf):
    xall=leaf["XX"];w=leaf["w"];gl=leaf["gs"]
    tau,e,x8=leaf["box"];F6=raw["F6"]
    f=ninth_residues(raw,tau,e,x8,a,b)
    nz(f["Et"]*f["Ey"]*f["sep"])
    for h in (*f["audit"],*f["identity"],f["chi"]):eq(h)
    for A0, S0 in zip(f["rows"],leaf["rows"]):
        for p,t in zip(A0,S0):eq(p-t)
    tests=pp(hull([I,a,b]),hull([I,a,b]))
    Uold=[der(tests),[Z]+der(tests),tests]
    cand=[11,12,13];alloc=[[pe(r,xall[j])for j in cand]for r in Uold]
    nz(det(alloc))
    ga,gb=f["gam"];nz(f["nm"])
    signs=[]
    def audit(v):
        assert 0 in v and abs(v)<B(".001"),v
    for i in cand:
        x=xall[i];z=x/e;g=gl[i];eq(pe(f["RR"],x));nz(pe(der(f["RR"]),x))
        scale=nz(f["step"](x))
        al=[pe(p,x)for p in f["al"]];be=[pe(p,x)for p in f["be"]]
        ts=f["donors"];d7,p8,d8=f["ds"]
        rj=raw["rj"];jr=raw["jr"];M=raw["U"];lm=raw["lam"]
        r0=[g*z**j-pe(p,z)for j,p in enumerate(rj)]
        p0,p1,d=cram(list(map(list,zip(f["d0"],f["d1"],r0))),
                     [g*pe(p,z)/nz(lm(z))-pe(t,z)for p,t in zip(M,jr)])
        nz(al[0]);eq(al[0]*d-be[0])
        u=pe(f["AL"],x)-d*pe(f["DL"],x)
        v=pe(f["AR"],x)-d*pe(f["DR"],x)
        L0=(z-ts[7])/(ts[6]-ts[7]);L1=(z-ts[6])/(ts[7]-ts[6])
        norm=pe(raw["Is"],x)/nz(pe(F6,z))
        eq((p0*norm-L0*f["mt"]*(d7-d)-L1*f["my"]*p8)/nz(pe(f["Xi"],z))-u)
        eq((p1*norm-L1*f["my"]*(d8-d))/nz(pe(f["Xi"],z))-v)
        donors=[ts[6],ts[7],z]
        rhs=f["sv"](z,g)
        r9=row([a-dot([p0,p1,d],[t**j for t in donors]) for j,a in enumerate(rhs)],ts[:6])+[p0,p1,d]
        for j,v0 in enumerate(rhs):audit(dot(r9,[t**j for t in [*ts,z]])-v0)
        for j,v0 in enumerate(f["mo"](z)):
            audit(dot(r9,[h*t**j for h,t in zip([*f["gauges"],g],[*ts,z])])-g*v0)
        H0=[h/nz(raw["lam"](t/e))for h,t in zip(gl,xall)]
        hs=[]
        for v0,(p,dep,Jf) in zip((H0,[h*x/e for h,x in zip(H0,xall)],[ (x/e)**6 for x in xall]),f["baselines"]):
            rp=cram(alloc,[-w[7]*dep*pe(r,x8)for r in Uold])
            high=dot(r9,[*v0[:8],v0[i]])-pe(Jf,z)-H0[i]*pe(p,z)-rp[i-11]/nz(w[i])
            hs.append(high)
        audit(ga*hs[0]+gb*hs[1]-e**6*f["cc"][2]/f["cc"][1]*hs[2])
        uh=(gb*hs[0]-ga*hs[1])/f["nm"]
        for j,p in enumerate((uh,hs[2]),1):
            eq(p/scale-(al[j]*d-be[j]))
        nz(al[0]*be[1]-al[1]*be[0]);nz(al[0]*be[2]-al[2]*be[0])
        signs.append("".join("+"if h>0 else "-"for h in (uh,hs[2])))
    return signs

for leaf in E["leaves"]:
    result=check_one(leaf["data"],C["a"],C["b"],leaf)
    print("Original projected h and scalar-six signs on all three separated receivers:", " ".join(result))
print("Exact mixed donor determinant, receiver-quadratic residues, and all six independent literal ninth replays.")
print("No ninth on these two fixed scalar-plus-eight rules; moving rules and rank-deficient residuals elsewhere remain open.")
