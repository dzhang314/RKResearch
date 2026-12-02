#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import runpy

R=Path(__file__).resolve().parents[1]
D0=R/"dirk14-diffuse-d2-direct-signed-degree-five-full-donor-deflation"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="b9859c80968a22890ab27d85dced6b3296ab306a4da432be60aa54fcc0b7093c"
for line in M0.read_text().splitlines():
    h0,f0=line.split(maxsplit=1)
    assert sha256((D0/f0).read_bytes()).hexdigest()==h0
with redirect_stdout(StringIO()) as cap:
    P=runpy.run_path(str(D0/"replay.py"))
assert cap.getvalue()==(D0/"expected.txt").read_text()
for n0 in ("A","B","Z","I","D","ev","pd","pe","pp","pm","psub","der","hull","dot","fit","row",
           "jacs","norms","det","nz","eq","t6","tau","d7","y","eta","a","b","o","xa","g",
           "ii","yy","rj","jr","U","ys0","high","JHi","full_out","s2","cram"):
    globals()[n0]=P[n0]

def residual_circuit8(S,zero,one,oldA,oldB,polynomials,norm):
    # Full paid-eight saturated true ninth equations. No physical collision claim.
    J6=polynomials[6]
    def primitive(p):return [zero]+[c*one/(m+1)for m,c in enumerate(p)]
    def sum_pol(terms):
        z=[zero]
        for term in terms:z=A["pai"](z,term)
        return z
    def div(p,q,t,others):
        v,r=pd(p,q)
        u,k=pd(v,others)
        return pe(u,t),r,k
    def allv(t,tt,d,y,eta,x,extra=False):
        ys,gs,rows,F6,rj,jr,rho,g7,s,q,ll,PP,QQ,U,rem,d6,sev=S(t,tt,d)
        rows=rows[:]
        lam=lambda p:pe(ll,p)
        csc=lambda z,g:[z**(m+1)/(m+1)+g*pe(p,z)/lam(z)for m,p in enumerate(PP)]
        proper=[*ys[1:],tt,y]
        lp=der(hull(proper))
        V=[z*lam(z)*pe(J6,eta*z)/pe(lp,z)for z in proper]
        den=sum(c/k for c,k in zip(V,[*gs[1:],g7]))
        g8=-V[-1]/den
        dt=[tt,y];dg=[g7,g8]
        d0,d1=[[g*z**j-pe(r,z)for j,r in enumerate(rj)]for z,g in zip(dt,dg)]
        rhs=[g8*pe(p,y)/lam(y)-pe(k,y)for p,k in zip(U,jr)]
        delta8=det([d0,d1,rhs])
        e0=d0[1]-rho*d0[0];e1=d1[1]-rho*d1[0]
        E=rhs[1]-rho*rhs[0];Bv=rhs[2]-rho*rhs[1]
        p8,d8=(y*E-Bv)/((y-tt)*e0),(Bv-tt*E)/((y-tt)*e1)
        rows.append(row([v-d*tt**j for j,v in enumerate(csc(tt,g7))],ys)+[d])
        rows.append(row([v-p8*tt**j-d8*y**j for j,v in enumerate(csc(y,g8))],ys)+[p8,d8])
        yall=[*ys,tt,y];gall=[*gs,g7,g8];zs=[eta*u for u in proper]
        Hp=hull(zs);dp=der(Hp)
        c=[-z*lam(u)/(g*pe(dp,z))for z,u,g in zip(zs,proper,gall[1:])]
        cs=[sum(c0*pe(p,z)for c0,z in zip(c,zs))/mu for p,mu in zip(polynomials,norm)]
        T=sum_pol(pm(p,w)for p,w in zip(polynomials[:6],cs))
        K=one/T[5]
        AB=hull([oldA,oldB]);B3=pp(AB,[-one,one])
        if x is None:
            rx,rr=pd(pm(T,K),AB)
            return [100*delta8,K*pe(T,oldA),K*pe(T,oldB)],dict(
                T=T,R=rx,y=y,ys=yall,physical=zs,s=s,q=q,gall=gall,K=K,H=Hp,
                O=pp([zero,-K,K],pp(Hp,T)),p8=p8,d8=d8,piv=(y-tt)*e0*e1,lam=lam,eta=eta)
        O=pp([zero,-K,K],pp(Hp,T))
        Is=[sum(O[m]*one/(m-j) for m in range(j+1,len(O))) for j in range(len(O)-1)]
        Iy=[c*eta**j for j,c in enumerate(Is)]
        z=x/eta
        rx,rr=pd(pm(T,K),AB)
        Rv=[[u for u in der(B3)],[zero]+der(B3),B3]
        Mp=[pd(p,rx)[1]if len(p)>=len(rx)else p+[zero]*(3-len(p))for p in Rv]
        cf=cram(Mp,[zero,3*one,one])
        Mt=pe(Iy,tt)/pe(F6,tt);My=pe(Iy,y)/pe(F6,y)
        C0=eta*My/(y-tt)*dot(cf,[rx[1]+rx[2]*x+x*x,rx[2]+x,one])
        Q8=hull(dt);tv=[]
        d9x=[];A9x=[];Mrem=[]
        for j,r in enumerate(rj):
            k,rm,lk=div(psub([zero]*(j+1)+pm(ll,K*eta),pp(Iy,r)),F6,z,Q8)
            d9x.append(k);Mrem.extend(rm)
            tv.extend([pe(lk,tt)-Mt*d0[j],pe(lk,y)-My*d1[j]])
            k,rm,lk=div(psub([zero]+pm(U[j],K*eta),pp(Iy,jr[j])),F6,z,Q8)
            A9x.append(k);Mrem.extend(rm)
            tv.extend([pe(lk,tt)-Mt*d*d0[j],pe(lk,y)-My*(p8*d0[j]+d8*d1[j])])
        M=list(map(list,zip(d0,d1,d9x)))
        n=cram(M,A9x)
        ha=[g/lam(i)for g,i in zip(gall,yall)]
        f6=[v**6 for v in yall]
        debts=[];Hrem=[]
        for f,Jf in ((ha,[zero]),(f6,[zero]*7+[one/7])):
            Bf=fit([(dot(rows[i],f[:i+1])-pe(Jf,yall[i]))/ha[i]for i in range(1,7)],yall[1:7])
            rf=fit(f[:6],ys)
            d8f=dot(rows[7],f)-pe(Jf,y)-ha[7]*pe(Bf,y)
            up=psub(sum_pol(pm(p,k)for p,k in zip(PP,rf)),Bf)
            up=psub(pp(Iy,psub(primitive(rf),Jf)),[zero]+pm(up,-K*eta))
            af,bf=f[6]-pe(rf,tt),f[7]-pe(rf,y)
            uf,rm,lk=div(up,F6,z,Q8);Hrem.extend(rm)
            tv.extend([pe(lk,tt)+Mt*d*af,pe(lk,y)-My*(d8f-p8*af-d8*bf)])
            if f is ha:
                vf,rm,lk=div(psub([zero,K*eta],pp(Iy,rf)),F6,z,Q8);Hrem.extend(rm)
            else:
                ad,lk=pd(Iy,Q8);vf=pe(ad,z) # Y^6-r_f = F6
            tv.extend([pe(lk,tt)-Mt*af,pe(lk,y)-My*bf])
            debts.append(dot(n,[af,bf,vf])+uf+d8f*C0)
        res=[100*delta8,K*pe(T,oldA),K*pe(T,oldB),K*pe(T,x),*debts]
        if extra:
            return res,dict(eta=eta,ys=yall,zs=zs,gall=gall,T=T,K=K,O=O,q=q,s=s,
                rr=rr,rem=rem,sev=sev,cs6=cs[6],M=M,D=det(M),Mp=Mp,allocation=det(Mp),
                markrem=Mrem,highrem=Hrem,toprem=tv,y=z,cf=cf,n=n,F6=F6,I=Is,
                h8=p8,d8=d8,ds=d,piv=(y-tt)*e0*e1,height_den=den,lam=lam)
        return res
    return allv
def cram(M,H):
    p=det(M)
    return [det([[H[i]if j==k else M[i][j]for j in range(3)]for i in range(3)])/p for k in range(3)]


mov8=residual_circuit8(s2,Z,I,a,b,jacs,norms)
for k,j in enumerate(ii[8:]):
    x=xa[j];z=yy[j];g9=g[j]
    vals,data=mov8(t6,tau,d7,y,eta,x,extra=True)
    for t in (*vals[:4],*data["markrem"],*data["highrem"],*data["toprem"],*data["rr"],data["cs6"]):eq(t)
    Q8=nz((z-tau)*(z-y))
    den=nz(pe(data["I"],x));F0=nz(pe(data["F6"],z))
    M0=pe(data["I"],eta*tau)/nz(pe(data["F6"],tau))
    M1=pe(data["I"],eta*y)/nz(pe(data["F6"],y))
    d=data["n"][2]
    tilt0=(z-y)/(tau-y)*M0*(d7-d)+(z-tau)/(y-tau)*M1*o["p8"]
    tilt1=(z-tau)/(y-tau)*M1*(o["d8"]-d)
    p0=F0*(tilt0+Q8*data["n"][0])/den
    p1=F0*(tilt1+Q8*data["n"][1])/den
    xs=[tau,y,z];g0=[g[6],g[7],g9]
    E0=[[u*v**m-pe(p,v)for u,v in zip(g0,xs)]for m,p in enumerate(rj)]
    v=A["solve"](E0,[g9*pe(p,z)/o["lam"](z)-pe(t,z)for p,t in zip(U,jr)])
    for r,t in zip(v,(p0,p1,d)):eq(r-t)
    eq(det(E0)-data["D"]*F0*Q8/den);nz(data["D"]);nz(data["allocation"])
    nr=row([q-dot(v,[t**m for t in xs])for m,q in enumerate(o["sva"](z,g9))],ys0)+v
    for m,(f,J,tar) in enumerate(zip(high[:2],JHi,full_out)):
        eq(F0*Q8*vals[4+m]/den-(dot(nr,[*f[:8],f[j]])-J(z)-tar[k+8]))
print("Complete two-extra-donor deflation: all literal ninth taps and six original high comparisons replay independently.")
print("The projected correction has no eighth receiver-pole denominator after cancellation. Physical coincidences remain unasserted.")
