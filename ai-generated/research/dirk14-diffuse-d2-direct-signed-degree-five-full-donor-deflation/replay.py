#!/usr/bin/env python3
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from types import FunctionType
import runpy
from flint import arb_mat

R=Path(__file__).resolve().parents[1]
D0=R/"dirk14-diffuse-d2-direct-signed-degree-five-exterior-fixed-ninth"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="57c09d1c9adb30f556bfdcd828ea4dd0a407ccfd5acc9088d99337943f94789d"
for l in M0.read_text().splitlines():
    h0,f0=l.split(maxsplit=1)
    assert sha256((D0/f0).read_bytes()).hexdigest()==h0
with redirect_stdout(StringIO()) as cap:
    P=runpy.run_path(str(D0/"replay.py"))
assert cap.getvalue()==(D0/"expected.txt").read_text()
for n0 in ("A","S0","lo0","sc0","B","Z","I","D","ev","pd","pe","pp","pm","psub","der","hull","dot","fit","row",
           "jacs","norms","det","nz","eq","t6","tau","d7","y","eta","a","b","o","xa","g"):
    globals()[n0]=P["V"][n0]
for n0 in ("ii","yy","rj","jr","U","ys0","high","JHi","full_out"):
    globals()[n0]=P[n0]

def residual_circuit(S,zero,one,oldA,oldB,polynomials,norm):
    # F6-saturated true ninth equations. No claimed row at a collision.
    J6=polynomials[6]
    def primitive(p):return [zero]+[c*one/(m+1)for m,c in enumerate(p)]
    def sum_pol(terms):
        z=[zero]
        for term in terms:z=A["pai"](z,term)
        return z
    def div(p,q,t):
        v,r=pd(p,q)
        return pe(v,t),r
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
        O=pp([zero,-K,K],pp(Hp,T))
        Is=[sum(O[m]*one/(m-j) for m in range(j+1,len(O))) for j in range(len(O)-1)]
        Iy=[c*eta**j for j,c in enumerate(Is)]
        z=x/eta
        rx,rr=pd(pm(T,K),AB)
        Rv=[[u for u in der(B3)],[zero]+der(B3),B3]
        Mp=[pd(p,rx)[1]if len(p)>=len(rx)else p+[zero]*(3-len(p))for p in Rv]
        cf=cram(Mp,[pe(p,zs[-1])for p in Rv])
        C0=eta**6*pe(B3,zs[-1])*(x-zs[-2])*(x-zs[-1])*dot(cf,[rx[1]+rx[2]*x+x*x,rx[2]+x,one])
        d9x=[];A9x=[];Mrem=[]
        for j,r in enumerate(rj):
            k,rm=div(psub([zero]*(j+1)+pm(ll,K*eta),pp(Iy,r)),F6,z)
            d9x.append(k);Mrem.extend(rm)
            k,rm=div(psub([zero]+pm(U[j],K*eta),pp(Iy,jr[j])),F6,z)
            A9x.append(k);Mrem.extend(rm)
        M=list(map(list,zip(d0,d1,d9x)))
        n=cram(M,A9x)
        ha=[g/lam(i)for g,i in zip(gall,yall)]
        f6=[v**6 for v in yall]
        w8=pe(Is,zs[-1])/pe(der(O),zs[-1])
        debts=[];Hrem=[]
        for f,Jf in ((ha,[zero]),(f6,[zero]*7+[one/7])):
            Bf=fit([(dot(rows[i],f[:i+1])-pe(Jf,yall[i]))/ha[i]for i in range(1,7)],yall[1:7])
            rf=fit(f[:6],ys)
            d8f=dot(rows[7],f)-pe(Jf,y)-ha[7]*pe(Bf,y)
            up=psub(sum_pol(pm(p,k)for p,k in zip(PP,rf)),Bf)
            up=psub(pp(Iy,psub(primitive(rf),Jf)),[zero]+pm(up,-K*eta))
            uf,rm=div(up,F6,z);Hrem.extend(rm)
            if f is ha:
                vf,rm=div(psub([zero,K*eta],pp(Iy,rf)),F6,z);Hrem.extend(rm)
            else:vf=pe(Iy,z) # Y^6-r_f = F6
            debts.append(dot(n,[f[6]-pe(rf,tt),f[7]-pe(rf,y),vf])+uf+w8*d8f*C0)
        res=[100*delta8,K*pe(T,oldA),K*pe(T,oldB),K*pe(T,x),*debts]
        if extra:
            return res,dict(eta=eta,ys=yall,zs=zs,gall=gall,T=T,K=K,O=O,q=q,s=s,
                rr=rr,rem=rem,sev=sev,cs6=cs[6],M=M,D=det(M),Mp=Mp,allocation=det(Mp),
                markrem=Mrem,highrem=Hrem,y=z,cf=cf,n=n,F6=F6,I=Is,
                h8=p8,d8=d8,ds=d,piv=(y-tt)*e0*e1,height_den=den,lam=lam)
        return res
    return allv
def cram(M,H):
    p=det(M)
    return [det([[H[i]if j==k else M[i][j]for j in range(3)]for i in range(3)])/p for k in range(3)]

def sixth_exc(c,b,a0,l,r0):
    d=b*b-4*a0*c
    assert ev(d)>0
    # Pick only after verifying the original algebraic branch's derivative.
    x=(-b+sg6*d.sqrt())/(2*a0)
    nz(ev(a0));nz(ev(x))
    return x
def six_sign(c,b,a0,l,r0):
    global sg6
    g= S0["quad"](c,b,a0,"2.2017","2.2019")
    sg6=1 if 2*a0*g+b>0 else -1
    nz(2*a0*g+b)
    return g
lo1=FunctionType(lo0.__code__,{**lo0.__globals__,"quad":six_sign})
lo1(t6)
assert sg6==1
lo2=FunctionType(lo0.__code__,{**lo0.__globals__,"quad":sixth_exc})
s2=FunctionType(sc0.__code__,{**sc0.__globals__,"low":lo2})
mov=residual_circuit(s2,Z,I,a,b,jacs,norms)

for k,j in enumerate(ii[8:]):
    x=xa[j];z=yy[j];g9=g[j]
    r0,p0=mov(t6,tau,d7,y,eta,x,extra=True)
    for u in (*r0[:4],*p0["markrem"],*p0["highrem"],*p0["rr"],p0["cs6"]):eq(u)
    fac=nz(pe(p0["F6"],z))/nz(pe(p0["I"],x))
    nz(p0["D"]);nz(p0["allocation"])
    ds=[tau,y,z];hc=[g[6],g[7],g9]
    E0=[[c*t**m-pe(p,t)for t,c in zip(ds,hc)]for m,p in enumerate(rj)]
    n=A["solve"](E0,[g9*pe(p,z)/o["lam"](z)-pe(u,z)for p,u in zip(U,jr)])
    rr=row([s0-dot(n,[v**m for v in ds])for m,s0 in enumerate(o["sva"](z,g9))],ys0)+n
    for m,(f0,J0,tar) in enumerate(zip(high,JHi,full_out)):
        if m<2:eq(fac*r0[4+m]-(dot(rr,[*f0[:8],f0[j]])-J0(z)-tar[8+k]))
    aux=mov(*[D(p,[I if i==l else Z for l in range(6)])for i,p in enumerate([t6,tau,d7,y,eta,x])])
    A1=arb_mat([[p.d[i]for i in range(2,6)]for p in aux[:4]])
    A2=arb_mat([[p.d[i]for i in range(2)]for p in aux[:4]])
    A3=arb_mat([[p.d[i]for i in range(2,6)]for p in aux[4:]])
    A4=arb_mat([[p.d[i]for i in range(2)]for p in aux[4:]])
    nz(A1.det())
    Sch=A4-A3*A1.inv()*A2
    l,h=(("1.06e-14","1.07e-14"),("3.05e-14","3.06e-14"),("4.90e-12","4.92e-12"))[k]
    assert B(l)<Sch.det()<B(h)
print("Exact full-six-donor deflation and outward original action agreement at all three separated receiver choices.")
print("All three fixed low-equation Jacobians and the two-control Schur determinants are live; genuine local freedom of the two normalized ninth debts.")
print("No new common high root, no interpretation of a confluent row, and no upper-bound claim.")
