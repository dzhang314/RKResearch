#!/usr/bin/env python3
from pathlib import Path
from hashlib import sha256
import runpy

D0=Path(__file__).resolve().parents[1]/"dirk14-diffuse-d2-direct-signed-repeated-origin-oriented-eight"
M0=D0/"SHA256SUMS"
assert sha256(M0.read_bytes()).hexdigest()=="fdf4a600ca67fae32a937270f4945ac6ba60dd122b806565ffa146d921cd711e"
for line in M0.read_text().splitlines():
    hh,fn=line.split(maxsplit=1)
    assert sha256((D0/fn).read_bytes()).hexdigest()==hh
P0=runpy.run_path(str(D0/"replay.py"))
for k in ("Ib","Zb","arb","arb_mat","arb_poly","nz","eqz","dot","Pdot","Pvalue","Pprim","Pscale","Ptimes","Psum","audit","contraction"):
    globals()[k]=P0[k]

def poly_hull(tss):
    p=[Ib]
    for x in tss:p=Ptimes(p,[-x,Ib])
    return p
def plfit(ts,u):
    rs=[Zb]
    for i,(x,g) in enumerate(zip(ts,u)):
        H=poly_hull([z for j,z in enumerate(ts)if j!=i])
        rs=Psum(rs,Pscale(H,g/nz(Pvalue(H,x))))
    return rs
def bas_rows(ys):
    return [Pscale(p,1/nz(Pvalue(p,y)))for p,y in
        zip([poly_hull([x for j,x in enumerate(ys)if i!=j])for i in range(len(ys))],ys)]
def evalrow(xs,mom):
    return [dot(x,mom)for x in bas_rows(xs)]
def cramm(A,b):
    n=len(A)
    da=nz(arb_mat(A).det())
    return [arb_mat([[b[i] if k==j else A[i][k]for k in range(n)]for i in range(n)]).det()/da for j in range(n)]
def primitive_int(p):
    return dot(p,[Ib/(j+1)for j in range(len(p))])
def test9(point):
    a,b,O,xN,w,Hs,F,U=point
    YY=O["zz"]
    eta=xN[1]
    ZN=[x/nz(eta)for x in xN]
    for u,v in zip(YY,ZN):eqz(u-v)
    g=[*O["g"],*[h0*Pvalue(O["lax"],z)/nz(w0)for h0,w0,z in zip(Hs[8:],w[8:],ZN[8:])]]
    h=[H/nz(w0)for H,w0 in zip(Hs,w)]
    Pn,F5,R=O["Pn"],poly_hull(YY[:5]),O["Rg"]
    dt=O["Dt"];dy=O["Dy"]
    e=g[5]
    d0=[e,dt,dy]
    Qh=[h,[z**4*h0 for z,h0 in zip(ZN,h)]]
    pbas=[]
    for f in Qh:
        bas=plfit(YY[1:7],[dot(f,aa)/nz(h[i])for i,aa in enumerate(O["A"])if 1<=i<7])
        dx=dot(f,O["A"][7])-h[7]*Pvalue(bas,YY[7])
        al=cramm([[q(x)for x in xN[8:11]]for q in U],[-dx*w[7]*q(xN[7])for q in U])
        pbas.append((bas,al))
        for q in U:
            eqz(sum(w[i]*(dot(f,O["A"][i])-h[i]*Pvalue(bas,YY[i]))*q(xN[i])for i in range(8))+
                dot(al,[q(x)for x in xN[8:11]]))
    J=[arb_poly(p)for p in O["J"]]
    xa,xb=[p(a)for p in J[5:8]],[p(b)for p in J[5:8]]
    cc=[xa[(j+1)%3]*xb[(j+2)%3]-xa[(j+2)%3]*xb[(j+1)%3]for j in range(3)]
    pp,rm=divmod(sum((c*p for c,p in zip(cc,J[5:8])),arb_poly()),arb_poly([a*b,-a-b,Ib]))
    for z in rm.coeffs():eqz(z)
    pstar=arb_poly([Zb,Ib])*pp
    gamma=plfit(ZN[1:6],[pstar(x)/nz(h0)for x,h0 in zip(xN[1:6],h[1:6])])
    for y,x,hi in zip(ZN[:11],xN[:11],h[:11]):
        eqz(hi*Pvalue(gamma,y)-pstar(x))
    ga4=gamma[4]
    pv=-O["lax"][0]/nz(O["lax"][1])
    ga0=Pvalue(gamma,pv)-ga4*pv**4
    assert ga0**2+ga4**2>0
    G6=eta**6*cc[2]
    out=[]
    for k in range(8,11):
        z=ZN[k];g0=g[k];d=g0-Pvalue(R,z);nz(d)
        f1=Pvalue(Pprim([Zb]+R),z)/nz(Pvalue(R,z))
        f2=Pvalue(Pprim([Zb, Zb]+R),z)/nz(Pvalue(R,z))
        Sp=lambda f:Pvalue(Pprim(f),z)+g0*Pvalue(Pdot(Pn,f),z)/nz(Pvalue(O["lax"],z))
        ts=[YY[6],YY[7],z];ds=[dt,dy,d]
        C=[[t*dd for t,dd in zip(ts,ds)],[t*t*dd for t,dd in zip(ts,ds)],[Pvalue(F5,t)for t in ts]]
        alpha=cramm(C,[d*f1,d*f2,Sp(F5)])
        oo=((Pvalue(Pprim(R),z)/nz(Pvalue(R,z)))*d-dot(alpha,ds))/nz(e)
        m=[z**(j+1)/(j+1)+g0*Pvalue(p,z)/nz(Pvalue(O["lax"],z))-dot(alpha,[t**j for t in ts])
           for j,p in enumerate(Pn[:5])]
        aa=evalrow(YY[:5],m);aa[0]-=oo
        row=[*aa,oo,*alpha]
        nodes=[*YY,z];wg=[*g[:8],g0]
        for j,p in enumerate(Pn[:6]):
            eqz(dot(row,[x**j for x in nodes])-z**(j+1)/(j+1)-g0*Pvalue(p,z)/nz(Pvalue(O["lax"],z)))
        for j,p in enumerate(O["marks"]):
            eqz(dot(row,[gg*x**j for x,gg in zip(nodes,wg)])-g0*Pvalue(p,z)/nz(Pvalue(O["lax"],z)))
        ixs=[*range(8),k]
        raw=[eta*w[k]*s/nz(w[i]) for i,s in zip(ixs,row)]
        for j,p in enumerate(Pn[:6]):
            inputs=[w[i]*ZN[i]**j for i in ixs]
            eqz(dot(raw,inputs)-eta*(w[k]*z**(j+1)/(j+1)+Hs[k]*Pvalue(p,z)))
        for j,p in enumerate(O["marks"]):
            inputs=[w[i]*g[i]*ZN[i]**j for i in ixs]
            eqz(dot(raw,inputs)-eta*Hs[k]*Pvalue(p,z))
        D6=dot(row,[x**6 for x in nodes])-z**7/7-g0*Pvalue(Pn[6],z)/nz(Pvalue(O["lax"],z))
        eqz(dot(raw,[w[i]*ZN[i]**6 for i in ixs])
            -eta*(w[k]*z**7/7+Hs[k]*Pvalue(Pn[6],z)+w[k]*D6))
        dd=[]
        for f,(pp,al) in zip(Qh,pbas):
            dd.append(dot(row,[*f[:8],f[k]])-(h[k]*Pvalue(pp,z)+al[k-8]/nz(w[k])))
        eqz(ga0*dd[0]+ga4*dd[1]-G6*D6)
        proj=(ga4*dd[0]-ga0*dd[1])/(ga0**2+ga4**2)
        out.append((k,xN[k],D6,*dd,proj))
    return out,ga0,ga4,G6

if __name__=="__main__":
    results,g0,g4,g6=test9(audit(contraction()))
    assert len(results)==3 and 0 not in g6 and 0 not in g4
    for (k,x,D6,h0,h4,hp),(a,b,c,d,e,f) in zip(results,(
        (".6006",".6008","13.67","13.69","-790000000","-789000000"),
        (".7927",".7929","9.26","9.28","-531000000","-530000000"),
        (".9346",".9348","19.74","19.76","-1122000000","-1121000000"))):
        assert arb(a)<x<arb(b) and arb(c)<D6<arb(d) and arb(e)<hp<arb(f)
        assert h0<0 and h4>0
    print("Every one of the three literal ninth low squares is live and passes its nine original raw reads.")
    print("All three independent scalar-six residuals are strictly positive; all projective H residuals are strictly negative.")
    print("The exact paired high relation is re-enclosed; this excludes a projected ninth only at the fixed oriented eight.")
