"""Dependent eta-only-w release of the first raw contact, with physical high modes."""
from hashlib import sha256
from os import environ
from pathlib import Path
import sys

R=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
P=R/"erk12-f15-rough-w-first-old-contact-nineteen-ten"
pin=(P/"MANIFEST.sha256").read_bytes()
assert sha256(pin).hexdigest()=="758eadd3b28388c356112a16c911a965d93a38ba227b54a63eb4d51b645ad017"
for line in pin.decode().splitlines():
    h,name=line.split()
    assert sha256((P/name).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
from contact import add,card,det2,det3,dot,I,jacs,mul,nodal,prim,scale,sol2,solve,val
sys.path.pop(0)

def compact(p,n,zero):
    return list(p)+[zero]*(n-len(p))

def geom(t,o,h,e,z,eps,alpha,extra=False):
    rs,u,x0,y0,b,w,theta=t
    a=u+eps
    zz=o*0
    old=[zz,rs,u,x0,y0,h,e,z,w]
    raw=[a,b,w,o]
    K5=nodal(old[:5]);K9=nodal(old)
    A=o-a;B=o-b;S=o-w
    m0=I(mul([o,-o],K9),o,o)
    Awt=alpha; Wwt=o/7
    Ka,Kb=val(K9,a),val(K9,b)
    Bwt=I(mul(K9,nodal([a,o])),o,o)/(Kb*(b-a)*(b-o))
    Ewt=I(mul(K9,nodal([a,b])),o,o)/(val(K9,o)*(o-a)*(o-b))
    lam=[Awt,Bwt,Wwt,Ewt]
    Mwa=A*A*(3*B-2*A)/(2*B*S)
    Mwb=B*B/(2*S)
    Mba=A*A*(A-B)/(B*B)
    na,nb=Awt/Wwt*Mwa,Bwt/Wwt*Mwb
    X=na*Ka+nb*Kb
    v0=-X/((b-a)*na);v1=X/((b-a)*nb)
    gamma=a-Ka/v0
    tau=-B/(3*B-2*A)
    sig=tau*(gamma-a)
    T=[o,-o]
    W=mul(K9,nodal([b,o]))
    W12=mul(W,[-a,o])
    e12=-I(W12,o,o)
    e13=(sum(old)+a+b+o)*e12-I([zz]+W12,o,o)
    l7=K9[8]+gamma
    J=jacs(o)
    J.append(add(mul([-o/2,o],J[6]),scale(J[5],-o*9513504/154594440)))
    H=lambda p:Awt*A*v0*val(p,a)+Bwt*B*v1*val(p,b)
    vis=add(add(add(J[7],scale(J[6],l7+7*o/2)),
               scale(J[4],582120*(H(J[4])-(3-l7)*e12+e13))),
               scale(J[3],35280*(H(J[3])+e12)))
    for i,j in enumerate((6,120,2100)):
        vis=add(vis,scale(J[i],j*H(J[i])))
    s,x,y=u/rs,x0/rs,y0/rs
    K3=nodal([zz,o,s])
    LM=[[I([zz]*j+K3,v,o)for j in range(3)] for v in (o,s,x)]
    def pb(p):
        return mul(K3,solve(LM,[c*val(p,c)/rs for c in old[1:4]])[0])
    pi,pv=pb(J[5]),pb(vis)
    th=theta
    aa=(12*th**2-45*th+40)/(15*(th-2)**2)
    bb=2/th
    sc=th*aa
    fac=(sc-2)**2*(3*sc*sc+3*sc+2)/16
    def ln(p):
        return sum(v*sum(aa**j*bb**(i-1-j)for j in range(i))/th for i,v in enumerate(p)if i)-fac*val(p,bb)
    def last(r,P):return rs*I(r,y,o)-y0*val(P,y0)
    ky=last(pi,J[5])/val(pi,x)
    low=[ln(pi),ln(pv),last(pv,vis)-ky*val(pv,x)]
    U=[card(raw,i)for i in (0,1,2)]
    C=mul(T,nodal([a,b]))
    NF=add(scale(U[0],na/Awt),scale(U[1],nb/Bwt))
    AF=scale(U[0],o/Awt)
    E=lambda p:I(mul(C,p),o,o)
    F=lambda p:I(mul(NF,p),o,o)
    G=lambda p:I(mul(AF,p),o,o)-v0*p[8]
    PO=[compact(prim([zz]*i+K5,o),9,zz)for i in range(3)]
    PO.append(add(prim([zz]*3+K5,o),scale(K9,-o/9))[:-1])
    PO=[compact(p,9,zz) for p in PO]
    cs=[card(old,i)for i in (6,7,8)]
    Es=[E(p)for p in cs];Fs=[F(p)for p in cs];Gs=[G(p)for p in cs]
    me,vd=solve([[o,o,o],[h,e,z],[h*h,e*e,z*z]],[E(p)for p in PO[:3]])
    kz=me[2]/Es[2]
    fz=kz*Fs[2]
    fe=(F(PO[1])-z*fz-h*(F(PO[0])-fz))/(e-h)
    fh=F(PO[0])-fe-fz
    (ze,ke),ed=sol2([Es[1],Fs[1]],[Es[2],Fs[2]],[me[1],fe])
    (eh,zh,kh),hd=solve([Es,Fs,Gs],[me[0],fh,G(PO[0])-Gs[1]*ze-Gs[2]*(ke+kz)])
    LL=[add(add(add(p,scale(cs[0],-eh*h**i)),scale(cs[1],-zh*h**i-ze*e**i)),
            scale(cs[2],-kh*h**i-ke*e**i-kz*z**i))for i,p in enumerate(PO)]
    k0=l7-K5[4]
    RR=add(LL[3],scale(LL[2],k0))
    extra_g=l7/8-K9[8]/9
    high=[F(LL[2]),G(LL[1]),F(RR)+(o/9-tau)*X,G(RR)+v0*extra_g+Ka/9]
    if not extra:return low+high
    Pstar=nodal(old[:-1]);Gstar=add(prim(Pstar,o),scale(K9,-o/9))[:-1]
    v=[v0,v1,zz]
    pure=[mul(nodal(raw),f)for f in LL]
    def quad(f):
        fs=f+[zz]*(13-len(f))
        return I(f,o,o)+fs[12]*e12
    return low+high,dict(t=t,old=old,raw=raw,lam=lam,K9=K9,K5=K5,e12=e12,e13=e13,v=v,m0=m0,
        m=[Mwa,Mwb,Mba],tau=tau,sig=sig,gamma=gamma,theta=theta,s=s,visible=(v0,v1),ky=ky,pLo=[[zz]+J[5],[zz]+vis],pSrc=[pi,pv],
        LP=LL,htaps=[eh,zh,ze,kh,ke,kz],Cstar=E(Gstar),d3=Bwt*v1*B**3*(A-B)**2/(4*(3*B-2*A))+13*e12/36,
        nodal=I(W,o,o)-Awt*Ka*(a-b)*(a-o),guards=[vd,ed,hd,Es[2],na,nb,Kb,X,v0,v1,val(K9,o),A,B,S,3*B-2*A,
                Awt,Bwt,Wwt,Ewt,rs,theta,theta-2,sc-2,det3(LM),val(pi,x),
                det2([val(pi,x),val(pi,y)],[val(pv,x),val(pv,y)]),kz],
        quartic=[quad(p)for p in pure],k0=k0,l7=l7)
