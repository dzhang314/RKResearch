"""Second raw clock is an actual old contact; two-live physical original first adjoint."""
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


def rawcoef(a,b,w,o):
    A=o-a;B=o-b;S=o-w
    Mba=A*A*(3*S-2*A)/(6*B*(S-B))
    Mwa=A*A*(2*A-3*B)/(6*S*(S-B))
    Mwb=B*B/(2*S)+S*Mwa/(2*Mba)
    return Mba,Mwa,Mwb

def entrance(t,o):
    rs,b,x,y,a,h,w,theta=t
    K5=nodal([0,rs,b,x,y])
    R=mul(K5,[-h,o])
    rc=[a,b,w,o]
    Mba,Mwa,_=rawcoef(a,b,w,o)
    E=add(scale(card(rc,1),Mwa/Mba),scale(card(rc,2),-o))
    co=[]
    for j in range(3):
        S=[o*0]*j+R
        K=mul(S,[-w,o])
        G=add(prim(S,o),scale(K,-o/9))
        co.append([I(mul(K,nodal([a,o])),o,o),I(mul(E,G),o,o)])
    f,d=sol2(co[0],co[1],[-v for v in co[2]])
    return f+[o],d

def geom(t,o,e,z,extra=False):
    rs,b,x0,y0,a,h,w,theta=t
    Z=o*0
    old=[Z,rs,b,x0,y0,h,e,z,w]
    raw=[a,b,w,o]
    K5=nodal(old[:5]);K9=nodal(old)
    A=o-a;B=o-b;S=o-w
    m0=I(mul([o,-o],K9),o,o)
    La=m0/(A*val(K9,a));Lb=o/10;Lw=o/7
    L1=I(mul(K9,[-a,o]),o,o)/(val(K9,o)*(o-a))
    lam=[La,Lb,Lw,L1]
    Mba,Mwa,Mwb=rawcoef(a,b,w,o)
    Nba=La*Mba/Lb
    ds3=La*A*A*((B+S)*A/3-B*S/2-A*A/4)
    W=mul(K9,nodal([a,o]))
    e12=-I([Z]+W,o,o)
    e13=(sum(old)+a+o)*e12-I([Z,Z]+W,o,o)
    va=-13*e12/(36*ds3)
    eff=a-val(K9,a)/va
    Cas=[card(raw,j)for j in range(4)]
    Eb=scale(Cas[1],o/Lb)
    E=add(scale(Cas[1],Mwa/Mba),scale(Cas[2],-o))
    F=lambda f:I(mul(Eb,f),o,o)
    R=lambda f:I(mul(E,f),o,o)
    P=mul(K5,nodal([h,e]))
    G=add(prim(nodal(old[:-1]),o),scale(K9,-o/9))[:-1]
    FP=F(prim(P,o))
    mark=w+(Nba*va-F(G))/FP
    l7=K9[8]+mark
    J=jacs(o)
    J.append(add(mul([-o/2,o],J[6]),scale(J[5],-o*9513504/154594440)))
    V=lambda p:La*A*va*val(p,a)
    vis=add(add(add(J[7],scale(J[6],l7+7*o/2)),
               scale(J[4],582120*(V(J[4])-(3-l7)*e12+e13))),
            scale(J[3],35280*(V(J[3])+e12)))
    for j,k in enumerate((6,120,2100)):
        vis=add(vis,scale(J[j],k*V(J[j])))
    s,x,y=b/rs,x0/rs,y0/rs
    K3=nodal([Z,o,s])
    H=[[I([Z]*j+K3,v,o)for j in range(3)]for v in (o,s,x)]
    def pb(p):
        return mul(K3,solve(H,[c*val(p,c)/rs for c in old[1:4]])[0])
    pi,pv=pb(J[5]),pb(vis)
    aa=(12*theta**2-45*theta+40)/(15*(theta-2)**2)
    bb=2/theta
    q=theta*aa
    def norm(p):
        return (val(p[1:],aa)-theta*q*q*(3*q*q-15*q+20)*val(p,bb)/16)/(q-2)
    def last(p,P):
        return rs*I(p,y,o)-y0*val(P,y0)
    ky=last(pi,J[5])/val(pi,x)
    low=[norm(pi),norm(pv),last(pv,vis)-ky*val(pv,x)]
    if not extra:return low
    bare=[prim([Z]*j+K5,o)for j in range(4)]
    bare[3]=add(bare[3],scale(K9,-o/9))[:-1]
    cz=card(old,7);cw=card(old,8)
    Fz=F(cz);Rw=R(cw);Rz=R(cz)
    (f_h,f_e),ds=sol2([o,h],[o,e],[F(bare[i])for i in (0,1)])
    z_h,z_e=f_h/Fz,f_e/Fz
    ans,dv=solve([[o,o,o],[h,e,z],[h*h,e*e,z*z]],[R(p)for p in bare[:3]])
    w_h,w_e,w_z=(ans[0]-Rz*z_h)/Rw,(ans[1]-Rz*z_e)/Rw,ans[2]/Rw
    LS=[add(add(p,scale(cz,-z_h*h**i-z_e*e**i)),scale(cw,-w_h*h**i-w_e*e**i-w_z*z**i))
        for i,p in enumerate(bare)]
    return low,dict(old=old,raw=raw,lam=lam,K5=K5,K9=K9,v=[va,Z,Z],l7=l7,mark=mark,eff=eff,eps=[e12,e13],
        d3a=ds3,m=[Mwa,Mwb,Mba],h=h,e=e,z=z,theta=theta,s=s,ky=ky,pLo=[[Z]+J[5],[Z]+vis],pSrc=[pi,pv],
        Jw=val(J[5],w),LP=LS,htaps=[Z,z_h,z_e,w_h,w_e,w_z],
        guard=[La,L1,ds3,e12,FP,Fz,Rw,ds,dv,theta,theta-2,q,q-2,va,ky,
               det3(H),val(pi,x),det2([val(pi,x),val(pi,y)],[val(pv,x),val(pv,y)]),
               A,B,S,Mba,Mwa,Mwb,val(K9,a),val(K9,o)],
        nodal=I(W,o,o),Cstar=R(G), rawF0=F(LS[0]),rawF1=F(LS[1]),
        mixed=F(add(LS[3],scale(LS[2],l7-K5[4])))-Nba*va)
