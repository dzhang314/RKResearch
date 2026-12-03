"""Actual quartic covariance, literal scalar error and true old sources."""
import hashlib,itertools,sys
from pathlib import Path
from os import environ
from math import comb
R=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
P=R/"erk12-f15-contact-dependent-nineteen-eleven"
if not P.is_dir():P=Path(__file__).resolve().parent.parent/P.name
pin=(P/"MANIFEST.sha256").read_bytes()
assert hashlib.sha256(pin).hexdigest()=="804496f2f193ea01f3321e2dfe5c968cd3746a69565d5faba08c8c325ffe379b"
for line in pin.decode().splitlines():
    h,name=line.split()
    assert hashlib.sha256((P/name).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
from physical import build,OLDIDX,nz,zr,O,Z
from reduced import card,dot,I,nodal,val,P as CON
sys.path.insert(0,str(CON))
from rooted import density,graft,multi,phi_stage,phi_vec,size,key

def run(name,gen,calc):
    A,b,g=build()
    D,Q,old,raw,lam,N,d,U=g
    F=calc(A)
    def err(t):return dot(b,F(t))-O/density(t)
    def m(t,j):return sum((-1)**k*comb(j,k)*err(t+((),)*k)for k in range(j+1))
    C=[card(old,i)for i in range(5,9)]
    N4=nodal(raw)
    N4d=[val(N4,c)for c in old]
    H=lambda p:sum(b[i]*f*val(p,c)for i,f,c in zip(OLDIDX,N4d,old,strict=True))
    for x in U["pLo"]:zr(H(x))
    q4=[H(p)for p in U["LP"]]
    for x,y in zip(q4,U["quartic"],strict=True):zr(x-y)
    k5=U["K5"]
    collected=[]
    safe=mixed=0
    defects=[]
    for t in gen(7)[7]:
        bold=F(t);v=F((t,))
        pt=[dot(q,bold[:15])for q in D]
        shadow=[dot(q,bold[:15])for q in Q[2:]]
        h=[sum(shadow[i]*C[i][j]for i in range(4))for j in range(9)]
        r=[Z]*4
        for j in reversed(range(4)):
            r[j]=h[5+j]-sum(r[k]*k5[5+j-k]for k in range(j+1,4))
        physical=sum(b[i]*f*(I(pt,c,O)-v[i])for i,f,c in zip(OLDIDX,N4d,old,strict=True))
        zr(physical-dot(r,q4))
        disc=[bold[15+i]-val(pt,c)for i,c in enumerate(raw)]
        err4=m((t,),4)-m(t,5)/5
        shift=U["e12"]*(13*pt[7]/40-13*pt[8]/9)+14*U["e13"]*pt[8]/45
        zr(err4-dot(d[4],disc)+physical-shift)
        if all(size(s)<=5 for s in t):
            zr(r[2]);zr(r[3])
            zr(err4+dot(r[:2],q4[:2]))
            collected.append(r[:2]);safe+=1
        elif 0 not in pt[8]:
            zr(r[3]-pt[8]);zr(r[2]-U["k0"]*pt[8])
            dang=q4[3]+U["k0"]*q4[2]+dot(d[4][:3],U["v"])-U["e12"]*(13*U["l7"]/40-O*13/9)-14*U["e13"]/45
            zr(err4+dot(r[:2],q4[:2])+pt[8]*dang)
            defects.append((key(t),dang));mixed+=1
    assert safe==28 and mixed==20
    assert any(0 not in a*d-b*c for (a,b),(c,d) in itertools.combinations(collected,2))
    d0=min(defects,key=lambda x:x[0])[1];nz(d0)
    print(name,"all four physical quartic column reads; 28 true safe rank2, 20 original mixed covariances")
    print("actual safe Q0,Q1 and conditional mixed fourth read",q4[0].str(19),q4[1].str(19),d0.str(19))

if __name__=="__main__":
    run("graft",graft,phi_stage)
    run("multisets",multi,phi_vec)
