"""Independent original-tree bindings of both new higher projections."""
from hashlib import sha256
from math import comb
from os import environ
from pathlib import Path
import sys
from flint import arb_mat
R=Path(environ.get("RK_RESEARCH_DIR",Path(__file__).resolve().parent.parent))
P=R/"erk12-f15-dependent-offold-nineteen-eleven"
if not P.is_dir():P=Path(__file__).resolve().parent.parent/P.name
pin=(P/"MANIFEST.sha256").read_bytes()
assert sha256(pin).hexdigest()=="94bb4cde645f1963f7e5686c67c587f1bc2d05df9377ce635b6b70499a782fdf"
for line in pin.decode().splitlines():
    h,name=line.split()
    assert sha256((P/name).read_bytes()).hexdigest()==h
sys.path.insert(0,str(P))
from off import P as CON, card,dot,I,mul,nodal,prim,val
from physical import build,Z,O,nz,zr
sys.path.insert(0,str(CON))
from rooted import density,graft,multi,phi_stage,phi_vec,size

def run(name,gen,calc):
    A,b,g=build()
    D,Q,old,raw,lam,N,d,U=g
    a,c,w,_=raw
    h,e,z=old[-4:-1]
    k5=U["K5"]; k9=U["K9"]
    P=mul(k5,nodal([h,e]))
    H=mul(P,[-z+U["gamma"]-w,O])
    W=mul(k9,nodal([a,c,O]))
    N4=nodal(raw)
    qscalar=I(mul(N4,prim(H,O)),O,O)+I([Z]+W,O,O)/5+(-a+12*c+12*O-9*U["gamma"]-5*w)*U["e12"]/45
    tt=z-U["gamma"]+w
    q1=h*e+(h+e)*tt; q0=-h*e*tt
    qs=U["quartic"]
    A0=O-a;B0=O-c
    zr(dot(d[4][:3],U["v"])+13*(A0+2*B0)*U["e12"]/45)
    f=calc(A)
    def err(t):return dot(b,f(t))-O/density(t)
    def M(t,j):return sum((-1)**k*comb(j,k)*err(t+((),)*k)for k in range(j+1))
    def decode(F):
        p=[dot(row,F[:15])for row in D]
        return p,[F[15+i]-val(p,x)for i,x in enumerate(raw)]
    C=[card(old,i)for i in range(5,9)]
    n=0
    for t in gen(7)[7]:
        if all(size(v)<=5 for v in t): continue
        F=f(t)
        p,_=decode(F)
        nz(p[8])
        hj=[dot(q,F[:15])for q in Q[2:]]
        Ht=[sum(hj[i]*C[i][j]for i in range(4))for j in range(9)]
        rr=[Z]*4
        for j in reversed(range(4)):
            rr[j]=Ht[5+j]-sum(rr[k]*k5[5+j-k]for k in range(j+1,4))
        test=M((t,),4)-M(t,5)/5
        zr(test+(rr[0]-p[8]*q0)*qs[0]+(rr[1]-p[8]*q1)*qs[1]+p[8]*qscalar)
        n+=1
    assert n==20
    T=[O,-O]
    def moment(p):return [I([Z]*j+mul(T,p),O,O)for j in range(3)]
    ratio=-B0**2/(A0*(3*B0-2*A0))
    v0=[ratio*a**j+c**j for j in range(3)]
    def det(v,w,y):return arb_mat([v,w,y]).det()
    den=nz(det(v0,moment(P),moment(prim(P,O))))
    num=det(v0,moment([Z]+P),moment(prim(P,O)))
    G0=num-z*den
    stars=nodal(old[:-1])
    Vw=I(mul(card(raw,2),stars),O,O)/lam[2]
    n0,n1,n2=moment(stars)
    Da=lam[0]*val(stars,a)*(a-c)*(a-O)
    Dw=nz(n1-c*n0+Da)
    pool=b[14]+b[17]
    zr(Dw-(w-c)*pool*(O-w)*val(stars,w))
    zr(w*Dw-(n2-c*n1+a*Da))
    nw=nz(N[2][1])
    matrix=arb_mat([[lam[i]*(O-raw[i])*raw[i]**j for i in range(3)]for j in range(3)])
    d0=nz(matrix.det())
    V=U["v"]
    sc=nz(lam[1]*B0*V[1])
    t=(((),)*7,)
    ff=decode(f(t))[1]
    NF=nz(dot(N[2][:2],ff[:2]))
    zr(G0+d0*Vw*V[0]*NF/(nw*sc))
    print(name,"20 original mixed order12 quartic covariances equal scalar projection plus safe corrections")
    print("mixed scalar value / affine z slope / true next paired residual",
          qscalar.str(19),den.str(19),NF.str(19))
    print("original scalar w pivot",Dw.str(19))

if __name__=="__main__":
    run("graft",graft,phi_stage)
    run("multisets",multi,phi_vec)
