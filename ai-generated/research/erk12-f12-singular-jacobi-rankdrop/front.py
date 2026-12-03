"""Literal strict F12 singular contact front and both genuine pulled low columns."""
from pathlib import Path
from hashlib import sha256
from os import environ
from itertools import combinations
import json
from algebra import *
from bound import *
ROOT=Path(environ.get("RK_RESEARCH_DIR","/tmp/rk-moving/ai-generated/research"))
OPEN_PATH=ROOT/"erk11-fourteen-joint-positive-shifts"/"opening.json"
PIN="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
def pad(a,n):
    assert len(a)<=n
    return a+[Z]*(n-len(a))
def update(M,p,q,n):
    M=[pad(v,n)for v in M]+[[Z]*n]*(len(p)-len(M))
    return [[a+b*w for a,b in zip(v,q,strict=True)]for v,w in zip(M,pad(p,len(M)),strict=True)]
def vals(D,x):return [val(p,x)for p in zip(*D,strict=True)]
def ints(D,x):return [I(p,x)for p in zip(*D,strict=True)]
def card(x,i):
    p=poly(x[:i]+x[i+1:],O)
    return sc(p,1/nz(val(p,x[i])))
def geom(emit=False,which=2):
    (t,th,rho,u,x),h,F=root(emit,which)
    r,u0,x0,y0,h=F["scales"]
    nz(F["q"]);nz(F["q"]-2);nz(F["alpha"]-F["beta"])
    s,X,Y=(F[k]for k in ("s","X","Y"))
    old=[Z,rho,u,x,y0,h]
    for i,j in combinations(range(6),2):nz(old[i]-old[j])
    for c in old:nz(c-O)
    nz(t+O*5/3);nz(th);nz(th-2);nz(rho);nz(s);nz(s-1)
    Q2=F["p2"]
    f=rat_root(J5,*((".08488",".08490") if which in (1,2) else (".26557",".26558")))
    Q3=poly([f,O/2,1-f],O)
    for z in add(mul(Q2,Q3),sc(F["J5"],-O)):zr(z)
    K5=poly(old[:-1],O);K6=mul(K5,[-h,O])
    for z in add(K5,sc([Z]+F["R4"],-O)):zr(z)
    Lstar=add(K6,sc([Z]+F["J5"],-O))[:-1]
    lams=F["blind"];Hy=F["hy"];fx=F["fx"];fy=F["fy"]
    pivot=max(range(3),key=lambda i:abs(lams[i]).lower())
    nz(lams[pivot]); ix=[i for i in range(3)if i!=pivot]
    inds=[]
    for i in ix:
        v=[Z]*3;v[i]=O;v[pivot]=-lams[i]/lams[pivot]
        inds.append(v)
    combine=lambda a,ps:[dot(a,v)for v in zip(*[pad(p,max(map(len,ps)))for p in ps],strict=True)]
    LO=[combine(a,F["Ls"])for a in inds]
    po=[combine(a,F["ps"])for a in inds]
    l=lambda p:val(p,F["alpha"])-F["omega"]*val(p,F["beta"])
    for p,L in zip(po,LO,strict=True):
        zr(l(p));zr(rho*I(p,O)-val(L,r));zr(rho*I(p,s)-val(L,u0));zr(rho*I(p,X)-val(L,x0))
        zr(val(L,y0));zr(val(L,h))
    p00,p01=[val(p,X)for p in po]
    p10,p11=[val(p,Y)for p in po]
    d=nz(p00*p11-p01*p10)
    sx=[p11/d,-p10/d];sy=[-p01/d,p00/d]
    Px=combine(sx,po);Py=combine(sy,po)
    Lx=combine(sx,LO);Ly=combine(sy,LO)
    ky=rho*I(Px,Y)-val(Lx,y0)
    zr(rho*I(Py,Y)-val(Ly,y0))
    C0=poly([Z,Z,O,O],O)
    j=[l(derivative([Z]*i+C0))for i in range(3)]
    P0den=nz(s*j[0]-j[1])
    pp=(s*j[1]-j[2])/P0den
    P0=derivative(poly([Z,Z,O,O,s,pp],O));P0at=nz(val(P0,s))
    P0=sc(P0,1/P0at)
    zr(l(P0))
    op=OPEN_PATH.read_bytes();assert sha256(op).hexdigest()==PIN
    op=json.loads(op)
    def ev(p):
        m,n=p;return val(list(map(A,m)),th)/nz(val(list(map(A,n)),th))
    piv=[nz(ev(p))for p in op["pivots"]]
    mat=[[ev(p)/th for p in row]for row in op["A"]]
    D=[[th**j*ev(p)for p in row]for j,row in enumerate(op["Pi"])]
    mat.append(ints(D,s))
    q0=[-v for v in vals(D,s)]+[O]
    D=update(D,P0,q0,9)
    qx=[-v for v in vals(D,X)]+[O,Z];qy=[-v for v in vals(D,Y)]+[Z,O]
    mat.append(ints(D,X))
    mat.append([v+ky*z/rho for v,z in zip(ints(D,Y)+[Z],qx[:-1],strict=True)])
    D=update(update(D,Px,qx,11),Py,qy,11)
    D=[[v/rho**i for v in row]for i,row in enumerate(D)]
    mat=[[v*rho for v in row]for row in mat]
    qh=[-v for v in vals(D,h)]+[O]
    ch=sc(K5,1/nz(val(K5,h)))
    mat.append(ints(D,h))
    D=update(D,ch,qh,12)
    Lh=add(primitive(ch),sc(K6,-ch[-1]/6))[:-1]
    zr(val(Lh,Z));zr(val(Lh,h));zr(val(Lh,y0))
    # Literal low image coordinates of L_* via its actual normalized source.
    Pstar=F["Pstar"]
    sx0=val(Pstar,X);sy0=val(Pstar,Y)
    for v in add(Pstar,sc(combine([sx0,sy0],[Px,Py]),-O)):zr(v)
    for v in add(Lstar,sc(combine([sx0,sy0],[Lx,Ly]),-O)):zr(v)
    # The unique L_h derivative source fails the actual blind contact; it cannot be a low column.
    G=poly([Z,O,s],O)
    Ph=mul(G,solve3(F["H"],[val(Lh,a)/rho for a in (r,u,x)]))
    highblind=nz(l(Ph))
    T=[O,-O]
    eps=I(mul(T,[Z,Z]+mul(Q3,K6)),O)
    for j in (0,1):zr(I(mul(T,[Z]*j+mul(Q3,K6)),O))
    for j in range(3):
        for L in (Lx,Ly,Lh):zr(I(mul(T,[Z]*j+mul(Q3,L)),O))
    LO=[Lx,Ly,Lh];qs=[pad(qx,12),pad(qy,12),qh];pi=[0,7,8,9,10,11]
    assert [len(v)for v in mat]==list(range(12))
    for c,j in zip(old,pi,strict=True):
        zr(sum(mat[j])-c)
        for k,v in enumerate(vals(D,c)):zr(v-int(k==j))
        for k,(v,m) in enumerate(zip(ints(D,c),pad(mat[j],12),strict=True)):
            zr(v-m-sum(val(L,c)*q[k]for L,q in zip(LO,qs,strict=True)))
    if emit:
        print("actual donor determinant",d.str(17),"F9 two pivots",P0den.str(17),P0at.str(17))
        print("both contact pulls and literal Lstar=K6-X J5 low image")
        print("Lh true high blind contrast",highblind.str(17),"old moment epsilon",eps.str(17))
        print("six actual scalar old labels",*[c.str(15)for c in old])
    return dict(A=mat,D=D,L=LO,Q=qs,phys=pi,old=old,K5=K5,K6=K6,Q3=Q3,Q2=Q2,T=T,
                eps=eps,Lstar=Lstar,F=F,lowdet=d,blind=highblind,f=f)
if __name__=="__main__":geom(True)
