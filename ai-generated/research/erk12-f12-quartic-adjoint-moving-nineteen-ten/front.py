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
def geom(emit=False):
    B,th,Lam,Q4,M,wroots=root(emit)
    r,u,x0,y0,h=B["cs"]
    old=[Z,r,u,x0,y0,h]
    s,x,y=u/r,x0/r,y0/r
    bases=B["Ps"]
    px=solve3([Lam,B["Fx"],B["Fy"]],[Z,O,Z]);py=solve3([Lam,B["Fx"],B["Fy"]],[Z,Z,O])
    def mix(v,ps):return [dot(v,c)for c in zip(*[pad(p,max(map(len,ps)))for p in ps],strict=True)]
    Px,Py=[mix(v,bases)for v in (px,py)]
    def Lof(p):
        a=[r*I(p,c/r)for c in (r,u,x0)]
        b=-sum(M[i]*(c-h)*v for i,(c,v) in enumerate(zip((r,u,x0),a,strict=True)))/nz(M[3]*(y0-h))
        d=-(dot(M[:3],a)+M[3]*b)/nz(M[4])
        ev=[Z]+a+[b,d]
        for j in range(3):zr(sum(m*c**j*t for m,c,t in zip(M,old[1:],ev[1:],strict=True)))
        return eval_basis(old,ev,O)
    Lx,Ly=Lof(Px),Lof(Py)
    ky=r*I(Px,y)-val(Lx,y0)
    zr(r*I(Py,y)-val(Ly,y0))
    fo,bo,q,wo=guards(th)
    l=lambda P:val(P,fo)-wo*val(P,bo)
    for pp in (Px,Py):zr(l(pp))
    hx,hy=[-val(U,h)for U in (Lx,Ly)]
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
    qx=[-v for v in vals(D,x)]+[O,Z];qy=[-v for v in vals(D,y)]+[Z,O]
    mat.append(ints(D,x))
    mat.append([v+ky*z/r for v,z in zip(ints(D,y)+[Z],qx[:-1],strict=True)])
    D=update(update(D,Px,qx,11),Py,qy,11)
    D=[[v/r**i for v in row]for i,row in enumerate(D)]
    mat=[[v*r for v in row]for row in mat]
    qh=[-v for v in vals(D,h)]+[O]
    ch=sc(B["K5"],1/nz(val(B["K5"],h)))
    mat.append([t+hx*u+hy*v for t,u,v in zip(ints(D,h),qx,qy,strict=True)])
    D=update(D,ch,qh,12)
    Lh=B["Lh"];K6=B["K6"];T=B["T"];Jp=B["J5"]
    LO=[Lx,Ly,Lh];qs=[pad(qx,12),pad(qy,12),qh];pi=[0,7,8,9,10,11]
    assert [len(v)for v in mat]==list(range(12))
    nz(det3([[val(N,p)for N in LO]for p in (r,x0,h)]))
    for c,j in zip(old,pi,strict=True):
        zr(sum(mat[j])-c)
        for k,v in enumerate(vals(D,c)):zr(v-int(k==j))
        for k,(v,m) in enumerate(zip(ints(D,c),pad(mat[j],12),strict=True)):
            zr(v-m-sum(val(L,c)*q[k]for L,q in zip(LO,qs,strict=True)))
    M4=add([Z,Z]+Q4,sc([Z]+Jp,-O))
    for L in LO:
        for j in (0,1):zr(I(mul([Z]*j+mul(T,Q4),L),O))
    for L in LO[:2]:zr(I(mul(T,mul(M4,L)),O))
    eps=I(mul(T,mul(K6,Jp)),O)
    zr(I(mul(T,mul(K6,Q4)),O))
    zr(eps-I(mul([Z]+T,mul(Jp,Jp)),O))
    zr(I(mul([Z]+T,mul(K6,Q4)),O)-eps)
    if emit:
        print("literal y correction and two actual h taps",*[a.str(19)for a in (ky,hx,hy)])
        print("original two input pivots, first two all and fourth low marks",P0den.str(17),P0at.str(17))
        print("six original scalar decoder rows, exact physical cardinal contacts and old epsilon",eps.str(18))
    return dict(A=mat,D=D,L=LO,Q=qs,phys=pi,old=old,K5=B["K5"],K6=K6,Q4=Q4,T=T,eps=eps,F=B,qr=wroots,
                newh=(hx,hy), highmodel=M4,th=th,J5=Jp)
if __name__=="__main__":geom(True)
