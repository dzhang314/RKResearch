"""Literal strict F12+7 attachment at an exact Jacobi low fibre."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from os import environ
import json
from flint import arb, fmpq, ctx
ctx.prec=1140
ROOT=Path(environ.get("RK_RESEARCH_DIR","/tmp/rk-moving/ai-generated/research"))
Z,O=arb(0),arb(1)
def A(v):
    f=Q(v);return arb(fmpq(f.numerator,f.denominator))
def nz(x):
    assert 0 not in x,x
    return x
def zr(x):
    x=arb(x)
    assert 0 in x and x.rad()<A("1e-56"),x
def val(p,x):
    v=x*0
    for a in p[::-1]:v=x*v+a
    return v
def add(a,b):
    z=a[0]*0
    return [(a[i] if i<len(a) else z)+(b[i] if i<len(b) else z) for i in range(max(len(a),len(b)))]
def sc(a,s):return [x*s for x in a]
def mul(a,b):
    ans=[a[0]*0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):ans[i+j]+=x*y
    return ans
def I(p,x=O):return val([x*0]+[v/(i+1)for i,v in enumerate(p)],x)
def nodal(x):
    p=[O]
    for z in x:p=mul(p,[-z,O])
    return p
def der(p):return [i*v for i,v in enumerate(p)if i]
def card(x,i):
    p=nodal(x[:i]+x[i+1:])
    return sc(p,1/nz(val(p,x[i])))
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def det2(a,b):return a[0]*b[1]-a[1]*b[0]
def det3(a):return sum(a[0][j]*(a[1][(j+1)%3]*a[2][(j+2)%3]-a[1][(j+2)%3]*a[2][(j+1)%3]) for j in range(3))
def su2(a,b,y):
    d=nz(det2(a,b));return [det2(y,b)/d,det2(a,y)/d]
def su3(M,r):
    d=nz(det3(M))
    return [det3([[r[i]if j==k else M[i][j]for j in range(3)]for i in range(3)])/d for k in range(3)]
def pad(x,n):
    assert len(x)<=n
    return x+[Z]*(n-len(x))
def ext(m,n):return [pad(row,n)for row in m]
def update(M,p,q,n):
    M=ext(M,n)+[[Z]*n]*(len(p)-len(M))
    L=max(len(p),len(M));p=pad(p,L)
    return [[x+y*c for x,y in zip(row,q,strict=True)]for row,c in zip(M,p,strict=True)]
def vals(D,x):return [val(p,x)for p in zip(*D,strict=True)]
def ints(D,x):return [I(p,x)for p in zip(*D,strict=True)]

J5=list(map(Q,("-1/132","5/33","-10/11","25/11","-5/2","1")))
OPEN_PATH=ROOT/"erk11-fourteen-joint-positive-shifts"/"opening.json"
PIN="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
def bound(p,l,r):
    lo,hi=Q(l),Q(r)
    a,b=val(p,lo),val(p,hi)
    assert a*b<0
    for _ in range(500):
        mid=(lo+hi)/2
        v=val(p,mid);assert v
        if v*a>0:lo=mid
        else:hi=mid
    out=A(lo).union(A(hi)); nz(val(list(map(A,der(p))),out))
    return out
def geom(emit=False):
    from bound_open import bound as choose
    fr=[bound(J5,*pair)for pair in (("0.08488","0.08490"),("0.26557","0.26558"),
                                    ("0.73442","0.73443"),("0.91510","0.91512"))]
    x0=O/2;y0=fr[3];h=fr[1]
    rho,u0,th=choose(x0,y0,emit)
    s,x,y=u0/rho,x0/rho,y0/rho
    G3=nodal([Z,O,s])
    def mom(z):
        return [I([Z]*j+G3,z)for j in range(3)]
    # The common third early label is the exact root x0=1/2.
    m0=mom(x)
    g=nz(det3([m0,[O,x,x*x],[O,y,y*y]]))
    G3=nodal([Z,O,s])
    fr0=(12*th*th-45*th+40)/(15*nz(th-2)**2);br=2/nz(th);q=th*fr0
    om=q**3*(3*q*q-15*q+20)/16
    lamtest=lambda f:val(f,fr0)-om*val(f,br)
    T=[O,-O]
    P=nodal([h,x0,y0]); Q2=nodal([fr[0],fr[2]])
    L0=[Z]+P;L1=[Z]+L0
    Ls=[L0,L1]
    K5=nodal([Z,rho,u0,x0,y0]);K6=mul(K5,[-h,O])
    for a,b in zip(mul(L0,Q2),[Z]+[A(v)for v in J5],strict=True):zr(a-b)
    M=[[I([Z]*j+G3,x)for j in range(3)]for x in (O,s,x)]
    sx=[]
    for L in Ls:
        pp=mul(G3,su3(M,[val(L,c)/rho for c in (rho,u0,x0)]))
        zr(lamtest(pp))
        sx.append(pp)
    p00,p01=[val(p,x)for p in sx]
    p10,p11=[val(p,y)for p in sx]
    sbx=su2([p00,p10],[p01,p11],[O,Z])
    sby=su2([p00,p10],[p01,p11],[Z,O])
    Hx=add(sc(sx[0],sbx[0]),sc(sx[1],sbx[1]))
    Hy=add(sc(sx[0],sby[0]),sc(sx[1],sby[1]))
    Lx=add(sc(L0,sbx[0]),sc(L1,sbx[1]))
    Ly=add(sc(L0,sby[0]),sc(L1,sby[1]))
    ky=rho*I(Hx,y)
    zr(I(Hy,y))
    for p,L in zip(sx,Ls,strict=True):
        zr(rho*I(p,y)-val(L,y0)-ky*val(p,x))
    C0=nodal([Z,Z,O,O])
    J=[lamtest(der([Z]*j+C0)) for j in range(3)]
    pp=(s*J[1]-J[2])/nz(s*J[0]-J[1])
    P0=der(nodal([Z,Z,O,O,s,pp]))
    P0=sc(P0,1/nz(val(P0,s)))
    zr(lamtest(P0))
    oL=(ROOT/"erk11-fourteen-joint-positive-shifts"/"opening.json").read_bytes()
    assert sha256(oL).hexdigest()==PIN
    opening=json.loads(oL)
    def ev(p):
        m,n=p
        return val([A(v)for v in m],th)/nz(val([A(v)for v in n],th))
    piv=[nz(ev(p))for p in opening["pivots"]]
    mat=[[ev(p)/th for p in row]for row in opening["A"]]
    dec=[[th**j*ev(p)for p in row]for j,row in enumerate(opening["Pi"])]
    mat.append(ints(dec,s))
    q0=[-z for z in vals(dec,s)]+[O]
    dec=update(dec,P0,q0,9)
    qx=[-z for z in vals(dec,x)]+[O,Z]
    qy=[-z for z in vals(dec,y)]+[Z,O]
    mat.append(ints(dec,x))
    mat.append([nu+ky*z/rho for nu,z in zip(ints(dec,y)+[Z],qx[:-1],strict=True)])
    dec=update(update(dec,Hx,qx,11),Hy,qy,11)
    dec=[[w/rho**j for w in row]for j,row in enumerate(dec)]
    mat=[[rho*v for v in row]for row in mat]
    qh=[-v for v in vals(dec,h)]+[O]
    C_h=sc(K5,1/nz(val(K5,h)))
    mat.append(ints(dec,h))
    dec=update(dec,C_h,qh,12)
    Lh=sc(add([Z]+[v/(i+1)for i,v in enumerate(K5)],sc(K6,-O/6))[:-1],1/nz(val(K5,h)))
    Lo=[Lx,Ly,Lh]
    Qs=[pad(qx,12),pad(qy,12),qh]
    phys=[0,7,8,9,10,11]
    old=[Z,rho,u0,x0,y0,h]
    # Bind original old scalar evaluations and primitive contrast columns.
    for j,c0 in zip(phys,old,strict=True):
        zr(sum(mat[j])-c0)
        for i,v in enumerate(vals(dec,c0)):zr(v-int(i==j))
        for k,(l,m) in enumerate(zip(ints(dec,c0),pad(mat[j],12),strict=True)):
            zr(l-m-sum(val(p,c0)*q[k]for p,q in zip(Lo,Qs,strict=True)))
    return dict(A=mat,D=dec,Q=Qs,L=Lo,old=old,K6=K6,E=mul(T,Q2),th=th,s=s,
                actual_blind=Ls,lower_det=g,theta_piv=piv)

def build(emit=False):
    S=geom(emit); mat=S["A"];deco=S["D"];old=S["old"];E=S["E"];K=S["K6"];Lo=S["L"];Qs=S["Q"]
    raw=list(map(A,(".14",".35",".43",".62",".99","1.23","1")))
    nodes=old+raw; T=[O-x for x in raw]
    eps=I([Z]*3+mul(E,K))
    J5a=[A(v)for v in J5]
    zr(eps-I(mul([Z,O,-O],mul(J5a,J5a))))
    assert eps>0
    def weight(nodes,j):
        C=card(nodes,j)
        return I(C)+eps*C[-1]
    wb=[weight(nodes,i) for i in range(13)]
    lam=wb[6:]
    for b in wb:nz(b)
    for j in range(13):zr(dot(wb,[x**j for x in nodes])-O/(j+1)-(eps if j==12 else Z))
    p0=-(T[5]**2)/(2*nz(val(E,raw[5])))
    N=[[Z]*7 for _ in range(7)]
    for i in range(5):
        N[5][i]=lam[i]*(T[i]**2/2+p0*val(E,raw[i]))/(nz(lam[5])*nz(T[5]))
    for i in range(6):
        N[6][i]=(lam[i]*T[i]-sum(lam[j]*N[j][i]for j in range(6)))/nz(lam[6])
    ds=[[sum(lam[j]*T[j]**k*N[j][i]for j in range(7))-lam[i]*T[i]**(k+1)/(k+1)
        for i in range(7)]for k in range(4)]
    eta=ds[1][:6]
    for z in ds[0]:zr(z)
    for e,l,x in zip(eta,lam,raw):zr(e-l*p0*val(E,x));nz(e)
    k=[val(K,x)for x in raw[:6]]
    for j in range(4):
        zr(dot(eta,[x**j*k0 for x,k0 in zip(raw[:6],k)]))
    RC=[card(raw,i)for i in range(7)]
    V=[[I(mul(f,R))/l for R,l in zip(RC,lam,strict=True)]for f in Lo]
    for f,vl in zip(Lo[:2],V[:2],strict=True):
        for j in range(4):
            zr(dot(eta,[x**j*v for x,v in zip(raw[:6],vl[:6],strict=True)]))
    W=[[v-val(f,x) for v,x in zip(VL,raw,strict=True)]for VL,f in zip(V,Lo,strict=True)]
    for j,c0 in enumerate(raw):
        ww=[t-sum(N[j][i]*val(p,raw[i])for i in range(j))+
            sum(u[j]*q[k0] for u,q in zip(W,Qs,strict=True))
              for k0,(t,p) in enumerate(zip(ints(deco,c0),zip(*deco,strict=True)))]
        mat.append(ww+N[j][:j]);zr(sum(mat[-1])-c0)
    b=[Z]*12
    for j,v in zip((0,7,8,9,10,11),wb[:6],strict=True):b[j]=v
    b+=lam
    assert [len(row)for row in mat]==list(range(19))
    for j in range(19):
        for i in range(j):
            assert any(0 not in a-b0 for a,b0 in zip(pad(mat[i],j),mat[j],strict=True)),(i,j)
    gap=min(nz(abs(x-y)).lower()for i,x in enumerate(nodes)for y in nodes[:i])
    if emit:
        print("strict 19 distinct literal rows and 13 nonzero assigned scalar masses")
        print("chronological first six old scalar labels",*[v.str(15) for v in old])
        print("live actual F11 lower donor determinant",S["lower_det"].str(16))
        print("actual raw eta polynomial and all four K masks; inherited scalar error",eps.str(16))
        print("min scalar separation",gap.str(9))
    S.update(raw=raw,lam=lam,N=N,ds=ds,k=k,act=V,eps=eps,W=wb)
    return mat,b,S

if __name__=="__main__":build(True)
