"""Literal active-h fourteen-row old entrance and actually read lower polynomials."""
from formula import val,I as prim,mul,nodal,dot,det,Js
from bound import read,ar,Z,O
from flint import arb,ctx
from pathlib import Path
from os import environ
from hashlib import sha256
from itertools import combinations
import json
P=Path(__file__).resolve().parent
R=Path(environ.get("RK_RESEARCH_DIR",P.parent))
ctx.prec=1100
OLDIDX=(0,7,8,9,10,11,12,13)
def I(v,c=O):return prim(v,c)
def nz(a):
    assert 0 not in a,a
    return a
def zero(a):
    a=arb(a)
    assert 0 in a and a.rad()<ar("1e-20"),a
def pad(a,n):return list(a)+[Z]*(n-len(a))
def es(A,x):return [val(a,x)for a in zip(*A,strict=True)]
def ins(A,x):return [I(a,x)for a in zip(*A,strict=True)]
def modd(A,p,q):
    return [[a+p[i]*b for a,b in zip(row,q,strict=True)]for i,row in enumerate(A)]
def card(s,i):
    p=nodal(s[:i]+s[i+1:])
    v=nz(val(p,s[i]))
    return [u/v for u in p]
def rank(V):
    M=[list(r)for r in V];j=0
    for i in range(len(M[0])):
        rr=[k for k in range(j,len(M))if 0 not in M[k][i]]
        if not rr:continue
        k=max(rr,key=lambda k:abs(float(M[k][i].mid())))
        M[j],M[k]=M[k],M[j]
        q=M[j][i]
        M[j]=[x/q for x in M[j]]
        for k in range(j+1,len(M)):
            q=M[k][i]
            M[k]=[a-q*b for a,b in zip(M[k],M[j],strict=True)]
        j+=1
        if j==len(M):break
    return j

def opening(th):
    s=(R/"erk11-fourteen-joint-positive-shifts"/"opening.json").read_bytes()
    assert sha256(s).hexdigest()=="cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8"
    D=json.loads(s)
    def r(v):
        a,b=[val(list(map(ar,u)),th)for u in v]
        return a/nz(b)
    assert all(0 not in r(a)for a in D["pivots"])
    return [[r(s)/th for s in v]for v in D["A"]],[[th**j*r(s)for s in v]for j,v in enumerate(D["Pi"])]

def front(emit=False):
    (E,d,th,z0,q0,*rs),v=read()
    old=v["old"];rho,eta,xx,yy,h,ee,z=old[1:];s,x,y=eta/rho,xx/rho,yy/rho
    aa=(12*th**2-45*th+40)/(15*(th-2)**2);bb=2/th;u=th*aa
    w=u**3*(3*u*u-15*u+20)/16
    def L(f):return val(f,aa)-w*val(f,bb)
    P0=nodal([Z,Z,O,O])
    p=[[(i+1)*v for i,v in enumerate(([Z]*j+P0)[1:])]for j in range(3)]
    a,b,c=map(L,p)
    a0=(s*b-c)/nz(s*a-b)
    pp=nodal([Z,Z,O,O,s,a0])
    pp=[(j+1)*x for j,x in enumerate(pp[1:])]
    N=[u/nz(val(pp,s))for u in pp]
    A,D8=opening(th)
    A.append(ins(D8,s))
    q9=[-u for u in es(D8,s)]+[O]
    D9=modd([pad(r,9)for r in D8]+[[Z]*9],N,q9)
    K3=nodal([Z,O,s]);Ph=[[Z]*j+K3 for j in range(3)]
    l=list(map(L,Ph));k=max(range(3),key=lambda j:abs(float(l[j].mid())))
    n=[]
    for j in range(3):
        if j==k:continue
        n.append(mul(K3,[int(i==j)-int(i==k)*l[j]/nz(l[k])for i in range(3)]))
    P,Q=n
    rx,ry=([val(f,t)for f in n]for t in (x,y))
    d0=nz(det(rx,ry))
    hx=[(a*ry[1]-b*ry[0])/d0 for a,b in zip(P,Q,strict=True)]
    hy=[(-a*rx[1]+b*rx[0])/d0 for a,b in zip(P,Q,strict=True)]
    qx=[-u for u in es(D9,x)]+[O,Z]
    qy=[-u for u in es(D9,y)]+[Z,O]
    A.extend([ins(D9,x),[a+v["tap"]*b/rho for a,b in zip(ins(D9,y)+[Z],qx[:-1],strict=True)]])
    D11=modd(modd([pad(row,11)for row in D9],hx,qx),hy,qy)
    D11=[[u/rho**j for u in row]for j,row in enumerate(D11)]
    A=[[u*rho for u in row]for row in A]
    CC=[card(old,i)for i in (5,6,7)]
    C=[[I(p,z)for p in CC]for z in (h,ee,z)]
    for i,j in [(1,1),(1,2),(2,2)]:zero(C[i][j])
    for i,j in [(1,0),(2,1)]:nz(C[i][j])
    qq=[[-r for r in es(D11,z)]+[O if i==j else Z for j in range(3)]
         for i,z in enumerate((h,ee,z))]
    hh=[r+v["htaps"][0]*qx[j]+v["htaps"][1]*qy[j]for j,r in enumerate(ins(D11,h))]
    A.append(hh)
    A.append([r+C[1][0]*qq[0][j]for j,r in enumerate(ins(D11,ee)+[Z])])
    A.append([r+C[2][0]*qq[0][j]+C[2][1]*qq[1][j]for j,r in enumerate(ins(D11,z)+[Z,Z])])
    D=[pad(r,14)for r in D11]+[[Z]*14,[Z]*14]
    for i in range(3):D=modd(D,CC[i],qq[i])
    q=[pad(qx,14),pad(qy,14)]+qq
    mu=[[Z]*5]+[[rho*I(hx,t0)-(j==3)*v["tap"],rho*I(hy,t0)]+[I(f,s)for f in CC]
                for j,(t0,s) in enumerate(zip([O,s,x,y],old[1:5],strict=True))]
    mu+=[[-a for a in v["htaps"]]+C[0]]+[[Z]*5,[Z]*5]
    for i,c,m0 in zip(OLDIDX,old,mu,strict=True):
        zero(sum(A[i])-c)
        for j,x0 in enumerate(es(D,c)):zero(x0-int(i==j))
        for j,(f,g) in enumerate(zip(ins(D,c),pad(A[i],14),strict=True)):
            zero(f-g-dot(m0,[q0[j]for q0 in q]))
        for q0,t0 in zip((0,1),v["Target"](c),strict=True):
            zero(m0[0]*v["Ex"][q0]+m0[1]*v["Ey"][q0]-t0)
    assert [len(r)for r in A]==list(range(14))
    assert all(any(0 not in x-y for x,y in zip(A[i],pad(A[j],i),strict=True))
               for i in range(14)for j in range(i))
    assert rank([a[:2]for a in mu])==2
    j4=Js(O)[0];W=[Z,O,-O]
    Xi=I(mul(W,mul(j4,j4)));xi=v["alpha"]*Xi
    nz(xi);nz(I(mul(W,v["Qv"])))
    for i in range(5):
        zero(I([Z]*i+mul(W,v["Q"]))-(xi if i==4 else Z))
        zero(I([Z]*i+mul(W,v["Qv"]))-v["a"]**i*I(mul(W,v["Qv"])))
    if emit:
        print("literal fourteen strict distinct rows, actual x/y correction and two live h lower taps")
        print("both e/z arbitrary-column truthful; all eight evaluations literally paid")
        print("actual low-pair whole old values XQ and XQ/(X-a), reflected singleton target",v["a"].str(19))
        print("required (not constructed) scalar degree-twelve offset",xi.str(19))
    return A,D,q,old,mu

if __name__=="__main__":front(True)
