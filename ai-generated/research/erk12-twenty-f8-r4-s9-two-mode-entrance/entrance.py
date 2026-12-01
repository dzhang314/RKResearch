"""Actual rank-two cubic ingress on F8/R4/S9, with all five literal folds."""
from fractions import Fraction as F
from math import prod,comb
from pathlib import Path
from os import environ
import json,sys
from runpy import run_path
from hashlib import sha256
ROOT=Path(__file__).resolve().parent.parent
REPO=Path(environ.get('RK_RESEARCH_DIR',ROOT))
sys.path.insert(0,str(ROOT/'erk12-twenty-r5-collinear-old-ingress'))
from old import dot,act,cp,nz,solve,ev,ip,I
R=run_path(str(ROOT/'erk12-twenty-r5-collinear-old-ingress'/'physical.py'))['R']

def sub(a,b):return [u-v for u,v in zip(a,b,strict=True)]
def add(a,b):return [u+v for u,v in zip(a,b,strict=True)]
def sc(a,v):return [p*v for p in a]
def pad(p,n,z=F(0)):return list(p)+[z]*(n-len(p))
def mul(p,q):
    r=[F(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):r[i+j]+=x*y
    return r
def nodal(roots):
    p=[F(1)]
    for x in roots:p=mul(p,[-x,1])
    return p

def J(n):
    return [F((-1)**(n-j)*comb(n,j)*comb(n+j+1,n),comb(2*n+1,n))
        for j in range(n+1)]

def mesh_box():
    central=J(8)
    for i in range(3,9):
        p=J(i)
        assert p[-1]==1 and all(sum(v/(j+k+2)for j,v in enumerate(p))==0 for k in range(i))
    eps=F(1,10**25)
    v=R(-eps,eps)
    q=list(map(R,central))
    for j in range(3,8):
        q=add(q,pad(sc(J(j),v),9,R(0)))
    seed=(44633955,144366257,286824757,454813315,628067835,785691521,908676392,982220085)
    def bisection(i):
        a,b=F(i-2,10**9),F(i+2,10**9)
        S=ev(central,a);assert S*ev(central,b)<0
        for _ in range(105):
            m=(a+b)/2;p=ev(central,m);assert p
            if p*S>0:a,S=m,p
            else:b=m
        return R(a-eps*100_000,b+eps*100_000)
    y=[R(0)]+[bisection(i)for i in seed]
    assert all(0<x.l<x.u<1 and ev(q,x.l).sign()*ev(q,x.u).sign()==-1 for x in y[1:])
    assert all(x.u<t.l for x,t in zip(y,y[1:]))
    w=[]
    for i,x in enumerate(y):
        p=nodal(t for j,t in enumerate(y)if j!=i)
        w.append(ev(ip(p),1)/ev(p,x))
    assert min(x.l for x in w)>F(1,100)
    Qp=[i*p for i,p in enumerate(q)if i]
    Rv=[1/(w[i]*y[i]*(1-y[i])*ev(Qp,y[i]))for i in range(1,9)]
    assert all(x.sign()for x in Rv)
    return y,q,w,Rv

def old(a,b,h):
    z=0*a;O=z+1
    v=[z,a,b,h]
    m=[]
    for i,x in enumerate(v[:3]):
        q=nodal(y for j,y in enumerate(v[:3])if j!=i)
        m.append(ev(ip(q),h)/ev(q,x))
    u=h**3/(6*a*m[2])
    A=[[],[a],[b-u,u],m]
    dd=[z,-a*a/2,u*a-b*b/2,z]
    assert nz(dd[1]) and nz(dd[2])
    frame=list(zip([O]*4,v,[x*x for x in v],dd,strict=True))
    D=solve(frame,[[O if i==j else z for j in range(4)]for i in range(4)])[:3]
    return A,D,v,dd

def polynomial_word_check():
    a,b,h=F(1,5),F(2,5),F(4,5)
    A,D,v,d=old(a,b,h)
    assert [ev(p,h)for p in zip(*D)]==[0,0,0,1]
    assert [ev(ip(p),h)for p in zip(*D)]==A[-1]+[0]
    layer=[('1',[F(1)]*4,[F(1)],[F(0)]*4)]
    seen=[]
    for j in range(5):
        new=[]
        for name,row,pol,delta in layer:
            f=sub(pad(pol,5),pad(act(D,row),5))
            assert f[0]==0 and delta[0]==0
            if j<3:assert not any(f)
            if j==3:assert ev(f,h)==0 and len(f)==5
            assert ev(f,h)==ev(ip(delta),h)
            seen.append((name,f[1:],delta[1:]))
            new.append(('C'+name,cp(v,row),[F(0)]+pol,[F(0)]*4))
            new.append(('L'+name,act(A,row),ip(pol),f[:4]if j==3 else [F(0)]*4))
        layer=new
    assert len(seen)==31
    ranks={}
    for i,(_,f,g) in enumerate(seen):
        b=f+g
        z=[F(int(i==j))for j in range(len(seen))]
        for j,y in enumerate(b.copy()):
            a=b[j]
            if not a:continue
            if j not in ranks:
                ranks[j]=(sc(b,1/a),sc(z,1/a));break
            row,k=ranks[j]
            b=sub(b,sc(row,a));z=sub(z,sc(k,a))
    assert len(ranks)==5
    v0=nodal([0,h,h/2])
    target=[F(0)]*4+v0[1:]
    d1=target.copy();co=[F(0)]*len(seen)
    for i in sorted(ranks):
        pre=d1[i]
        row,k=ranks[i]
        d1=sub(d1,sc(row,pre));co=add(co,sc(k,pre))
    assert not any(d1)
    assert [sum(co[i]*(seen[i][1]+seen[i][2])[j]for i in range(len(co)))for j in range(7)]==target
    print('31 original old word evaluation/primitive identities, full constrained pair rank 5')
    print('explicit original scalar-only fourth-word combination:',
          [(seen[i][0],str(v))for i,v in enumerate(co)if v])

def forward(theta=F(3)):
    p=REPO/'erk11-fourteen-joint-positive-shifts'/'opening.json'
    assert sha256(p.read_bytes()).hexdigest()=='cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8'
    data=json.loads(p.read_text())
    def read(q):
        n,d=q;x=ev(list(map(F,d)),theta);assert x
        return ev(list(map(F,n)),theta)/x
    assert all(read(v)for v in data['pivots'])
    A=[[read(v)/theta for v in row]for row in data['A']]
    D=[[read(v)*theta**j for v in row]for j,row in enumerate(data['Pi'])]
    assert all(len(row)==j for j,row in enumerate(A)) and sum(A[-1])==1
    assert [ev(ip(p),F(1))for p in zip(*D,strict=True)]==A[-1]+[0]
    assert D[0]==[1,0,0,0,0,0,0,0] and [sum(p)for p in zip(*D)]==[0,0,0,0,0,0,0,1]
    return A,D

def scalar(y,weights,Rv,order,rlab):
    h=y[rlab]
    Y=[y[i]for i in order]
    RR=[Rv[i-1]for i in order]
    ell,t=Y[:2]
    B=nodal([0,h])
    G=nodal([0,h,h/2])
    iB,iG=ip(B),ip(G)
    assert all(v.sign()for v in (ell-h,t-h,ell-t,ev(iG,ell),ev(G,ell),ev(iB,h)))
    base=lambda f,i:-RR[i]*(h-Y[i])*ev(ip(f),ell)/(RR[0]*(h-ell))
    coeff=lambda f,i:RR[i]*(Y[i]-ell)*ev(ip(f),h)/(h-ell)
    g21=(ev(iG,t)+base(G,1))/ev(G,ell)
    chi=(g21*ev(B,ell)-ev(iB,t)-base(B,1))/coeff(B,1)
    assert chi.sign() and g21.sign()
    q=[[R(0)]*8 for i in range(8)];q[1][0]=g21
    M=[[ev(f,z)for z in (ell,t)]for f in (B,G)]
    assert (M[0][0]*M[1][1]-M[0][1]*M[1][0]).sign()
    for i in range(2,8):
        T=[[ev(ip(f),Y[i])+base(f,i)+chi*coeff(f,i)]for f in (B,G)]
        u=solve(M,T)
        q[i][0],q[i][1]=u[0][0],u[1][0]
    # The actual (0,g) mode's second scalar primitive is precisely this nonzero transfer.
    echo=-g21*ev(iG,ell)
    assert echo.sign()
    return q,chi,echo

def strict(y,w,order,labels,L,D,gamma):
    so=[0,*order]
    W=[R(1)]*4+[R(-1)]*4+[w[i]for i in so]
    A=L+[pad(v,4+i,R(0))for i,v in enumerate(L)]
    def fput(D,x,k):
        return [dot([x**(i+k)/(i+1 if k else 1)for i in range(len(D))],p)
                for p in zip(*D,strict=True)]
    def observe(j):
        out=pad(sc(fput(D,y[j],0),-1),17,R(0))
        out[8+so.index(j)]=R(1)
        for i,l in enumerate(labels):
            if l==j:out[i]+=1/w[j];out[4+i]-=1/w[j]
        return out
    for i,l in enumerate(so):
        q=pad(fput(D,y[l],1),17,R(0))
        if i:
            for j in range(i-1):q=add(q,sc(observe(order[j]),gamma[i-1][j]))
        assert all(v.l==v.u==0 for v in q[len(A):])
        A.append(q[:len(A)])
    C0=[y[i]for i in labels]*2+[y[i]for i in so]
    FF,DD=forward()
    P=[[R(x)for x in row]for row in FF]
    E=[[R(x)for x in row]for row in DD]
    C=[R(sum(row))for row in FF]
    clocks=[]
    for i in range(16,-1,-1):
        x=1-C0[i]
        out=[W[j]*A[j][i]/W[i]for j in range(16,i,-1)]
        q=fput(E,x,1)
        for z,u in zip(out,clocks,strict=True):q=add(q,sc(fput(E,u,0),-z))
        P.append(q+out);C.append(x);clocks.append(x)
    raw=lambda j:8+16-j
    alias={raw(8):7}
    for i,l in enumerate(labels):
        u=raw(8+so.index(l));alias[raw(4+i)]=alias.get(u,u)
    keep=[i for i in range(25)if i not in alias]
    assert len(P)==25 and len(alias)==5 and len(keep)==20
    def fold(x):
        q=pad(x,25,R(0))
        return [q[i]+sum((q[j]for j,k in alias.items()if k==i),R(0))for i in keep]
    PP=[fold(P[i])for i in keep]
    BW=fold([R(0)]*8+list(reversed(W)))
    CC=[C[i]for i in keep]
    for i,row in enumerate(PP):
        assert all(v.l==v.u==0 for v in row[i:])
        for j in range(i):
            if (CC[i]-CC[j]).sign():continue
            assert any(v.sign()for v in sub(row,PP[j])),(i,j)
    return PP,BW,CC

def run():
    polynomial_word_check()
    Y,Q,w,Rv=mesh_box()
    order=(1,2,3,4,5,6,7,8)
    a,b,h=3,4,6
    A,D,v,d=old(*(Y[i]for i in (a,b,h)))
    g,chi,echo=scalar(Y,w,Rv,order,h)
    PP,BW,CC=strict(Y,w,order,[0,a,b,h],A,D,g)
    resid=dot(BW,[(x**4)*z for x,z in zip(CC,act(PP,[x**5 for x in CC]),strict=True)])-F(1,66)
    assert F(1046506,10**11)<resid.l<resid.u<F(1046507,10**11)
    print('five independent moving Jacobi parameters, nine positive cardinal weights, original R4 and true F8 rank-three head')
    print('literal 25 to 20 strict rows, every remaining equal clock compares a distinct incoming row')
    print('genuine anchored cubic map rank 2; chi:',chi,'scalar-only fourth-word second transfer:',echo)
    print('literal first withheld size-11 four-leaf/six-bush residual:',resid)
    print('PASS: exact cubic entrance through ordinary order 10, not order 11 in this example')
    return PP,BW,CC
if __name__=='__main__':
    run()
