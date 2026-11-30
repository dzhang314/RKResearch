"""Literal moved-e fourth-moment pulse on a real root-defined paid prefix."""
from ingress import *
from bound import Fp,ww,families,nsize,pzero,pure
from flint import nmod_poly
RAT=list(map(Q,['1/10','1/3','2/5','11/25','3/5']))

def prepare():
    ing=ingress();P,mm=atom(ing)
    x,y,e=ing['x'],ing['y'],ing['e'];J4=tpoly(J);H=tpoly(ing['H'])
    W=tpoly(wm(D,lambda p:sum(v/Q((j+1)*(j+2))for j,v in enumerate(co(p)))))
    B7=nod([x,y,*map(cf,RAT)])
    reserve=cf(Q(1,10**18))
    R=rem(mul(mul([-e,F(1)],[F(1),F(-1)]),invmod(mul(B7,W),J4)),J4)[1]
    P4=plus(J4,scale(R,reserve));N=mul(B7,P4)
    assert len(P4)==5 and len(N)==12 and N[-1]==1
    chk=plus(mul(N,W),scale(mul([-e,F(1)],[F(1),F(-1)]),-reserve))
    assert not rem(chk,J4)[1]
    q0=cf(Q(1,42));qe=cf(Q(64,525));p0=q0-reserve/(H[1]*N[0])
    assert p0
    iy=ing['I'][1]
    cm=lambda u:pol(ur(u),iy)
    boxes=[(8,9),(26,27),(73,74),(91,92)]
    cond=lambda p:[ibro([cm(v)for v in p],RF(a,100),RF(b,100),150)for a,b in boxes]
    pr=cond(P4);rr=cond(J4)
    c=[I(0),I(RF(3,20)),iy,I(RF(1,2)),I(1),*map(lambda q:I(RF(str(q))),RAT),*pr,*rr]
    assert all((a-b).sign()for i,a in enumerate(c)for b in c[:i])
    for t in pr:
        assert pol([cm(v)for v in diff(N)],t).sign()and pol([cm(v)for v in H],t).sign()
    assert cm(p0).sign()
    log('Exact real paid ordinary split roots:',[r.show()for r in pr])
    log('Real moved-hole fourth pulse and ordinary reserve are consistently guarded.')
    return dict(x=x,y=y,e=e,P4=P4,N=N,H=H,m=co(ing['M']),P=P,B0=p0,q0=q0,qE=qe,eps=reserve)

def split(d,limit=2):
    names=('x','y','e','P4','N','H','P','B0','q0','qE','eps')
    reps={k:[ur(u)for u in d[k]]if isinstance(d[k],list)else ur(d[k])for k in names}
    C=lambda v:Fp(v).v
    count=0
    for p in s.primerange(2000,500000):
        Fp.p=p
        try:
            m=nmod_poly([C(v)for v in d['m']],p)
            for y,k in m.roots():
                cv=lambda al:pol(list(map(Fp,al)),Fp(int(y)))
                U={k:[cv(v)for v in reps[k]]if isinstance(d[k],list)else cv(reps[k])for k in names}
                rr=nmod_poly([v.v for v in U['P4']],p).roots()
                if len(rr)!=4:continue
                pts=[int(q)for q,w in rr]
                all0=pts+[U['x'].v,U['y'].v,U['e'].v,0,1]+[C(q)for q in RAT]
                if len(set(all0))!=len(all0):continue
                if not all(pol(U['H'],Fp(v))for v in pts):continue
                yield U,list(map(Fp,pts))
                count+=1
                if count>=limit:return
        except (ValueError,ZeroDivisionError):
            continue
    assert count>=limit

def literal(d,pr):
    x,y,e=d['x'],d['y'],d['e'];z=Fp(0);one=Fp(1);H=d['H'];N=d['N']
    A=[[Fp(Q(v)*E0)for v in rr.split()]for rr in rows]
    B6=[Fp(Q(v)*E0)for v in weights.split()]
    V6=shape(A,T6)
    assert all(eq(B6,w)==e**size(t)/size(t)for t,w in V6.items())
    A.append(rect([V6[t]for t in T4],[x**size(t)/size(t)for t in T4],6,Fp,True))
    der=[(eq(A[7],V6[t])-x**size(t)/size(t))/pol(H,x)for t in T5]
    V5=shape(A,T5)
    A.append(rect(list(V5.values()),[y**size(t)/size(t)+r*pol(H,y)for t,r in zip(T5,der,strict=True)],8,Fp,True))
    V5=list(shape(A,T5).values())
    U=[rect(V5,[one/j if size(t)==j else z for t in T5],9,Fp,True)for j in range(1,6)]
    U.append(rect(V5,der,9,Fp,True))
    A.append(B6+[z,z])
    c=[sum(r,z)for r in A]
    T=list(shape(A,T5).values())
    eunit=rect(V5,[-v[-1]for v in T],9,Fp,True)+[one]
    assert A[8][7]and all(not eq(eunit,v)for v in T)
    for q in [*map(Fp,RAT),*pr]:
        row=[sum(u*q**(j+1)for j,u in enumerate(ct[:5]))+ct[5]*pol(H,q)for ct in zip(*U,strict=True)]
        A.append(row+[z]*(len(A)-9));c.append(q)
    ix=[0,7,8,*range(10,19)]
    den=lambda i:prod(c[i]-c[j]for j in ix if i!=j)
    nu=[one/den(i)if i in ix else z for i in range(19)]
    nv=[a*b for a,b in zip(nu,c,strict=True)]
    bw=lambda t:-d['eps']/(pol(H,t)*pol(diff(N),t))
    b=[d['B0']]+[z]*6+[bw(x),bw(y),d['qE']/(1-e)]+[bw(t)for t in c[10:]]
    p=[u*(1-t)for u,t in zip(b,c,strict=True)]
    assert all(p[i]for i in [*ix,9])
    before=[]
    for j in range(4):before.append(ww(A,[u*t**j for u,t in zip(p,c,strict=True)]))
    assert all(rank([r[:k]for r in shape(A,T6).values()])==k for k in range(9,13))
    assert any(eq(eunit,f[:10])for f in shape(A,T6).values())
    for i in range(10,19):A[i]=[u+v*pol(d['P'],c[i])for u,v in zip(A[i],eunit+[z]*(i-10),strict=True)]
    after=[ww(A,[u*t**j for u,t in zip(p,c,strict=True)])for j in range(4)]
    assert before[:3]==after[:3]
    assert [u-v for u,v in zip(after[3],before[3],strict=True)]==eunit+[z]*9
    q0=d['q0']
    A.append([(u-v)/q0 for u,v in zip(p,ww(A,b),strict=True)])
    c.append(one);b.append(q0);p.append(z);nu.append(z);nv.append(z)
    assert [sum(r,z)for r in A]==c and ww(A,b)==p
    return A,c,b,p,nu,nv

def replay(q):
    A,c,b,p,nu,nv=q
    U={};ct=[0]*4
    for t in families(12):
        n=nsize(t);flat=all(nsize(u)<=5 for u in t)
        if n>10 and not flat:continue
        r=[prod((U[u][i]for u in t),start=Fp(1))for i in range(20)]
        if n<=10:
            assert not(eq(nu,r) or eq(nv,r));ct[0]+=1
            U[t]=[n*eq(w,r[:i])for i,w in enumerate(A)]
        if n<=7:assert eq(b,r)==Fp(1)/n;ct[1]+=1
        if flat and n<=11:assert eq(p,r)==pzero(t);ct[2]+=1
        if flat:assert eq(b,r)==Fp(1)/n;ct[3]+=1
    assert ct==[1205,85,572,913]
    print('Independent true original shape split replay',Fp.p,ct,'both V10, ordinary7, flat11/12; exactly (0,0,0,unit e tap).',flush=True)

if __name__=='__main__':
    z=prepare()
    for d,tr in split(z):replay(literal(d,tr))
