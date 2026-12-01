"""Exact seven-live nine-site rule, raw two rough twins, literal 20-stage order 11."""
from old import *
from functools import lru_cache
from math import prod
import sympy as sy
Y=sy.Symbol('Y')
G=sy.Poly(1560384847998229*Y**3-3537143732626306*Y**2+2595128621938599*Y-609940984189716,Y)
Gm=G.monic()
intervals=[(Q(507,1000),Q(508,1000)),(Q(820,1000),Q(821,1000)),(Q(938,1000),Q(939,1000))]
assert all(G.eval(a)*G.eval(b)<0 for a,b in intervals)
rt=sy.CRootOf(G.as_expr(),0)
Rad=sy.sqrt(Gm.discriminant())
K=sy.QQ.algebraic_field(rt,Rad)
assert K.mod.degree()==6
cast=lambda x:K(sy.QQ(x.numerator,x.denominator))
F0,DF0,_=P['front']()
F=[[cast(x)for x in row]for row in F0]
DF=[[cast(x)for x in row]for row in DF0]
AZ,AO=K.zero,K.one
R=K.from_sympy(rt)
R0=K.from_sympy(Rad)
f=[cast(Q(Gm.nth(i)))for i in range(4)]
der=f[1]+2*f[2]*R+3*R*R
assert der!=AZ
g1=(-f[2]-R-R0/der)/2
g2=(-f[2]-R+R0/der)/2
assert all(sum((b*x**i for i,b in enumerate(f)),AZ)==AZ for x in (R,g1,g2))
assert sum((R,g1,g2),AZ)==-f[2]
# The smallest real cubic root and the positive discriminant root fix both others.
for a,b in intervals:
    assert a<b
doubles=[Q(1,20),Q(4,25),Q(8,25),Q(17,25)]
BB=[(Q(0),Q(0)),*((z,z)for z in doubles),*intervals,(Q(1),Q(1))]
YY=[AZ,*map(cast,doubles),R,g1,g2,AO]
def narrow(a,b):
    if a==b:return a,b
    va=G.eval(a)
    for _ in range(70):
        m=(a+b)/2;z=G.eval(m)
        if not z:return m,m
        if z*va>0:a=m;va=z
        else:b=m
    return a,b
BB=[narrow(a,b)for a,b in BB]
iadd=lambda a,b:(a[0]+b[0],a[1]+b[1])
ineg=lambda a:(-a[1],-a[0])
def imul(a,b):
    u=[x*y for x in a for y in b]
    return min(u),max(u)
def idiv(a,b):
    assert b[0]*b[1]>0
    return imul(a,(1/b[1],1/b[0]))
def ibal(xs):
    w=[(Q(1),Q(1))]
    for x in xs:
        u=[(Z,Z)]*(len(w)+1)
        for j,b in enumerate(w):
            u[j]=iadd(u[j],imul(b,ineg(x)));u[j+1]=iadd(u[j+1],b)
        w=u
    return w
def mul(xs,ys):
    z=[AZ]*(len(xs)+len(ys)-1)
    for i,a in enumerate(xs):
        for j,b in enumerate(ys):z[i+j]+=a*b
    return z
def nod(xs):
    z=[AO]
    for x in xs:z=mul(z,[-x,AO])
    return z
def E(xs,x):
    y=AZ
    for u in reversed(xs):y=y*x+u
    return y
J=lambda x:[AZ]+[a/(j+1)for j,a in enumerate(x)]
qdot=lambda x,y:sum((u*v for u,v in zip(x,y)),AZ)
def extend(x,n):return list(x)+[AZ]*(n-len(x))
def plus(x,y,c=AO):
    n=max(len(x),len(y))
    return [u+c*v for u,v in zip(extend(x,n),extend(y,n),strict=True)]
def vec(x,j,n):
    z=[AZ]*n
    for a,b in zip(x,j,strict=True):z[b]+=a
    return z
def scalar_rule():
    w=[]
    for i,yi in enumerate(YY):
        f=nod(y for j,y in enumerate(YY)if i!=j)
        w.append(E(J(f),AO)/E(f,yi))
        pol=ibal(a for j,a in enumerate(BB)if i!=j)
        m=(Z,Z)
        for j,a in enumerate(pol):m=iadd(m,imul(a,(O/(j+1),O/(j+1))))
        den=(O,O)
        for j,b in enumerate(BB):
            if i!=j:den=imul(den,iadd(BB[i],ineg(b)))
        W=idiv(m,den)
        assert W[0]>0
    assert all(qdot(w,[y**j for y in YY])==AO/(j+1)for j in range(12))
    assert all(y!=AO/2 for y in YY)
    print('exact nine distinct no-midpoint scalar nodes and all degree-11 moments, positive cardinal masses certified by rational brackets',flush=True)
    return w

def lin(A,b):
    U=[list(r)+[z]for r,z in zip(A,b,strict=True)]
    n=len(A[0]);k=0;piv=[]
    for j in range(n):
        i=next((i for i in range(k,len(U))if U[i][j]!=AZ),None)
        if i is None:continue
        U[i],U[k]=U[k],U[i]
        U[k]=[v/U[k][j]for v in U[k]]
        for i in range(len(U)):
            if i!=k:U[i]=plus(U[i],U[k],-U[i][j])
        piv.append(j);k+=1
        if k==len(U):break
    assert all(r[-1]==AZ for r in U[k:]),k
    z=[AZ]*n
    for j,r in zip(piv,U):z[j]=r[-1]
    assert all(qdot(r,z)==v for r,v in zip(A,b,strict=True))
    return k,z
def assembly():
    L0,D0,W,V,nu,mp=example()
    L=[[cast(v)for v in r]for r in L0];D=[[cast(v)for v in r]for r in D0]
    mp=list(map(cast,mp));nu=cast(nu)
    mus=scalar_rule()
    ids=[3,4,1,2,5,6,7];nL=7
    y=[YY[i]for i in ids];w=[mus[i]for i in ids];x=[1-v for v in y]
    order=[3,3,4,1,2,5,6,7,8,0]
    n=16;slots=[0,1,2,6,7,8]
    HK=lambda x:x*(x-1)*(2*x-1)
    B=[AO/(w[i]*HK(x[i])*E(nod(v for j,v in enumerate(y)if i!=j),y[i]))for i in range(nL)]
    B1=(nu/B[1]-AO/B[0])/(y[1]-y[0]);B0=AO/B[0]-B1*y[0]
    z=[bi*(B0+B1*yi)for bi,yi in zip(B,y,strict=True)]
    assert z[0]==AO and z[1]==nu
    assert all(qdot([a*HK(b)*b**k for a,b in zip(w,x)],z)==AZ for k in range(5))
    Gpairs=[(i,j)for i in range(2,nL)for j in range(2,i)]
    H=[[wi*HK(xi)*(2*xi-1)**k for wi,xi in zip(w,x)]for k in (0,2)]
    m=lambda word:qdot(mp,list(map(cast,W[word[1:]][0]))) if word[0]=='L' else AZ
    eqs=[];rhs=[]
    for word,f in V.items():
        if len(word)!=4:continue
        vv=list(map(cast,f))
        assert m(word)==-E(vv,y[0])
        lv=[E(vv,yi)+zi*m(word)for yi,zi in zip(y,z)]
        for h in H:
            eqs.append([h[i]*lv[j]for i,j in Gpairs])
            rhs.append(qdot(h,[E(J(vv),yi)for yi in y]))
    rk,sol0=lin(eqs,rhs)
    assert rk==6
    Ga=[[AZ]*nL for i in y]
    for (i,j),v in zip(Gpairs,sol0):Ga[i][j]=v
    R=[extend(row,n)for row in L[:3]*2]
    R+= [vec(L[j],slots[:j],n)for j in (3,4,5)]
    for i in range(2,nL):
        f=[E(J(v),y[i])for v in zip(*D)]
        f=plus(f,mp,z[i])
        for j in range(2,i):
            f=plus(f,[E(v,y[j])for v in zip(*D)],-Ga[i][j])
        u=vec(f,slots,n)
        for j in range(2,i):u[7+j]+=Ga[i][j]
        R.append(u)
    R.append(vec([E(J(v),AO)for v in zip(*D)],slots,n))
    R.append([AZ]*n)
    wr=[AO]*3+[-AO]*3+[mus[i]/2 if i==3 else mus[i]for i in order]
    c=[YY[i]for i in [0,1,2]*2+order]
    close=[6+order.index(i)for i in (0,1,2)]
    for u in R[6:]:
        for j,k in enumerate(close):
            v=u[k]/wr[k]
            u[j]+=v;u[3+j]-=v
    assert [sum(r,AZ)for r in R]==c and all(not any(r[i:])for i,r in enumerate(R))
    assert all(not any(r[-2:])for r in R)
    assert all(u[j+3]/wr[j+3]==u[k]/wr[k]for u in R for j,k in enumerate(close))
    M={'':([AO]*n,[AO])}
    avg=lambda v:[(v[6]+v[7])/2]+v[8:14]
    for j in range(1,6):
        for letters in product('LY',repeat=j):
            g=''.join(letters)
            v,f=M[g[1:]]
            M[g]=([qdot(u,v)for u in R],J(f)) if g[0]=='L' else ([a*b for a,b in zip(c,v)],[AZ]+f)
            v,f=M[g]
            assert v[:3]==v[3:6]
            if j<=4:assert [v[i]for i in slots]==[cast(t)for t in W[g][0]]
            if j<=3:assert avg(v)==[E(f,yi)for yi in y]
            if j==4:assert plus(avg(v),[E(f,yi)for yi in y],-AO)==[u*m(g)for u in z]
            if j==5 and g[0]=='L':
                assert all(qdot(h,plus(avg(v),[E(f,yi)for yi in y],-AO))==AZ for h in H)
    assert M['LY'][0][6]!=y[0]**2/2 and M['LY'][0][7]!=y[0]**2/2
    print('three old slots truly shared: opposite raw p defects with paid cubic average, true rank-one quartic displacement, all original depth-four H reads',flush=True)
    X=[1-u for u in c];raw=list(F);bw=[AZ]*9
    for i in range(n-1,-1,-1):
        m=list(range(n-1,i,-1))
        tail=[wr[j]*R[j][i]/wr[i]for j in m]
        head=[E(J(d),X[i])-qdot(tail,[E(d,X[j])for j in m])for d in zip(*DF)]
        raw.append(head+tail);bw.append(wr[i])
    loc=lambda i:9+n-1-i
    aliases={loc(j+3):loc(k)for j,k in enumerate(close)}
    aliases.update({loc(14):0,loc(15):7})
    assert len(aliases)==5
    phys=[];ww=[];where={}
    for i,row in enumerate(raw):
        assert len(row)==i
        u=[AZ]*len(phys)
        for j,v in enumerate(row):u[where[j]]+=v
        if i in aliases:
            where[i]=where[aliases[i]]
            assert extend(phys[where[i]],len(u))==u
            ww[where[i]]+=bw[i]
        else:
            assert all(extend(row,len(u))!=u for row in phys)
            where[i]=len(phys);phys.append(u);ww.append(bw[i])
    assert list(map(len,phys))==list(range(20))
    q0,q1=where[loc(6)],where[loc(7)]
    assert q0>q1 and phys[q0][q1]!=AZ
    assert ww[q0]==ww[q1]==mus[3]/2
    print('literal 25→20 with both true endpoint folds, three actual old fusions, and separate transmitting rough p twins',flush=True)
    return phys,ww
@lru_cache(None)
def attach(t):
    u={tuple(sorted(t+((),)))}
    for j,s in enumerate(t):u.update(tuple(sorted(t[:j]+(v,)+t[j+1:]))for v in attach(s))
    return frozenset(u)
def name(t):return '['+''.join(map(name,t))+']'
def replay(A,b):
    @lru_cache(None)
    def ph(t):return [AO]*20 if not t else [prod(v)for v in zip(*(flo(s)for s in t),strict=True)]
    @lru_cache(None)
    def flo(t):return [qdot(row,ph(t))for row in A]
    T=[()];N=0
    for s in range(1,12):
        for t in T:assert qdot(b,ph(t))*P['fac'](t)==AO,(s,name(t))
        N+=len(T);T=sorted({u for v in T for u in attach(v)})
        print('exact rooted count through',s,N,flush=True)
    assert N==3047 and len(T)==4766
    for t in T:
        err=qdot(b,ph(t))*P['fac'](t)-AO
        if err!=AZ:
            print('first original size12 failure',name(t),K.to_sympy(err).evalf(13),flush=True)
            break
    else:raise AssertionError('This would be an upper!')
if __name__=='__main__':replay(*assembly())
