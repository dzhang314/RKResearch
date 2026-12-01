"""Literal two-between cubic-clean twins, with actual fourth contrast."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from pathlib import Path
from math import prod
from hashlib import sha256
import os,sys
import sympy as S
ROOT=Path(os.environ.get("RK_RESEARCH_DIR",str(Path(__file__).resolve().parent.parent)))
source=ROOT/"erk12-f8-triple-shared-rankdrop-eleven"
assert sha256((source/"verify.py").read_bytes()).hexdigest()=="ec840fd4d1551acd50ecbba7a54a1442b758acddfc50109a9e333720590b381a"
assert sha256((source/"old.py").read_bytes()).hexdigest()=="3ee453e0333a92e552abcc1bf170934ebace0bf72323800c4862f3d03ddbedb3"
sys.path.insert(0,str(source))
from verify import F0,DF0,HH,dot,sol,P,attach,name
Y=S.symbols('Y')
G=S.Poly(Y*Y-S.Rational(37994219213764,22282619964893)*Y+S.Rational(1767383164760201,2451088196138230),Y)
rad=Q(G.discriminant());assert rad>0
sq=S.sqrt(rad)
K=S.QQ.algebraic_field(sq)
cast=lambda x:K.convert(S.Rational(x))
AZ,AO=K.zero,K.one
rt=K.from_sympy(sq)
lo,hi=((-cast(G.nth(1))-rt)/2,(-cast(G.nth(1))+rt)/2)
def positive(z):
    r=[Q(int(x.numerator),int(x.denominator))for x in z.to_list()]
    if len(r)<2:return len(r)==1 and r[0]>0
    a,b=r
    if a==0:return b>0
    if b==0:return a>0
    if (a>0)==(b>0):return a>0
    return (a*a*rad>b*b)==(a>0)
assert positive(lo-cast(Q(776,1000))) and positive(cast(Q(777,1000))-lo)
assert positive(hi-cast(Q(928,1000))) and positive(cast(Q(929,1000))-hi)
P0=cast(Q(1,5));ap,bp=cast(Q(1,25)),cast(Q(13,100))
y=[P0,cast(Q(3,10)),cast(Q(2,5)),cast(Q(29,50)),lo,ap,bp,hi]
allY=[AZ,*y,AO]
def mul(x,y):
    t=[AZ]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        for j,b in enumerate(y):t[i+j]+=a*b
    return t
def nod(x):
    t=[AO]
    for u in x:t=mul(t,[-u,AO])
    return t
def I(p):return [AZ]+[a/(i+1)for i,a in enumerate(p)]
def E(p,x):
    t=AZ
    for a in reversed(p):t=t*x+a
    return t
def qdot(a,b):return sum((x*y for x,y in zip(a,b)),AZ)
def extend(a,n):return list(a)+[AZ]*(n-len(a))
def plus(a,b,k=AO):
    r=max(len(a),len(b))
    return [x+k*y for x,y in zip(extend(a,r),extend(b,r))]
def vec(a,b,n):
    z=[AZ]*n
    for x,j in zip(a,b,strict=True):z[j]+=x
    return z
def RS(A,b=None):
    R=[r.copy()+([h] if b is not None else [])for r,h in zip(A,b if b is not None else [AZ]*len(A),strict=True)]
    i=0;ks=[]
    for j in range(len(A[0])):
        k=next((a for a in range(i,len(A))if R[a][j]!=AZ),None)
        if k is None:continue
        R[i],R[k]=R[k],R[i];p=R[i][j];R[i]=[v/p for v in R[i]]
        for k in range(len(R)):
            if k!=i:R[k]=plus(R[k],R[i],-R[k][j])
        ks.append(j);i+=1
        if i==len(A):break
    if b is None:return i
    assert all(row[-1]==AZ for row in R[i:])
    out=[AZ]*len(A[0])
    for k,j in enumerate(ks):out[j]=R[k][-1]
    assert all(qdot(row,out)==rhs for row,rhs in zip(A,b))
    return i,out
def rule():
    w=[];g=[]
    for i,u in enumerate(allY):
        q=nod(v for j,v in enumerate(allY)if j!=i)
        g.append(E(I(q),AO));x=g[-1]/E(q,u);w.append(x)
        assert positive(x)
    assert all(qdot(w,[u**i for u in allY])==AO/(i+1)for i in range(12))
    print("distinct quadratic-field ten-site rule, all physical cardinal masses positive and all degree-eleven moments exact",flush=True)
    return w,g

F=[[cast(x)for x in row]for row in F0];DF=[[cast(x)for x in row]for row in DF0]
def build():
    # Gauge with actual normalized p=1 and clean twins of opposite fourth Cd flows.
    p=Q(1,5);a0=Q(1,5);b0=Q(13,20);s0=Q(3,2);u0=Q(2)
    x=b0*(b0-a0)/(a0*(2-3*a0))
    L=[[],[a0],[b0-x,x]]
    oldc=[Q(0),a0,b0]
    oldd=[Q(0),-a0*a0/2,a0*x-b0*b0/2]
    assert oldd[1]*oldd[2]!=0
    Lp=sol([[Q(1)]*3,oldc,[v*v for v in oldc]],[Q(1),Q(1,2),Q(1,3)])
    assert dot(Lp,oldd)==0
    rawP=dot(Lp,[v*d for v,d in zip(oldc,oldd)])
    assert rawP!=0
    beta=u0*u0*(u0-s0)/(s0*s0)
    assert beta==Q(8,9)
    wG,g=rule()
    w=wG[1:-1];g=g[1:-1]
    # Actual pure quartic amplitudes after omitting the decoder/small-truth model.
    Ls=s0*s0/2
    Lu=u0*u0/2-beta*s0
    ms=Ls-s0**4/4
    mu=Lu+beta*s0**3-u0**4/4
    assert (ms,mu)==(-Q(9,64),-Q(1,3))
    m=(cast(2*ms)*g[1]-cast(mu)*g[2])/g[0]
    kk=m+AO/6
    gs=-cast(Q(8,3))*kk-cast(Q(2,9))
    qP=AO/2-cast(s0)*gs-cast(u0)*kk
    assert all(v!=AZ for v in (m,kk,gs,qP))
    assert qP+gs*cast(s0**3)+kk*cast(u0**3)-AO/4==m
    z=[(g[0]*(cast(2)-v/P0)+g[2]*cast(mu)/m*(v/P0-AO))/gi for v,gi in zip(y,g)]
    assert z[:3]==[AO,cast(ms)/m,cast(mu)/m]
    oldslots=[0,1,2,6,9,10,11]
    n=17;slots=oldslots;si,ui=7,8
    G=[extend([cast(p*x)for x in row],n)for row in L*2]
    G.append(vec([cast(p*x)for x in Lp],slots[:3],n))
    row=vec([cast(p*(s0-Ls)),cast(p*Ls)],[0,6],n);G.append(row)
    row=vec([cast(p*(u0-Lu-beta)),cast(p*Lu),cast(p*beta)],[0,6,si],n);G.append(row)
    raw=[-cast(Lp[1]),-cast(Lp[2]),2*qP,2*gs,2*kk]
    q=vec([P0*(1-sum(raw,AZ))]+[P0*v for v in raw],[0,1,2,6,si,ui],n)
    G.append(q)
    R=[AO/(wi*yy*(yy-1)*E(nod(x for j,x in enumerate(y)if j!=i),yy))for i,(wi,yy)in enumerate(zip(w,y))]
    lam0=[P0*qP/2,cast(p*Ls/2),cast(p*Lu/2)]
    lag=[]
    for i in range(3):
        f=nod(yy for j,yy in enumerate(y[:3])if j!=i)
        lag.append([v/E(f,y[i]) for v in f])
    Lambda=[R[i]*sum((lam0[j]*E(lag[j],yy)/R[j]for j in range(3)),AZ)for i,yy in enumerate(y)]
    assert Lambda[:3]==lam0 and Lambda[1]!=AZ
    assert all(qdot([wi*yy*(yy-1)*yy**k for wi,yy in zip(w,y)],Lambda)==AZ for k in range(5))
    oldpure=list(map(cast,(Q(0),Q(1),s0,u0)))
    M=[[v**j for v in oldpure]for j in range(4)];assert RS(M)==4
    for i in (3,4):
        t=y[i]/P0
        qu=RS(M,[t,t*t/2,t**3/3,t**4/4+z[i]*m])[1]
        q0,l0,sv,uv=[P0*v for v in qu]
        row=vec([q0,l0/2+Lambda[i],l0/2-Lambda[i],sv,uv],[0,6,9,si,ui],n)
        G.append(row)
    c=[sum(row,AZ)for row in G]
    assert c==[AZ,ap,bp]*2+[y[0],y[1],y[2],y[0],y[3],y[4]]
    D=[[AZ]*7 for _ in range(4)]
    YY=[AZ,y[0],y[3],y[4]]
    for k,x in enumerate(YY):
        card=nod(t for i,t in enumerate(YY)if i!=k)
        taps=[(0,AO)] if k==0 else ([(3,AO/2),(4,AO/2)] if k==1 else [(k+3,AO)])
        # Shared t and r are positions 5,6 in the old slot list.
        for j,s in taps:
            for u,z0 in enumerate(card):D[u][j]+=s*z0/E(card,x)
    er=lambda x:[E(v,x)for v in zip(*D)]
    ir=lambda x:[E(I(v),x)for v in zip(*D)]
    W={"":([AO]*len(c),[AO])}
    V={}
    for j in range(1,5):
        for U in product("LY",repeat=j):
            U="".join(U)
            v,f=W[U[1:]]
            W[U]=([qdot(r,v)for r in G],I(f))if U[0]=="L" else ([q*x for q,x in zip(c,v)],[AZ]+f)
            v,f=W[U]
            old=[v[j]for j in slots]
            e=plus(f,[qdot(d,old)for d in D],-AO)
            if j<=3:
                assert not any(e) and v[si]==E(f,y[1]) and v[ui]==E(f,y[2])
                assert v[6]==v[9]==E(f,y[0])
            else:V[U]=e
    WW=[ [v[i]for i in slots]for u,(v,f)in W.items()if len(u)<=3]
    c4=[c[i]**4 for i in slots]
    assert RS(WW)==6 and RS(WW+[c4])==6 and RS(list(V.values()))==2
    muov=[AZ,AZ,AZ,AO,-AO,AZ,AZ]
    assert all(qdot(muov,v)==AZ for v in WW)
    # c^4 cannot see the clean twin contrast. Use the actual homogeneous L(Cd).
    cv=[x*(aa-x*x/2)for x,aa in zip(c,W["LY"][0])]
    lv=[qdot(row,cv)for row in G]
    ov=[lv[i]for i in slots]
    assert [qdot(row,ov)for row in D]==[AZ]*4
    assert qdot(muov,ov)==2*cast(p**4*rawP)!=AZ
    assert RS(WW+[ov])==7
    assert RS([sig+[qdot(muov,[W[u][0][i]for i in slots])]for u,sig in V.items()])==3
    phys=[plus([a/2 for a in G[6]],G[9],AO/2),G[7],G[8],G[10],G[11]]
    # On all seven physical old coordinates, not just cubics, every direct row is pure.
    mP=m*P0**4
    for i,row in enumerate(phys):
        C=plus(plus(plus([row[j]for j in slots],er(y[1]),row[si]),er(y[2]),row[ui]),ir(y[i]),-AO)
        assert C==plus([z[i]*mP*w for w in D[3]],muov,Lambda[i])
    assert all(v!=AZ for v in (G[9][si],G[9][ui],G[8][si]))
    print("actual p1,s,u,p2 raw chronology, both C3-clean; homogeneous L(Cd) distinguishes, true live nonzero latent profile on every original old coordinate",flush=True)
    h=[[wi*E([cast(u)for u in f],1-x)for wi,x in zip(w,y)]for f in HH]
    late=[5,6,7]
    pairs=[(i,j)for k,i in enumerate(late)for j in [1,2]+late[:k]]
    M=[];rhs=[]
    rows={i:plus(plus(ir(y[i]),D[3],z[i]*mP),muov,Lambda[i])for i in late}
    for U,sg in V.items():
        q,f=W[U];v=[q[j]for j in slots]
        pp=AZ if U[0]=="Y" else mP*qdot(D[3],[W[U[1:]][0][j]for j in slots])
        ob={j:E(sg,y[j])+z[j]*pp for j in [1,2,5,6,7]}
        assert ob[1]==q[si]-qdot(er(y[1]),v) and ob[2]==q[ui]-qdot(er(y[2]),v)
        vals=[qdot(row,q)for row in phys]+[qdot(rows[i],v)for i in late]
        nr=plus(vals,[E(I(f),yy)for yy in y],-AO)
        for hh in h:
            M.append([hh[i]*ob[j]for i,j in pairs])
            rhs.append(-qdot(hh,nr))
    rr,gg=RS(M,rhs)
    assert rr==6 and len(gg)==9
    for i in late:
        row=vec(rows[i],slots,n)
        for (k,j),v in zip(pairs,gg):
            if i==k:
                row=plus(row,vec(er(y[j]),slots,n),-v)
                row[si if j==1 else ui if j==2 else 12+late.index(j)]+=v
        G.append(row)
    G.extend([vec(ir(AO),slots,n),[AZ]*n])
    weights=[AO]*3+[-AO]*3+[w[0]/2,w[1],w[2],w[0]/2,*w[3:],wG[-1],wG[0]]
    c=[AZ,ap,bp]*2+[y[0],y[1],y[2],y[0],*y[3:],AO,AZ]
    cmap=[16,12,13]
    assert len(c)==len(weights)==len(G)==17
    for row in G[6:]:
        for i,j in enumerate(cmap):
            f=row[j]/weights[j];row[i]+=f;row[i+3]-=f
    assert [sum(row,AZ)for row in G]==c
    assert all(not any(row[i:])for i,row in enumerate(G))
    assert all(not any(row[-2:]) for row in G)
    assert all(row[j]/weights[j]==row[i+3]/weights[i+3]for row in G for i,j in enumerate(cmap))
    test={"":([AO]*n,[AO])}
    pool=lambda v:[(v[6]+v[9])/2,v[7],v[8],*v[10:15]]
    for j in range(1,6):
        for U in product("LY",repeat=j):
            U="".join(U)
            v,f=test[U[1:]]
            test[U]=([qdot(row,v)for row in G],I(f))if U[0]=="L"else ([x*z for x,z in zip(c,v)],[AZ]+f)
            v,f=test[U]
            assert v[:3]==v[3:6]
            if j<=4:assert v[:12]==W[U][0]
            e=plus(pool(v),[E(f,u)for u in y],-AO)
            if j<=3:assert not any(e)
            if j==5 and U[0]=="L":assert all(qdot(hh,e)==AZ for hh in h)
    print("actual H affine rank six of nine, independently prescribed paid latent profile, all true L/Y profiles checked",flush=True)
    X=[1-z for z in c]
    raw=list(F);bw=[AZ]*8
    for i in range(n-1,-1,-1):
        js=list(range(n-1,i,-1));tail=[weights[j]*G[j][i]/weights[i]for j in js]
        head=[E(I(v),X[i])-qdot(tail,[E(v,X[j])for j in js])for v in zip(*DF)]
        raw.append(head+tail);bw.append(weights[i])
    ix=lambda i:8+n-1-i
    aliases={ix(j+3):ix(k)for j,k in enumerate(cmap)}
    aliases.update({ix(15):0,ix(16):7})
    A=[];b=[];where={}
    for i,row in enumerate(raw):
        assert len(row)==i
        v=[AZ]*len(A)
        for j,x in enumerate(row):v[where[j]]+=x
        if i in aliases:
            where[i]=where[aliases[i]]
            assert v==extend(A[where[i]],len(v))
            b[where[i]]+=bw[i]
        else:
            assert all(v!=extend(row,len(v))for row in A)
            where[i]=len(A);A.append(v);b.append(bw[i])
    assert len(A)==20
    ix0=[where[ix(i)]for i in [9,8,7,6]]
    assert ix0==sorted(ix0) and len(set(ix0))==4
    print("literal 25->20 exact fusions; actual distinct p2,u,s,p1 in primal",ix0,flush=True)
    return A,b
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

if __name__=="__main__":replay(*build())
