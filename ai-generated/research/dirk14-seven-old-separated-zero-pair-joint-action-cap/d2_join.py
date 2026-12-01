"""First exact moving-h section and normalized untied D2 join."""
from h_pencil import go,det,o,ring
from functools import reduce

def line():
    data,M,(piv,ls,ap)=go()
    T,N,h,hi,di,K=data
    G=T.G;Z=G.Z;O=G.O
    P,C,b,ev=M
    mon=[(1,0,0),(0,1,0),(0,0,1)]
    assert len(ls)==2 and all(max(map(sum,p))==1 for p in ls)
    rows=[[p.get(i,Z)for i in mon]for p in ls]
    assert all(not p.get((0,0,0),Z)for p in ls)
    r=G.affine(rows,[Z]*2)
    assert r[:2]==(2,2) and len(r[3])==1
    lin=r[3][0]
    hd=[G.dot(q,lin)for q in zip(*hi)]
    ch=[G.dot(q,lin)for q in zip(*di)]
    assert T.atr(T.add(N,ch),T.d)==[a+b for a,b in zip(h,hd)]
    print("The true moving h line has independent affine direction.",flush=True)
    return data,M,piv,ap,lin,ch,hd

def eqs(U):
    T,N1,h,im,its,K,df=U
    G=T.G;Z=G.Z;O=G.O
    P,s,t=ring("s,t",G.K)
    mon=(P.one,s,t)
    D=(df,*im)
    Nt=(N1,*[[[a-b for a,b in zip(row,v)]for row,v in zip(T.add(N1,k),N1)]for k in its])
    C=[];b=[]
    for z in T.rep[0]:
        L=[T.duald(z,d)for d in D]
        C.append([sum((p*G.dot(m,k)for p,m in zip(mon,L)),P.zero)for k in K])
        V=[T.act(a,z)for a in Nt]
        b.append(-sum((mon[i]*mon[j]*G.dot(w,u)for i,w in enumerate(D)
                       for j,u in enumerate(V)),P.zero))
    def ev(p,uv):
        return sum((a*(uv[0]**i if i else O)*(uv[1]**j if j else O)
                    for (i,j),a in p.items()),Z)
    r=0
    for uv in [(Z,Z),(O,Z),(Z,O),(O,O),(-O,O),(O,-O),(-O,-O)]:
        c=[[ev(p,uv)for p in a]for a in C]
        p0=[];ri=[]
        for i,v in enumerate(c):
            if o.rank(p0+[v])>len(p0):p0.append(v);ri.append(i)
        if len(p0)<=r:continue
        r=len(p0);R=ri
        p1=[];S=[]
        for j,v in enumerate(zip(*p0)):
            if o.rank(p1+[v])>len(p1):p1.append(v);S.append(j)
    cdet=lambda M,RR,SS:det([[M[i][j]for j in SS]for i in RR],P)
    OR=[i for i in range(len(C))if i not in R]
    OS=[j for j in range(len(K))if j not in S]
    piv=cdet(C,R,S)
    assert piv
    assert all(not cdet(C,R+[i],S+[j])for i in OR for j in OS)
    M=[r+[h]for r,h in zip(C,b)]
    aa=[cdet(M,R+[i],S+[len(K)])for i in OR]
    gg=reduce(lambda p,q:p.gcd(q),aa,P.zero)
    deg=lambda p:max(map(sum,p),default=-1)
    assert len(C)==4 and len(K)==4 and r==1
    assert [deg(piv),*map(deg,aa),deg(gg)]==[1,2,2,2,1]
    assert gg.monic()==piv.monic()
    q=[a.exquo(gg)for a in aa]
    assert list(map(deg,q))==[1,1,1]
    return P,C,b,ev,piv,aa,gg,q
