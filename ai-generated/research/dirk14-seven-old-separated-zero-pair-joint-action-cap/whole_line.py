"""Clear only the true h pivot; keep all untied D2 departures along the exact h line."""
from d2_join import line
from h_pencil import o,ring,det
from functools import reduce
from itertools import combinations

def axis(L):
    dat,m,oldpivot,ap,lin,dH,hH=L
    T,N,h0,hi,di,K=dat
    G=T.G;Z=G.Z;O=G.O
    E,_=T.extra
    ds=[T.dual(v,2)for v in T.coord]
    Uh=[];Dg=[]
    for v in K:
        y=[G.dot(r,v)for r in ds]
        if o.rank(Dg+[y])>len(Dg):Dg.append(y);Uh.append(v)
    assert len(Dg)==2
    F=E+T.hlin+ds
    a0=G.affine(F,[Z]*len(F))
    assert a0[:2]==(39,39) and len(a0[3])==6
    K=a0[3]
    P,t,s,v=ring("tau,s,v",G.K)
    Fq=T.rep[0]
    V=[T.duald(q,h0)for q in Fq];W=[T.duald(q,hH)for q in Fq]
    J=lambda r,u:P.one*G.dot(r,u)
    coef=lambda r,k:J(V[r],k)+t*G.dot(W[r],k)
    C=[[coef(r,k)for k in K]for r in range(4)]
    ro,co=next((i,j)for i in combinations(range(4),2)for j in combinations(range(6),2)
               if det([[C[r][k]for k in j]for r in i],P).get((0,0,0),Z))
    pp=det([[C[r][k]for k in co]for r in ro],P)
    hbase=sum((t**sum(e)*G.pro(z**i if i else O for z,i in zip(lin,e))*u
               for e,u in oldpivot.items()),P.zero)
    assert pp.monic()==hbase.monic() and pp.get((0,0,0),Z)
    co1=[j for j in range(6)if j not in co]
    def cr(b):
        a,b0=C[ro[0]][co[0]],C[ro[0]][co[1]]
        c,d=C[ro[1]][co[0]],C[ro[1]][co[1]]
        return d*b[0]-b0*b[1],a*b[1]-c*b[0]
    de=[dH,*Uh]
    act=[T.act(N,q)for q in Fq]
    b=[-P.one*G.dot(h0,a)-t*G.dot(hH,a)-t*coef(i,de[0])-t*s*coef(i,de[1])-t*v*coef(i,de[2])
       for i,a in enumerate(act)]
    c=cr([b[i]for i in ro])
    assert all(pp*b[i]==sum((j*C[i][k]for j,k in zip(c,co)),P.zero)for i in range(4))
    nc=[]
    for k in co1:
        dd=cr([-C[i][k]for i in ro])
        assert all(pp*C[i][k]+sum((j*C[i][l]for j,l in zip(dd,co)),P.zero)==P.zero for i in range(4))
        nc.append((k,dd))
    x,y=T.xx[-1],T.xx[-2]
    la=2*(3*x-y)*(x-y)/(3*x*x)
    D0=[G.dot(r,dH)-la*h for r,h in zip(ds,hH)]
    assert o.rank(Dg+[D0])==3
    d0,d1,d2=D0,*Dg
    def act_line(z,i):
        return P.one*G.dot(z,act[i])+t*J(T.duald(Fq[i],z),de[0])+t*s*J(T.duald(Fq[i],z),de[1])+t*v*J(T.duald(Fq[i],z),de[2])
    AC=[];BB=[]
    for i,q in enumerate(Fq):
        L=[T.duald(q,w)for w in (d0,d1,d2)]
        lc=lambda k:J(L[0],k)+s*J(L[1],k)+v*J(L[2],k)
        AC.append([pp*lc(K[k])+sum((a*lc(K[j])for a,j in zip(dd,co)),P.zero)for k,dd in nc])
        f0=act_line(d0,i)+s*act_line(d1,i)+v*act_line(d2,i)
        BB.append(-pp*f0-sum((a*lc(K[j])for a,j in zip(c,co)),P.zero))
    return T,P,C,b,pp,AC,BB
