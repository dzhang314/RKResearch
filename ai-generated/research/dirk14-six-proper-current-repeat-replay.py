#!/usr/bin/env python3
"""Six-proper current-repeat guards and exact local square-form signs.

Shares the finite-field helpers of dirk14-external-clock-replay.py.
"""
from itertools import permutations
from pathlib import Path
from runpy import run_path

from fractions import Fraction as F
from math import prod

class I:
    def __init__(self,a,b=None):
        if isinstance(a,I):self.a,self.b=a.a,a.b
        else:self.a,self.b=F(a),F(a) if b is None else F(b)
    def __add__(x,y):
        y=I(y)
        return I(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x):return I(-x.b,-x.a)
    def __sub__(x,y):return x+-I(y)
    def __rsub__(x,y):return I(y)+-x
    def __mul__(x,y):
        y=I(y);V=[u*v for u in (x.a,x.b) for v in (y.a,y.b)]
        return I(min(V),max(V))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=I(y);assert y.a*y.b>0
        return x*I(1/y.b,1/y.a)
    def __rtruediv__(x,y):return I(y)/x
    def __pow__(x,j):
        assert j>=0
        return prod([x]*j)
    def lohi(x): return float(x.a),float(x.b)

def ev(F,x):
    y=0
    for f in reversed(F):y=x*y+f
    return y
D=[1,-27,225,-825,1485,-1287,429]
def isolate(a,b):
    a,b=F(a,1000),F(b,1000);s,t=ev(D,a),ev(D,b);assert s*t<0
    for j in range(100):
        m=(a+b)/2;v=ev(D,m);assert v
        if v*s>0:a=m;s=v
        else:b=m;t=v
    return I(a,b)
S=[isolate(a,b) for a,b in [(64,65),(204,205),(395,396),(604,605),(795,796),(935,936)]]
def hull(T):
    f=[1]
    for x in T:f=[(f[j-1] if j else 0)-x*(f[j] if j<len(f) else 0) for j in range(len(f)+1)]
    return f
def intat(f,x):return x*ev([v/(i+1) if isinstance(v,I) else F(v,i+1) for i,v in enumerate(f)],x)
tor=[]
for j,a in enumerate(S):
    W={i:intat(hull([0,*[y for k,y in enumerate(S) if i!=k]]),a)/
       (x*prod(x-y for k,y in enumerate(S) if k!=i)) for i,x in enumerate(S)}
    H=[sum(x**k/(W[i]*prod(x-y for j,y in enumerate(S) if i!=j)**2)
           for i,x in enumerate(S)) for k in range(3)]
    det=H[0]*H[2]-H[1]**2
    tor.append(det.lohi())
    if j in (3,4):
        assert det.b<0
    else:
        assert det.a>0 and H[0].a*H[0].b>0
    if j==4:assert F(-211_000_000_000)<det.a<det.b<F(-210_000_000_000)
print("local cubic-square form: definite, definite, definite, indefinite, indefinite, definite")

helpers=run_path(str(Path(__file__).with_name("dirk14-external-clock-replay.py")))["helpers"]
for p,S,want in (
    (1237,[184,435,507,731,803,1054],[33,104,397,570,1028,939,244]),
    (100279,[26138,39768,49844,50436,60512,74142],
     [21935,65546,98588,71068,38212,10991,56018]),
):
    inv,hull,ev,card,J,det,_,_=helpers(p,S)
    stats=[1]*7
    mu=lambda k:inv((k+2)*(k+3))
    Gram=[[mu(i+j) for j in range(5)] for i in range(5)]
    idet=inv(det(Gram))
    Q5=[0,*[det([[-mu(i+5) if j==k else v for j,v in enumerate(row)]
                  for i,row in enumerate(Gram)])*idet%p for k in range(5)],1]
    for a in S:
        D=[x for x in S if x!=a]
        W={x:J(card([0,*S],x),a) for x in S}
        assert all(W.values())
        PD=lambda x,U:prod(x-y for y in U if y!=x)%p
        c=[sum(x**j*inv(W[x]*PD(x,[0,*S])*PD(x,D)) for x in D)%p for j in range(3)]
        q=sum(inv(W[x]*PD(x,D)**2) for x in D)%p
        P=lambda x:x*(35*x**3-60*a*x*x+30*a*a*x-4*a**3)%p
        R=[sum(card(S,x)[j]*W[x]*PD(x,S)*P(x) for x in S)%p for j in range(6)]
        assert not any(R[3:])
        h=[sum(x**j*inv(W[x]*PD(x,S)**2) for x in S)%p for j in range(3)]
        F2=[R[2],-R[1],R[0]]
        G2=[h[0],2*h[1],h[2]]
        k=det([F2+[0],[0]+F2,G2+[0],[0]+G2])%p
        H=hull([0,*D])
        int2=a*a*ev([y*inv((j+1)*(j+2))%p for j,y in enumerate(H)],a)%p
        vals=[prod(W.values()),c[0]*c[2]-c[1]**2,q,k,ev(Q5,a),int2]
        assert all(z%p for z in vals),(p,a,vals)
        stats=[x*y%p for x,y in zip(stats[:6],vals)]+[stats[6]]
        for t in D:
            U=[x for x in D if x!=t]
            L=[sum(x**j*inv(W[x]*PD(x,S)*x*PD(x,U)) for x in U)%p for j in range(2)]
            z=(h[0]*L[1]**2-2*h[1]*L[0]*L[1]+h[2]*L[0]**2)%p
            assert z,(p,a,t)
            stats[6]=stats[6]*z%p
    assert stats==want
    print("six-proper current repeat:",p,[6,6,6,6,6,6,30],stats)


# Global elimination of the previously isolated physical-eight residual.
def check_physical_eight_final():
    from itertools import combinations

    provider=run_path(str(Path(__file__).with_name("dirk14-external-clock-replay.py")))
    for p,S,want in (
        (1237,[184,435,507,731,803,1054],[991,817,1180]),
        (100279,[26138,39768,49844,50436,60512,74142],[80934,71825,30793]),
    ):
        I,hull,ev,card,J,det,_,_=provider["helpers"](p,S)
        resultant=lambda a,b:provider["binary_resultant"](a,b,det)
        def add(a,b):
            h=[0]*max(len(a),len(b))
            for i,x in enumerate(a): h[i]+=x
            for i,x in enumerate(b): h[i]+=x
            return [x%p for x in h]
        def sc(a,v): return [x*v%p for x in a]
        def mul(a,b):
            h=[0]*(len(a)+len(b)-1)
            for i,x in enumerate(a):
                for j,y in enumerate(b): h[i+j]+=x*y
            return [x%p for x in h]
        def sm(V):
            a=[0]
            for b in V: a=add(a,b)
            return a
        def Jp(k,x): return x**(k+1)*I(k+1)%p
        def solve(P,M):
            return {x:sc(sm(sc(b,v) for v,b in zip(card(P,x),M)),I(x)) for x in P}

        values=[[] for _ in range(3)]
        PD={u:prod(u-v for v in S if v!=u)%p for u in S}
        W={x:{u:J(card([0,*S],u),x) for u in S} for x in S}
        assert all(w for ww in W.values() for w in ww.values())
        L=lambda A,x:sm(sc(A[u],W[x][u]) for u in S)

        for a in S:
            K={x:W[a][x]*PD[x]%p for x in S}
            h=[sum(x**j*I(W[a][x]*PD[x]**2) for x in S)%p for j in range(3)]
            assert (h[0]*h[2]-h[1]**2)%p
            square=[h[0],2*h[1],h[2]]
            d={x:sc([1,x],I(K[x])) for x in S}
            for omit in S:
                B=[x for x in S if x!=omit]
                values[0].append(sum(I(W[a][x]*prod(x-y for y in B if y!=x)**2) for x in B)%p)

            # Original first three proper nodes: real current taps in the
            # affine-fourth case, with only the guarded z_u,z_v cleared.
            for u,v,w in permutations([x for x in S if x!=a],3):
                d0=u**3*I(6)%p
                fuv=mul(d[u],d[v])
                av=solve((u,v),[sc(d[u],Jp(1,v)),add(sc(d[u],Jp(2,v)),sc(d[v],d0))])
                Ev=add(sm(sc(g,x**3) for x,g in av.items()),sc(d[u],-Jp(3,v)))
                Nv=sm(mul(g,sc(d[x],d0)) for x,g in av.items())
                s=(w-u)*I(v-u)%p
                B3=add(sc(mul(d[w],d[v]),(1-s)*d0*3*u*I(2)),sc(mul(Ev,d[w]),s))
                aw=solve((u,v,w),[sc(fuv,Jp(1,w)),
                    add(sc(fuv,Jp(2,w)),sc(mul(d[v],d[w]),d0)),add(sc(fuv,Jp(3,w)),B3)])
                Nw=sm(mul(g,sc(d[x],d0)) for x,g in aw.items())
                pred=mul(d[w],add(sc(fuv,(1-s)*d0*u*I(2)),sc(Nv,s)))
                residual=add(Nw,sc(pred,-1))
                assert len(residual)==4
                values[1].append(resultant(square,residual))

            for x in S:
                if x==a:continue
                for H in combinations(S,3):
                    if a not in H or x not in H:continue
                    f={v:sc(d[v],prod(v-k for k in H)) for v in S}
                    values[2].append(resultant(square,L(f,x)))

        counts=list(map(len,values))
        products=[prod(V)%p for V in values]
        assert counts==[36,360,120] and products==want and all(products)
        print("six-proper physical-eight final gates:",p,counts,products)


check_physical_eight_final()

# The physical-nine supplemental branch preserves the default bytes and checks.
if '--physical-nine' in __import__('sys').argv[1:]:
    from itertools import combinations
    N=run_path(str(Path(__file__).with_name('dirk14-external-clock-replay.py')))
    p=1237
    S=[184,435,507,731,803,1054]
    inv,hull,ev,card,J,det,_,_=N['helpers'](p,S)
    PD={x:prod(x-y for y in S if y!=x)%p for x in S}

    def trim(F):
     while F and not F[-1]:F.pop()
     return F
    def add(F,G):
     return trim([((F[i] if i<len(F) else 0)+(G[i] if i<len(G) else 0))%p for i in range(max(len(F),len(G)))])
    def sm(F,a):return trim([x*a%p for x in F])
    def sub(F,G):return add(F,sm(G,-1))
    def adds(*F):
     a=[]
     for x in F:a=add(a,x)
     return a
    def mul(F,G):
     if not F or not G:return []
     H=[0]*(len(F)+len(G)-1)
     for i,x in enumerate(F):
      for j,y in enumerate(G):H[i+j]=(H[i+j]+x*y)%p
     return trim(H)
    def rem(F,G):
     F=F[:];a=inv(G[-1]);D=[0]*max(0,(len(F)-len(G)+1))
     while len(F)>=len(G):
      j=len(F)-len(G);u=F[-1]*a%p;D[j]=u
      F=trim([x-u*(G[i-j] if j<=i<j+len(G) else 0) for i,x in enumerate(F)])
      F=trim([x%p for x in F])
     return D,F
    def gcd(F,G):
     while G:F,G=G,rem(F,G)[1]
     return sm(F,inv(F[-1])) if F else []
    def data(a,t):
     B=[x for x in S if x not in (a,t)]
     W={x:J(card([0,*S],x),a) for x in S}
     assert all(W.values())
     U={x:W[x]*x*PD[x]%p for x in S}
     L=[sum(x**j*inv(U[x]*prod(x-y for y in B if y!=x)) for x in B)%p for j in range(2)]
     M=[L[1],-L[0]]
     Rw=[sum(card(B,x)[j]*ev(M,x)*inv(U[x]) for x in B)%p for j in range(4)]
     assert not Rw[3]
     cofactor=[L[0],prod(ev(M,x) for x in S)%p,Rw[2],
               (Rw[0]*M[1]**2-Rw[1]*M[0]*M[1]+Rw[2]*M[0]**2)%p]
     assert all(cofactor)
     D={x:ev(M,x)*inv(W[x]*PD[x])%p for x in B}
     q=[sum(card(B,x)[j]*D[x]*inv(x) for x in B)%p for j in range(4)]
     assert not q[3]
     P=mul(hull((0,a,t)),q[:3])
     assert not J(P,a) and not J([0]+P,a)
     jt=J(P,t)
     Q={y:sum(ev(card(B,x),y)*D[x] for x in B)%p for y in (a,t)}
     R={y:sum(ev(card(B,x),y)*J(P,x)*inv(D[x]) for x in B)%p for y in (a,t)}
     t_pivot=(Q[t]*R[t]-jt)%p
     assert jt and t_pivot
     Den=[(-jt)%p,R[t]]
     Bn=sub(sm(Den,Q[a]),sm([0,Q[t],-1],R[a]))
     h={x:sm(Den,D[x]) for x in B}
     h[a],h[t]=Bn,[0,*Den]
     return h,Den,cofactor,[jt,R[t],Bn[2],t_pivot]
    def mom(x,j):return x**(j+1)*inv(j+1)%p
    def weights(U,m):
     return {x:sm(adds(*[sm(s,d) for s,d in zip(m,card(U,x))]),inv(x)) for x in U}
    def muladd(tap,h,typ):
     return adds(*[sm(mul(a,h[x]),x**typ) for x,a in tap.items()])
    def scalar(tap,scale,y,typ):
     return sub(adds(*[sm(a,x**typ) for x,a in tap.items()]),sm(scale,mom(y,typ)))
    def aff(u,v,x,A,B):
     return adds(sm(A,ev(card((u,v),u),x)),sm(B,ev(card((u,v),v),x)))
    def quad(u,v,w,x,A,B,C):
     return adds(*[sm(a,ev(card((u,v,w),t),x)) for a,t in zip((A,B,C),(u,v,w))])
    def fs(h,u,v,w,x):
     Hu,Hv,Hw,Hx=(h[y] for y in (u,v,w,x))
     c=mom(u,2)*inv(2)%p # u**3/6
     HvHu=mul(Hu,Hv);HvHw=mul(Hv,Hw);Pre=mul(HvHu,Hw)
     tap_v=weights((u,v),(sm(Hu,mom(v,1)),adds(sm(Hu,mom(v,2)),sm(Hv,c))))
     E_v=sm(scalar(tap_v,Hu,v,3),inv(c))
     F_v=sm(scalar(tap_v,Hu,v,4),inv(c))
     Z_v=muladd(tap_v,h,0);Y_v=muladd(tap_v,h,1)
     E_u=3*u*inv(2)%p;F_u=9*u*u*inv(5)%p;Z_u=u*inv(2)%p;Y_u=u*u*inv(2)%p
     # F_u = ((u/2)u^4-u^5/5)/(u^3/6) = 9u²/5
     E_w=aff(u,v,w,sm(Hv,E_u),E_v)
     Z_w=aff(u,v,w,sm(HvHu,Z_u),Z_v)
     tap_w=weights((u,v,w),(sm(HvHu,mom(w,1)),adds(sm(HvHu,mom(w,2)),sm(mul(Hv,Hw),c)),
            adds(sm(HvHu,mom(w,3)),sm(mul(E_w,Hw),c))))
     F0=sub(muladd(tap_w,h,0),mul(Z_w,Hw))
     F_w=sm(scalar(tap_w,HvHu,w,4),inv(c))
     Y_w=muladd(tap_w,h,1)
     E_x=aff(u,v,x,sm(Hv,E_u),E_v)
     Z_x=aff(u,v,x,sm(HvHu,Z_u),Z_v)
     F_x=quad(u,v,w,x,sm(HvHw,F_u),mul(F_v,Hw),F_w)
     Y_x=quad(u,v,w,x,sm(Pre,Y_u),mul(Y_v,Hw),Y_w)
     tap_x=weights((u,v,w,x),(sm(Pre,mom(x,1)),adds(sm(Pre,mom(x,2)),sm(mul(HvHw,Hx),c)),
            adds(sm(Pre,mom(x,3)),sm(mul(mul(E_x,Hw),Hx),c)),adds(sm(Pre,mom(x,4)),sm(mul(F_x,Hx),c))))
     F1=sub(muladd(tap_x,h,0),mul(mul(Z_x,Hw),Hx))
     F2=sub(muladd(tap_x,h,1),mul(Y_x,Hx))
     return F0,F1,F2

    def bound(D,u,v,w,x):
     H,V,W,X=(D[j] for j in (u,v,w,x))
     tap_v=max(H,V)
     Ev=Fv=tap_v
     Zv=tap_v+max(H,V)
     Ew=max(V,Ev)
     Zw=max(H+V,Zv)
     tap_w=max(H+V,V+W,Ew+W)
     F0=max(tap_w+max(H,V,W),Zw+W)
     Fw=max(tap_w,H+V)
     Yw=tap_w+max(H,V,W)
     Fx=max(V+W,Fv+W,Fw)
     Yx=max(H+V+W,Zv+W,Yw)
     tap_x=max(H+V+W,V+W+X,Ew+W+X,Fx+X)
     F1=max(tap_x+max(H,V,W,X),Zw+W+X)
     F2=max(tap_x+max(H,V,W,X),Yx+X)
     return F0,F1,F2

    def accumulate(F,G):
     return [x*(y%p)%p for x,y in zip(F,G)]

    primitive=[1]*4
    cofactor=[1]*4
    counts=[0]*3
    cyclic=[[1,1] for _ in counts]
    for a,t in permutations(S,2):
     h,D,bases,guard=data(a,t)
     assert len(D)==2 and all(guard)
     cofactor=accumulate(cofactor,bases)
     primitive=accumulate(primitive,guard)
     for u,v,w,x in permutations(S,4):
      F=fs(h,u,v,w,x)
      upper=bound({j:len(h[j])-1 for j in h},u,v,w,x)
      v0=next(i for i,(q,k) in enumerate(zip(F,upper)) if len(q)==k+1)
      k=1 if a in (u,v,w) else 2 if a==x else 3
      factor=[1]
      for _ in range(k):factor=mul(factor,D)
      Q=[]
      for q in F:
       quotient,remainder=rem(q,factor)
       assert not remainder,(p,a,t,u,v,w,x)
       Q.append(quotient)
      assert gcd(gcd(Q[0],Q[1]),Q[2])==[1],(p,a,t,u,v,w,x)
      counts[k-1]+=1
      cyclic[k-1]=accumulate(cyclic[k-1],[Q[v0][-1],int(v0+1)])
    assert counts==[5400,1800,3600]
    assert cyclic==[[307,1137],[75,64],[774,385]]
    assert cofactor==[404,712,915,615]
    assert primitive==[739,905,987,1116]
    print('physical-nine cyclic roles:',p,counts,cyclic)
    print('affine cubic cofactor checks:',p,cofactor,'primitive and cleared denominators:',primitive)


    # Two hidden genuine fifth coordinates, at a or at the dirty head.
    # On the five proper measurements z has shape X(A Q2+B Q3).
    rank_test=1;rank_count=0
    for a in S:
     D=[x for x in S if x!=a]
     Q=[[0,a*a,-5*a,5],[0,-a**3,9*a*a,-21*a,14]]
     for B in combinations(D,4):
      F=[]
      for j in range(2):
       poly=[0]*5
       for x in B:
        value=[J([0]*j+q,x) for q in Q]
        for y in B:
         if x!=y:value=mul(value,[ev(q,y) for q in Q])
        weight=inv(prod(x-y for y in B if y!=x))
        poly=[(z+weight*t)%p for z,t in zip(poly,value+[0]*(5-len(value)))]
       F.append(poly)
      res=N["binary_resultant"](*F,det)
      assert res,(a,B)
      rank_count+=1;rank_test=rank_test*res%p
    assert (rank_count,rank_test)==(30,1007)
    print('physical-nine off-current fifth axes:',rank_count,rank_test)

    # Same exact historical stage-nine late-copy residual, with dirty head u=a.
    _,_,_,_,_,_,trace,short_ratio=N['helpers'](p,S)
    unpaired=0;residual=[1,1]
    for a,v,w,y in permutations(S,4):
     H=hull((0,a,v,w))
     e_v=v**3*(v-2*a)*inv(12)%p
     e_w=-e_v*w**3*(2*v-w)*inv(v**3*(v-2*w))%p
     f_v=short_ratio(v,a)
     f_w=(a+v+w-J(H,w)*inv(e_w))%p
     f_y=(f_v+(y-v)*(f_w-f_v)*inv(w-v))%p
     rho=2*inv(a*(v-a)*(v-2*a))%p
     for t,s,e_s in ((v,w,e_w),(w,v,e_v)):
      V=trace(a,t);L=hull((0,v,w,y));Vs=V(s)
      z=(J(L,y)*Vs+(f_y-v-w-y-rho*ev(L,a))*e_s*V(y))%p
      assert z and Vs,(a,v,w,y,t)
      unpaired+=1;residual=accumulate(residual,[z,Vs])
    assert unpaired==720 and residual==[597,640]
    print('physical-nine inactive independent double:',unpaired,residual)

    # Same physical-eight cyclic/square criterion with a allowed in the first
    # three distinct seeded proper labels. Scalar repeats pool exactly here.
    uniform_cyclic=1;uniform_count=0
    for a in S:
     W={x:J(card([0,*S],x),a) for x in S}
     z={x:[inv(W[x]*PD[x]),x*inv(W[x]*PD[x])%p] for x in S}
     h=[sum(x**i*inv(W[x]*PD[x]**2) for x in S)%p for i in range(3)]
     square=[h[0],2*h[1]%p,h[2]]
     for u,v,w in permutations(S,3):
      Hu,Hv,Hw=(z[x] for x in (u,v,w))
      c=u**3*inv(6)%p
      R=mul(Hu,Hv)
      taps=weights((u,v),(sm(Hu,mom(v,1)),add(sm(Hu,mom(v,2)),sm(Hv,c))))
      E_v=sm(scalar(taps,Hu,v,3),inv(c))
      Z_v=muladd(taps,z,0)
      E_w=aff(u,v,w,sm(Hv,3*u*inv(2)),E_v)
      Z_w=aff(u,v,w,sm(R,u*inv(2)),Z_v)
      taps=weights((u,v,w),(sm(R,mom(w,1)),adds(sm(R,mom(w,2)),sm(mul(Hv,Hw),c)),
                    adds(sm(R,mom(w,3)),sm(mul(E_w,Hw),c))))
      f=sub(muladd(taps,z,0),mul(Z_w,Hw))
      g=sm(f,c)
      res=N["binary_resultant"](square,g+[0]*(4-len(g)),det)
      assert res,(a,u,v,w)
      uniform_cyclic=uniform_cyclic*res%p;uniform_count+=1
    assert (uniform_count,uniform_cyclic)==(720,103)
    print('physical-nine uniform old cubic ingress:',uniform_count,uniform_cyclic)
