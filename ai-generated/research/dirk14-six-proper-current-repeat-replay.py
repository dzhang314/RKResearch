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
if any(mode in __import__('sys').argv[1:] for mode in ('--physical-nine','--physical-nine-zero','--physical-nine-donor')):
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

# Additional zero-adjoint checks reuse the physical-nine cyclic solver.
if any(mode in __import__('sys').argv[1:] for mode in ('--physical-nine-zero','--physical-nine-donor')):
    helper=N['helpers']
    inv0=inv
    def inv(x):return x.inv() if hasattr(x,'inv') else inv0(x)

    def last_Ad(p,S,u,v,w,model,C):
        I,_,_,card,_,_,_,_=C
        def row(U,m):return {x:sum(a*b for a,b in zip(card(U,x),m))*I(x)%p for x in U}
        def mom(x,j):return x**(j+1)*I(j+1)%p
        d={x:model[x]*u**3*I(6*model[u])%p for x in (u,v,w)}
        vrow=row((u,v),[mom(v,1),mom(v,2)+d[v]])
        E=(sum(x**3*y for x,y in vrow.items())-mom(v,3))*I(d[v])%p
        Z=sum(y*d[x] for x,y in vrow.items())*I(d[v])%p
        E=(3*u*I(2)+(w-u)*(E-3*u*I(2))*I(v-u))%p
        Z=(u*I(2)+(w-u)*(Z-u*I(2))*I(v-u))%p
        wrow=row((u,v,w),[mom(w,1),mom(w,2)+d[w],mom(w,3)+E*d[w]])
        return (sum(y*d[x] for x,y in wrow.items())-Z*d[w])%p

    C=helper(p,S)
    metrics=[1]*3;counts=[0]*3
    for a,t in permutations(S,2):
        D=[x for x in S if x!=a]; T=[0,*S]
        w={x:J(card(T,x),a) for x in D}
        d={x:inv0(w[x]*prod(x-y for y in D if x!=y)) for x in D}
        v=sum((x-t)*d[x]*inv0(x*PD[x]) for x in D)%p
        assert v
        metrics[2]=metrics[2]*v%p;counts[2]+=1
        for omit in D:
            L=[x for x in D if x!=omit];nodes=[0,a,*L]
            v=sum(J(card(nodes,x),a)*(x-t)*d[x] for x in L)%p
            j=int(omit==t)
            assert v,(a,t,omit)
            metrics[j]=metrics[j]*v%p;counts[j]+=1
    assert counts==[120,30,30] and metrics==[748,438,404]
    print('old-a sixth-clean split guards:',counts,metrics)

    p1=100279;S1=[26138,39768,49844,50436,60512,74142]
    C1=helper(p1,S1)
    I1,_,ev1,card1,J1,_,_,_=C1
    metric=[1,1];count=0
    for a,t in permutations(S1,2):
        D=[x for x in S1 if x!=a]; U=[x for x in D if x!=t]
        w={x:J1(card1([0,*S1],x),a) for x in D}
        z={x:I1(w[x]*prod(x-y for y in D if x!=y)) for x in U}
        z[t]=sum(ev1(card1(U,x),t)*z[x] for x in U)%p1
        assert all(z.values())
        metric[1]=metric[1]*z[t]%p1
        for u,v,w in permutations(D,3):
            g=last_Ad(p1,S1,u,v,w,z,C1)
            assert g
            metric[0]=metric[0]*g%p1;count+=1
    assert count==1800 and metric==[23120,55867]
    print('old-a split cyclic ingress:',count,metric)

    metric=[1]*4;count=[0]*4
    for a in S:
        D=[x for x in S if x!=a];T=[0,*S]
        w={x:J(card(T,x),a) for x in S}
        z={x:[inv0(w[x]*PD[x]),x*inv0(w[x]*PD[x])%p] for x in D}
        for omit in D:
            L=[x for x in D if x!=omit];T0=[0,a,*L]
            M=[[sum(J(card(T0,x),a)*(x-a)*x**j*z[x][i] for x in L)%p for i in range(2)] for j in range(2)]
            k=det(M)
            assert k
            metric[0]=metric[0]*k%p;count[0]+=1
        A,B=[sum(z[x][j]*inv0(prod(x-y for y in D if x!=y)) for x in D)%p for j in range(2)]
        assert B
        metric[1]=metric[1]*B%p;count[1]+=1
        model={x:(B*d[0]-A*d[1])%p for x,d in z.items()}
        U=D[:4]
        model[a]=sum(ev(card(U,x),a)*model[x] for x in U)%p
        assert sum(ev(card(U,x),D[-1])*model[x] for x in U)%p==model[D[-1]]
        prod_d=prod(model.values())%p
        assert prod_d
        metric[2]=metric[2]*prod_d%p;count[2]+=1
        for u,v,w in permutations(S,3):
            g=last_Ad(p,S,u,v,w,model,C)
            assert g
            metric[3]=metric[3]*g%p;count[3]+=1
    assert count==[30,6,6,720] and metric==[147,635,637,1116]
    print('old-a triple: sixth-clean and all-singletons-active checks:',count,metric)

    products=[1,1];count=0
    for a,y in permutations(S,2):
        U=[x for x in S if x not in (a,y)]
        omega={x:J(card([0,*S],x),a) for x in S}
        model={x:(x-y)*inv0(omega[x]*PD[x])%p for x in U}
        model[a]=sum(ev(card(U,x),a)*model[x] for x in U)%p
        assert all(model.values())
        products[1]=products[1]*model[a]%p
        for u,v,w in permutations([x for x in S if x!=y],3):
            g=last_Ad(p,S,u,v,w,model,C)
            assert g
            products[0]=products[0]*g%p;count+=1
    assert count==1800 and products==[1093,1094]
    print('old-a triple: one singleton root:',count,products)

    counts=[0]*5;leads=[1]*5
    for a in S:
        W={x:J(card([0,*S],x),a) for x in S}
        for y in S:
            cube={x:[(x-y)*inv0(W[x]*PD[x])%p] if x!=y else [] for x in S if x!=a}
            cube[a]=[0,1]
            for u,v,w,x in permutations(S,4):
                if y!=a and y in (u,v,w):continue
                g=fs(cube,u,v,w,x)
                deg=bound({i:max(0,len(v)-1) for i,v in cube.items()},u,v,w,x)
                k=(u,v,w,x).index(a) if a in (u,v,w,x) else 4
                lead=next(q[-1] for q,n in zip(g,deg) if len(q)==n+1)
                assert gcd(gcd(g[0],g[1]),g[2])==[1]
                counts[k]+=1;leads[k]=leads[k]*lead%p
    assert counts==[1440,1440,1440,1080,2160] and leads==[749,749,749,1131,103]
    print('old-a triple: both early cubes active and a proper root of M:',counts,leads)

    class Fq:
     disc=0
     def __init__(self,a,b=0):self.a,self.b=a%p,b%p
     def __bool__(self):return bool(self.a or self.b)
     def n(self):return (self.a*self.a-self.disc*self.b*self.b)%p
     def inv(self):
      n=inv0(self.n())
      return Fq(n*self.a,-n*self.b)
     def __eq__(self,o):
      o=o if isinstance(o,Fq) else Fq(o)
      return self.a==o.a and self.b==o.b
     def __add__(self,o):
      o=o if isinstance(o,Fq) else Fq(o)
      return Fq(self.a+o.a,self.b+o.b)
     __radd__=__add__
     def __neg__(self):return Fq(-self.a,-self.b)
     def __sub__(self,o):return self+-o
     def __rsub__(self,o):return o+-self
     def __mul__(self,o):
      o=o if isinstance(o,Fq) else Fq(o)
      return Fq(self.a*o.a+self.disc*self.b*o.b,self.a*o.b+self.b*o.a)
     __rmul__=__mul__
     def __mod__(self,n):assert n==p;return self
     def __repr__(self):return f"[{self.a},{self.b}]"


    counts=[0]*3;lead_product=[1]*3;disc_guard=1
    for a in S:
        W={x:J(card([0,*S],x),a) for x in S}
        h=[sum(x**i*inv0(W[x]*PD[x]**2) for x in S)%p for i in range(3)]
        disc=(h[1]**2-h[0]*h[2])%p
        assert disc and h[2]
        disc_guard=disc_guard*h[2]*disc%p
        rs=[x for x in range(p) if x*x%p==disc]
        if rs:
            roots=[(-h[1]+x)*inv0(h[2])%p for x in rs]
        else:
            assert pow(disc,(p-1)//2,p)==p-1
            Fq.disc=disc
            roots=[Fq(-h[1]*inv0(h[2]),z*inv0(h[2])) for z in (-1,1)]
        assert len(roots)==2
        for m in roots:
            fixed={x:[(1+m*x)*inv0(W[x]*PD[x])%p] for x in S}
            assert all(v[0] for v in fixed.values())
            for u,v,w,x in permutations(S,4):
                for i,t in enumerate((u,v,w)):
                    model={**fixed,t:[0,1]}
                    f=fs(model,u,v,w,x)
                    degree=bound({t:len(v)-1 for t,v in model.items()},u,v,w,x)
                    lead=next(q[-1] for q,k in zip(f,degree) if len(q)==k+1)
                    assert gcd(gcd(f[0],f[1]),f[2])==[1]
                    lead_product[i]=lead_product[i]*(lead.n() if isinstance(lead,Fq) else lead)%p
                    counts[i]+=1
    assert disc_guard==971 and counts==[4320,4320,4320] and lead_product==[746]*3
    print('zero-diagonal one vanishing raw output tap:',disc_guard,counts,lead_product)

# The cubic-donor and silent-axis check reuses the same actual row solver.
if '--physical-nine-donor' in __import__('sys').argv[1:]:
    provider=N
    helpers=provider['helpers']
    p=1237
    S=[184,435,507,731,803,1054]
    I,hull,ev,card,J,det,_,_=helpers(p,S)
    inv=I
    PD={x:prod(x-y for y in S if y!=x)%p for x in S}
    L={x:card([0,*S],x) for x in S}
    Jtab={i:{x:J(L[x],i) for x in S} for i in S}
    norm=[1,1]; counts=[0,0]
    for a in S:
        w={x:J(L[x],a) for x in S}
        z={x:[I(w[x]*PD[x]),x*I(w[x]*PD[x])%p] for x in S}
        F=[adds(*(sm(z[x],x**k*L[x][-1]) for x in S)) for k in range(3)]
        Jf={i:[adds(*(sm(z[x],x**k*Jtab[i][x]) for x in S)) for k in range(3)] for i in S}
        assert not any(any(q) for q in Jf[a])
        s={x:provider['binary_linprod']([y for y in S if x!=y],p) for x in S}
        G=[[adds(*(sm(mul(s[x],Jf[x][k]),x**j*w[x]) for x in S))
            for k in range(3)] for j in range(2)]
        E=[sub(mul(F[j],G[t][k]),mul(F[k],G[t][j]))
            for t in range(2) for j,k in combinations(range(3),2)]
        assert len(E[0])==8 and E[0][-1]
        norm[0]=norm[0]*E[0][-1]%p;counts[0]+=1
        Q=[]
        for f in E:
            q,r=rem(f,[1,a])
            assert not r
            Q.append(q)
        g=[]
        for f in Q:g=gcd(g,f)
        assert g==[1]
        for y in S:
            if y==a:continue
            f=[(-y*(u+[0,0])[0]+(u+[0,0])[1])%p for u in F]
            j=[(-y*(u+[0,0])[0]+(u+[0,0])[1])%p for u in Jf[y]]
            d=(f[0]*j[1]-f[1]*j[0])%p
            assert d
            norm[1]=norm[1]*d%p;counts[1]+=1
    assert counts==[6,30] and norm==[290,539]
    print('ignored dirty axis: affine geometry norm and sole root',counts,norm)

    p=100279
    S=[26138,39768,49844,50436,60512,74142]
    I,hull,ev,card,J,det,_,_=helpers(p,S)
    inv=I
    PD={x:prod(x-y for y in S if y!=x)%p for x in S}
    W={x:{y:J(card([0,*S],y),x) for y in S} for x in S}
    def xleg(x):
        h=2*x-1
        v,w=1,h
        for j in range(2,8):v,w=w,((2*j-1)*h*w-(j-1)*v)*I(j)%p
        return x*w%p
    L={x:xleg(x) for x in S}
    counts=[0]*4;leads=[1]*4;fixed=1;roles=0
    for a,b in permutations(S,2):
        D=[q for q in S if q!=a]
        tail=[q for q in D if q!=b]
        h0={q:I(W[a][q]*PD[q]) for q in D}
        C={q:(W[b][q]*I(W[a][q]*L[b])-I(L[a]))%p for q in tail}
        for y,z in combinations(tail,2):
            M=[y*C[y]-z*C[z],C[z]-C[y]]
            assert all(ev(M,x) for x in S)
            fixed=fixed*prod(ev(M,x) for x in S)%p;roles+=1
            h={x:[ev(M,x)*h0[x]%p] for x in D};h[a]=[0,1]
            for u,v,w in permutations(S,3):
                if a not in (u,v,w):
                    const=fs(h,u,v,w,a)[0]
                    assert len(const)==1 and const[0]
                    leads[3]=leads[3]*const[0]%p;counts[3]+=1
                    continue
                for x in S:
                    if x in (u,v,w):continue
                    F=fs(h,u,v,w,x)
                    B=bound({y:len(q)-1 for y,q in h.items()},u,v,w,x)
                    lead=next(f[-1] for f,bnd in zip(F,B) if len(f)==bnd+1)
                    assert gcd(gcd(F[0],F[1]),F[2])==[1]
                    k=(u,v,w).index(a)
                    leads[k]=leads[k]*lead%p;counts[k]+=1
    assert roles==180 and fixed==41083
    assert counts==[10800]*4 and leads==[45844,45844,45844,76165]
    print('two unchanged late donor clocks:',p,roles,fixed,counts,leads)


# Additional optional branch; every historical line above is unchanged.
physical_ten_repeat = '--physical-ten-repeated-current' in __import__('sys').argv[1:]
if '--physical-nine-late-commutator' in __import__('sys').argv[1:] or physical_ten_repeat:
    if physical_ten_repeat:
        repeat_resultant = run_path(str(Path(__file__).with_name(
            'dirk14-external-clock-replay.py')))['binary_resultant']
    for p, roots, expected in (
        (1237, [184,435,507,731,803,1054], [635,587,174,26]),
        (100279, [26138,39768,49844,50436,60512,74142],
         [91946,43716,71902,73157]),
    ):
        inv, hull, ev, card, J, det, _, _ = helpers(p, roots)
        B = [0, *roots]
        dp = {x: prod(x-z for z in roots if z != x) % p for x in roots}
        cards = {x: card(B, x) for x in roots}

        def add(f, g, sign=1):
            s = [0] * max(len(f), len(g))
            for i, z in enumerate(f): s[i] += z
            for i, z in enumerate(g): s[i] += sign*z
            return [z % p for z in s]

        def mul(f, g):
            s = [0] * (len(f)+len(g)-1)
            for i, z in enumerate(f):
                for j, w in enumerate(g): s[i+j] += z*w
            return [z % p for z in s]

        def rem2(f, h):
            f = f + [0] * max(0, 2-len(f))
            ilc = inv(h[2])
            for i in range(len(f)-1, 1, -1):
                t = f[i]*ilc % p
                f[i-2] = (f[i-2]-t*h[0]) % p
                f[i-1] = (f[i-1]-t*h[1]) % p
            return f[:2]

        counts, receipts = [0, 0], [1]*4
        repeat_products = [1]*3
        for a in roots:
            D = [x for x in roots if x != a]
            w = {x: J(cards[x],a) for x in roots}
            assert all(w.values())
            d = {x: inv(w[x]*dp[x]) for x in D}
            # p_j carries two coefficient columns, for m_0 and m_1.
            pol = [[[sum(cards[x][i]*(x-a)*pow(x,j+k,p)*d[x]
                         for x in D) % p for i in range(7)]
                    for k in range(2)] for j in range(2)]
            F = [[v[6] for v in row] for row in pol]
            assert F[1] == [sum((x-a)*pow(x,k,p)*d[x]*inv(dp[x])
                                for x in D) % p for k in range(2)]
            K = {x: [[J(v,x) for v in row] for row in pol] for x in D}
            G = [[0], [0]]
            for x in D:
                factor = [1]
                for z in D:
                    if z != x: factor = mul(factor,[1,z])
                for j in range(2):
                    G[j] = add(G[j],mul(factor,[w[x]*z%p for z in K[x][j]]))
            if physical_ten_repeat:
                assert all(len(g) == 6 and g[-1] for g in G)
                values = [G[0][-1], G[1][-1], repeat_resultant(*G, det)]
                assert all(values), (p, a, values)
                repeat_products = [u*v % p for u,v in zip(repeat_products, values)]
            R = add(mul(F[1],G[0]),mul(F[0],G[1]),-1)
            sigma_infty = F[1][1]
            sigma_at = ev(R,-F[1][0]*inv(sigma_infty)%p)
            assert sigma_infty and sigma_at, (p,a)
            counts[0] += 1
            receipts[0] = receipts[0]*sigma_infty % p
            receipts[1] = receipts[1]*sigma_at % p
            for y in D:
                H = add(mul(F[1],K[y][0]),mul(F[0],K[y][1]),-1)
                u,v = rem2(R,H)
                norm = (u*u*H[2]-u*v*H[1]+v*v*H[0]) % p
                assert H[2] and norm, (p,a,y,H)
                counts[1] += 1
                receipts[2] = receipts[2]*H[2] % p
                receipts[3] = receipts[3]*norm % p
        assert counts == [6,30] and receipts == expected, (p,counts,receipts)
        print("six-proper nine late commutator", p, counts, receipts)
        if physical_ten_repeat:
            assert repeat_products == {
                1237: [153,663,346], 100279: [12409,34177,19711],
            }[p]
            print("six-proper physical-ten sole-a seventh probes:",
                  p, counts[0], repeat_products)


# One optional mode, sharing the exterior finite-field helpers.
if '--physical-nine-closure' in __import__('sys').argv[1:]:
    shared=run_path(str(Path(__file__).with_name('dirk14-external-clock-replay.py')))
    for p,S in ((1237,[184,435,507,731,803,1054]),
                (100279,[26138,39768,49844,50436,60512,74142])):
        inv,hull,ev,card,J,det,_,_=shared['helpers'](p,S)
        add,mul,sc,_=shared['binary_ops'](p)
        sub=lambda a,b:add(a,sc(b,-1))
        linprod=lambda X:shared['binary_linprod'](X,p)
        resultant=lambda f,g:shared['binary_resultant'](f,g,det)
        B=[0,*S]
        dp={x:prod(x-z for z in S if x!=z)%p for x in S}
        Hprime={x:x*dp[x]%p for x in S}
        L={x:card(B,x) for x in S}
        W={a:{x:J(L[x],a) for x in S} for a in S}
        assert all(w for row in W.values() for w in row.values())

        def sums(F):
            h=[0]
            for f in F:h=add(h,f)
            return h
        def trim(f):
            f=[x%p for x in f]
            while f and not f[-1]:f.pop()
            return f
        def rem(f,g):
            f,g=trim(f),trim(g)
            while len(f)>=len(g):
                n=len(f)-len(g)
                f=trim(sub(f,[0]*n+sc(g,f[-1]*inv(g[-1])%p)))
            return f
        def gcd(f,g):
            f,g=trim(f),trim(g)
            while g:f,g=g,rem(f,g)
            return sc(f,inv(f[-1])) if f else []
        def interpolate(values):
            return [sum(L[x][j]*values.get(x,0) for x in S)%p for j in range(7)]
        def record(A,V):
            assert len(A)==len(V) and all(x%p for x in V),V
            for i,x in enumerate(V):A[i]=A[i]*x%p


        def divmod_poly(f,g):
            f,g=trim(f),trim(g)
            q=[0]*max(0,len(f)-len(g)+1)
            ilc=inv(g[-1])
            while len(f)>=len(g):
                n=len(f)-len(g)
                q[n]=f[-1]*ilc%p
                f=trim(sub(f,[0]*n+sc(g,q[n])))
            return trim(q),f

        def last_remainder(f,g):
            f,g=trim(f),trim(g)
            while g:f,g=g,divmod_poly(f,g)[1]
            return f

        def quadratic_ring(H,Snum,Pnum,U):
            """F_p[m,z]/(H, z²-Sz+P) with S=Snum/U,P=Pnum/U."""
            H=sc(H,inv(H[-1]))
            n=len(H)-1
            def red(f):
                f=list(f)
                for k in range(len(f)-1,n-1,-1):
                    c=f[k]%p
                    if c:
                        for j,h in enumerate(H[:-1]):f[k-n+j]-=c*h
                return trim(f[:n])
            def a(f,g):return trim(add(f,g))
            def b(f,g):return trim(sub(f,g))
            def m(f,g):return red(mul(f,g)) if f and g else []
            def s(f,z):return trim(sc(f,z%p))
            f,g=H,red(U)
            z,w=[],[1]
            while g:
                k,r=divmod_poly(f,g)
                f,g,z,w=g,r,w,b(z,m(k,w))
            assert len(f)==1
            iU=s(z,inv(f[0]))
            sp,pp=m(Snum,iU),m(Pnum,iU)

            def za(u,v):return (a(u[0],v[0]),a(u[1],v[1]))
            def zb(u,v):return (b(u[0],v[0]),b(u[1],v[1]))
            def zs(u,w):return (s(u[0],w),s(u[1],w))
            def zm(u,v):
                Z=m(u[1],v[1])
                return (b(m(u[0],v[0]),m(pp,Z)),a(
                       a(m(u[0],v[1]),m(u[1],v[0])),m(sp,Z)))
            def norm(F):
                U,V=F
                return a(a(m(U,U),m(sp,m(U,V))),m(pp,m(V,V)))
            return (za,zb,zs,zm,([],[])),norm

        def first3(u,v,w,h,ring):
            A0,B0,S0,M0,zero=ring
            def sum0(fs):
                z=zero
                for f in fs:z=A0(z,f)
                return z
            hu,hv,hw=(h[x] for x in (u,v,w))
            d0=u**3*inv(6)%p
            mom=lambda x,i:pow(x,i+1,p)*inv(i+1)%p
            def taps(T,M):
                C={x:card(T,x) for x in T}
                return {x:S0(sum0(S0(f,z) for f,z in zip(M,C[x])),inv(x))
                        for x in T}
            tv=taps([u,v],[S0(hu,mom(v,1)),A0(S0(hu,mom(v,2)),S0(hv,d0))])
            E=S0(B0(sum0(S0(f,x**3) for x,f in tv.items()),S0(hu,mom(v,3))),inv(d0))
            Z=sum0(M0(f,h[x]) for x,f in tv.items())
            ru,rv=[ev(card([u,v],x),w) for x in (u,v)]
            huv=M0(hu,hv)
            Ew=A0(S0(hv,ru*3*u*inv(2)),S0(E,rv))
            Zw=A0(S0(huv,ru*u*inv(2)),S0(Z,rv))
            tw=taps([u,v,w],[S0(huv,mom(w,1)),
                A0(S0(huv,mom(w,2)),S0(M0(hv,hw),d0)),
                A0(S0(huv,mom(w,3)),S0(M0(Ew,hw),d0))])
            return B0(sum0(M0(f,h[x]) for x,f in tw.items()),M0(Zw,hw))
        # Actual sixth-clean old singleton with M=X-y.
        mask_count=[0]*3;mask_prod=[1]*3
        for a in S:
          for t in S:
           for y in [z for z in S if z!=t]:
            U=[x for x in S if x not in (t,y)]
            z={x:(x-t)*(x-y)*inv(W[a][x]*dp[x])%p for x in U}
            w=[sum(x**j*z[x]*W[y][x] for x in U)%p for j in range(2)]
            h=[sum(x**j*z[x]*inv(Hprime[x]) for x in U)%p for j in range(2)]
            k=2 if y==a else (0 if t==a else 1)
            v=h[0] if y==a else (w[0]*h[1]-w[1]*h[0])%p
            assert v
            mask_count[k]+=1;mask_prod[k]=mask_prod[k]*v%p

        sigma_prod=[1,1];strict_prod=[1]*3;turn_prod=[1]*4
        silent_count=0;silent_prod=[1]*4
        gate_count=0;gate_prod=[1,1]
        closure_count=[0]*4;closure_prod=[1]*4;closure_lead=1
        if p==100279:
            grid=list(range(21)); grid_card=[card(grid,x) for x in grid]

        for a,t in permutations(S,2):
            D=[x for x in S if x not in (a,t)]
            off=[x for x in S if x!=t]
            Mx={x:[1,x] for x in S}
            hx={x:sc(Mx[x],inv(W[a][x]*dp[x])) for x in S}
            dp_m=linprod(D)
            Sig=sums(sc(hx[x],(x-t)*inv(dp[x])) for x in off)
            D0=sums(sc(hx[x],inv(dp[x])) for x in off)
            Q=sums(sc(mul(hx[x],hx[x]),W[a][x]) for x in off)

            # Fixed M for the noncyclic, two-old-nonzero branch.
            fix=[Sig[1],-Sig[0]]
            d={x:ev(hx[x],-Sig[0]*inv(Sig[1])%p)*Sig[1]%p for x in S}
            p_a=[interpolate({x:(x-a)*x**j*d[x]%p for x in S}) for j in range(2)]
            g=sub(sc(p_a[0],p_a[1][6]),sc(p_a[1],p_a[0][6]))
            val=sum(J(g,x)*inv(d[x]*dp[x]) for x in S if x!=a)%p
            record(sigma_prod,[prod(ev(fix,x) for x in S),val])

            def profiles(fact): # coefficient columns M_0,M_1
                return [interpolate({x:fact(x)*hx[x][j]%p for x in off})
                        for j in range(2)]
            def jread(prof,x):
                return [J(f,x) for f in prof]
            def uread(jf,mark): # cleared using prod_{x in D} M(x)
                return sums(sc(mul(jf(x),linprod([z for z in D if z!=x])),
                               W[a][x]*mark(x)) for x in D)
            p0,p1=(profiles(lambda x,j=j:(x-t)*x**j) for j in range(2))
            F0,F1=([f[6] for f in v] for v in (p0,p1))
            jp=lambda x:sub(mul(F1,jread(p0,x)),mul(F0,jread(p1,x)))
            WW=jp(t)
            U0,U=(uread(jp,mark) for mark in (lambda x:1,lambda x:x-t))
            assert not trim(jp(a))
            assert len(trim(WW))==3 and gcd(WW,gcd(U0,U))==[1]
            record(strict_prod,[WW[2],Sig[1],ev(U,-Sig[0]*inv(Sig[1])%p)])
            if p==100279:
                def qnorm(f):
                    h=rem(f,WW)+[0,0]
                    c,e=h[:2]
                    return (c*c*WW[2]-c*e*WW[1]+e*e*WW[0])%p
                j0=jread(p0,t)
                pool={x:sub(sc(F0,W[t][x]),sc(j0,inv(Hprime[x]))) for x in S}
                Z=sums(mul(pool[x],hx[x]) for x in off)
                later=sub(mul(sc(Mx[t],inv(dp[t])),Z),mul(Q,sub(pool[t],sc(F0,a-t))))
                record(silent_prod,[qnorm(F0),prod(qnorm(pool[x]) for x in off),
                                    qnorm(Z),qnorm(later)])
                silent_count+=1

            # Two genuine late sixths with square coefficient zero.
            ps=[profiles(lambda x,j=j:(x-a)*(x-t)*x**j) for j in range(2)]
            jts=[jread(f,t) for f in ps]
            jt=[uread(lambda x:jread(f,x),lambda x:1) for f in ps]
            Nt=[add(mul(Jt,sub(U,sc(U0,a-t))),sc(mul(WW,h),a-t))
                for Jt,h in zip(jts,jt)]
            record(turn_prod,[det(jts),Nt[0][6],Nt[1][6],resultant(*Nt)])

            # Evaluate the fraction-free physical-ten gate at both projective axes.
            def gates(m0,m1):
                M=lambda x:(m0+m1*x)%p
                at=lambda f:sum(f[j]*m0**(len(f)-1-j)*m1**j for j in range(len(f)))%p
                s,u0,u0x,ww,pM,dM=map(at,(Sig,U0,U,WW,dp_m,D0))
                d={x:M(x)*inv(W[a][x]*dp[x])%p for x in S}
                den=ww*s*pM%p
                Pnum=-den
                Snum=dp[t]*(s*u0-dM*u0x)%p
                etas=[0,0,u0x]
                r0=lambda x:(x-a)*(x-t)%p
                rf=[r0,lambda x:x*r0(x)%p,
                    lambda x:-((x-t)*u0x*d[a]+(a-x)*Snum)*inv(a-t)%p]
                F=[interpolate({x:(0 if i<2 else -Pnum) if x==t
                                else d[x]*(f(x)+etas[i]*d[x])%p for x in S})
                   for i,f in enumerate(rf)]
                assert all(J(f,a)==0 for f in F)
                Lmom=[sum(W[a][x]*J(f,x)*prod(M(z) for z in D if z!=x)
                          for x in D)%p for f in F]
                for y in D:
                    j=[J(f,y) for f in F]
                    v=[r(y)+eta*d[y] for r,eta in zip(rf,etas)]
                    w=[-J(f,t)*u0x-(y-t)*(ww*g-J(f,t)*u0) for f,g in zip(F,Lmom)]
                    k0=v[0]*w[1]-v[1]*w[0]
                    k1=j[0]*w[1]-j[1]*w[0]
                    k2=v[0]*j[1]-v[1]*j[0]
                    k3=det(list(map(list,zip(v,w,j))))
                    yield (den*u0x*k1*k2-d[y]*k3*k0)%p
            for f,g in zip(gates(1,0),gates(0,1)):
                gate_count+=1; record(gate_prod,[f,g])

            if p==100279:
                samples=[list(gates(1,m)) for m in grid]
                infinity=list(gates(0,1))
                for j,y in enumerate(D):
                    # The proved homogeneous degree is twenty; interpolation here
                    # just evaluates that polynomial after base change.
                    full=sums(sc(c,row[j]) for c,row in zip(grid_card,samples))
                    assert len(full)==21 and full[20]==infinity[j]
                    normalized,left=divmod_poly(full,mul(mul(Sig,dp_m),mul(Mx[y],Mx[y])))
                    assert not left and len(normalized)==14 and normalized[-1]
                    closure_lead=closure_lead*normalized[-1]%p
                    assert all(gcd(normalized,f)==[1] for f in (Sig,U,WW,dp_m,Mx[a]))
                    ring,norm=quadratic_ring(normalized,sc(sub(mul(Sig,U0),mul(D0,U)),dp[t]),
                                             sc(mul(mul(WW,Sig),dp_m),-1),U)
                    hv={x:(hx[x],[]) if x!=t else ([],[1]) for x in S}
                    for u,v,w in permutations(S,3):
                        mn=norm(first3(u,v,w,hv,ring))
                        g=last_remainder(normalized,mn)
                        assert len(g)==1 and g[0],(p,a,t,y,u,v,w,g)
                        k=(u,v,w).index(t) if t in (u,v,w) else 3
                        closure_count[k]+=1;closure_prod[k]=closure_prod[k]*g[0]%p

        assert (mask_count,gate_count)==([30,120,30],120)
        expect={
           1237:([739,688,404],[1166,170],[317,558,1150],
                 [556,743,362,87],[278,542]),
           100279:([76652,21859,8017],[59136,50564],[56897,73956,59919],
                    [7941,32720,77744,15136],[70127,17247]),
        }[p]
        assert (mask_prod,sigma_prod,strict_prod,turn_prod,gate_prod)==expect
        print("zero-diagonal masks",p,mask_count,mask_prod,"fixed cofactor",sigma_prod)
        print("actual row ten",p,strict_prod,turn_prod,gate_count,gate_prod)
        if p==100279:
            assert (silent_count,silent_prod)==(30,[60642,25606,46427,90521])
            print("one-old-zero silent cut",p,silent_count,silent_prod)
        if p==100279:
            assert (closure_lead,closure_count,closure_prod)==(
                99612,[2400,2400,2400,7200],[69481,69481,69481,73090])
            print("row ten normalized coprime first-three",p,closure_lead,closure_count,closure_prod)

            # Independent terminal branch: one old zero and d²=dQ3. Reuse F0.
            dep_count=[0,0];dep_prod=[1,1];dep_units=[1,1];sig_lead=1
            for a in S:
                wa=W[a]
                for t in S:
                    off=[x for x in S if x!=t]
                    model_den={x:inv(wa[x]*dp[x]) for x in off}
                    sig=[sum((x-t)*x**j*model_den[x]*inv(dp[x]) for x in off)%p
                         for j in range(2)]
                    sig_lead=sig_lead*sig[1]%p
                    for y in [None,*off]:
                        M=[sig[1],-sig[0]] if y is None else [-y,1]
                        model={x:ev(M,x)*model_den[x]%p for x in off}
                        tau=ev(M,t)*inv(dp[t])%p
                        model[t]=-sum(wa[x]*model[x]**2 for x in off)*inv(tau)%p
                        U=[x for x in S if x!=y]
                        g=tau*prod(model[x] for x in U)%p
                        k=int(y is not None)
                        assert g
                        dep_units[k]=dep_units[k]*g%p
                        for u,v,w in permutations(U,3):
                            z=first3(u,v,w,model,
                                 (lambda x,y:(x+y)%p,lambda x,y:(x-y)%p,
                                  lambda x,y:x*y%p,lambda x,y:x*y%p,0))
                            assert z,(a,t,y,u,v,w)
                            dep_count[k]+=1;dep_prod[k]=dep_prod[k]*z%p
            assert (sig_lead,dep_units,dep_count,dep_prod)==(
                39386,[72149,24632],[4320,10800],[37736,7661])
            print("dependent square fixed profiles",p,sig_lead,dep_units,dep_count,dep_prod)


# Optional physical-ten off-doubles gates, using the unchanged exterior helper.
if '--physical-ten-off-doubles' in __import__('sys').argv[1:]:
    from itertools import combinations
    shared = run_path(str(Path(__file__).with_name('dirk14-external-clock-replay.py')))
    for p, S, old_a_expected, delta_expected in (
        (1237, [184,435,507,731,803,1054], [333,404,1013], [405,968,1060]),
        (100279, [26138,39768,49844,50436,60512,74142],
         [73153,8017,88659], [100201,5671,76729]),
    ):
        inv, _, ev, card, J, det, _, _ = shared['helpers'](p,S)
        one, two, zero_diag = [], [], []
        for a in S:
            D = [x for x in S if x != a]
            L = {x: card([0,*S],x) for x in S}
            w = {x: J(L[x],a) for x in S}
            dp = {x: prod(x-y for y in S if y != x) % p for x in S}
            assert all(w.values()) and all(dp.values())
            def fit(mask, d, j=0):
                return [sum(prod(x-t for t in mask)*x**j*d[x]*L[x][k]
                            for x in d) % p for k in range(7)]
            K = {x: (x-a)*inv(w[x]*dp[x]) % p for x in D}
            for t in D:
                jt = J(fit((t,),K),t)
                rho = sum((x-t)*K[x]*inv(x*dp[x]) for x in D) % p
                assert jt and rho, (p,a,t)
                one.append((jt,rho))
            for t,u in combinations(D,2):
                pol = [fit((t,u),K,j) for j in range(2)]
                E = det([[J(v,x) for v in pol] for x in (t,u)])
                assert E, (p,a,t,u)
                two.append(E)
                B = [x for x in S if x not in (t,u)]
                g = {x: inv(x*w[x]*dp[x]*prod(x-y for y in B if y != x)) for x in B}
                L0,L1 = [sum(x**j*g[x] for x in B) % p for j in range(2)]
                M = lambda x: (L1-L0*x) % p
                assert L0 and M(a)
                d = {x: M(x)*inv(w[x]*dp[x]) % p for x in B}
                P = fit((t,u),d)
                assert not P[-1]
                P = P[:-1]
                JP = [0]+[z*inv(k+1) % p for k,z in enumerate(P)]
                assert not J(P,a)
                f = lambda x: (x-a)*ev(P,x) % p
                E = det([[f(x),x*f(x),ev(JP,x),x*ev(JP,x),J(JP,x)] for x in D])
                assert E, (p,a,t,u)
                zero_diag.append((L0,M(a),E))
        counts = [len(one),len(two)]
        products = [prod(x[j] for x in one) % p for j in range(2)] + [prod(two) % p]
        zero_products = [prod(x[j] for x in zero_diag) % p for j in range(3)]
        assert counts == [30,60] and products == old_a_expected
        assert len(zero_diag) == 60 and zero_products == delta_expected
        print("six-proper physical-ten silent old-a off-doubles:", p, counts, products)
        print("six-proper physical-ten off-doubles zero-diagonal:", p, len(zero_diag), zero_products)


# Optional narrow ignored-old-a separator; earlier modes are byte-stable.
if '--physical-ten-ignored-old-a' in __import__('sys').argv[1:]:
    from itertools import combinations, permutations
    shared = run_path(str(Path(__file__).with_name('dirk14-external-clock-replay.py')))
    for p, S, expected in (
        (1237, [184,435,507,731,803,1054], [1041,708,952,952,952,37]),
        (100279, [26138,39768,49844,50436,60512,74142],
         [45693,71998,18873,18873,18873,13320]),
    ):
        inv, _, ev, card, J, det, _, _ = shared['helpers'](p,S)
        def interpolate(values):
            X = list(range(len(values)))
            return [sum(card(X,x)[j]*values[x] for x in X) % p for j in X]
        def moment(x,j):
            return pow(x,j+1,p)*inv(j+1) % p
        def row(xs, values):
            return {x: sum(b*m for b,m in zip(card(xs,x),values))*inv(x) % p for x in xs}
        counts = [0]*5
        products = [1]*6
        for a in S:
            D = [x for x in S if x != a]
            L = {x:card([0,*S],x) for x in S}
            omega = {x:J(L[x],a) for x in S}
            dp = {x:prod(x-y for y in S if x != y) % p for x in S}
            assert all(omega.values()) and all(dp.values())
            delta = omega[a]
            for t,u in combinations(D,2):
                B = [x for x in S if x not in (a,t,u)]
                hs = {x:(x-a)*inv(omega[x]*dp[x]) % p for x in B}
                def q(x):
                    return (x-t)*(x-u) % p
                pol = [[sum(x**j*q(x)*hs[x]*L[x][k] for x in B) % p for k in range(7)]
                       for j in (0,1)]
                move = [[a**j*q(a)*v % p for v in L[a]] for j in (0,1)]
                f = {x:(x-a)*ev(pol[0],x) % p for x in D}
                assert all(f[x] for x in B)
                retained = [x for x in D if x != B[0]]
                def cofactor(T):
                    polys = [[(v+T*w) % p for v,w in zip(u0,u1)]
                             for u0,u1 in zip(pol,move)]
                    assert all((J(v,a)-delta*ev(v,a)) % p == 0 for v in polys)
                    reads = [[f[x],x*f[x],*((delta*ev(v,x)-J(v,x)) % p for v in polys)]
                             for x in D]
                    ell = {x:(-1)**i*det(reads[:i]+reads[i+1:]) % p
                           for i,x in enumerate(D)}
                    return det([[omega[x],ell[x],x*ell[x],
                                 sum(ell[y]*J(L[x],y) for y in D) % p]
                                for x in retained])
                G = interpolate([cofactor(T) for T in range(4)])
                assert G[-1] and G[0] and ev(G,11) == cofactor(11)
                counts[0] += 1
                products[0] = products[0]*G[-1] % p
                products[1] = products[1]*G[0] % p
                for r,s,w in permutations([a,*B],3):
                    c = r**3*inv(6) % p
                    lr,ls = [ev(card([r,s],x),w) for x in (r,s)]
                    def early(T):
                        model = {**hs,a:T}
                        hr,h_s,hw = (model[x] for x in (r,s,w))
                        V = row([r,s],[hr*moment(s,1),hr*moment(s,2)+c*h_s])
                        Es = (sum(x**3*V[x] for x in V)-hr*moment(s,3))*inv(c) % p
                        Zs = sum(V[x]*model[x] for x in V) % p
                        Ew = (lr*h_s*3*r*inv(2)+ls*Es) % p
                        Zw = (lr*hr*h_s*r*inv(2)+ls*Zs) % p
                        U = row([r,s,w],[hr*h_s*moment(w,1),hr*h_s*moment(w,2)+c*h_s*hw,
                                          hr*h_s*moment(w,3)+c*Ew*hw])
                        return (sum(U[x]*model[x] for x in U)-Zw*hw) % p
                    R = interpolate([early(T) for T in range(3)])
                    assert ev(R,11) == early(11)
                    group = (r,s,w).index(a) if a in (r,s,w) else 3
                    if group == 3:
                        assert not any(R[1:])
                        R = R[:1]
                    assert R[-1]
                    unit = shared['binary_resultant'](G,R,det)
                    assert unit, (p,a,t,u,r,s,w)
                    counts[1+group] += 1
                    products[2+group] = products[2+group]*unit % p
        assert counts == [60,360,360,360,360] and products == expected
        print("six-proper physical-ten ignored-old-a separator:", p, counts, products)


def _shared_actual_four(p,S,inv,ev,card):
    def moment(x,j):
        return pow(x,j+1,p)*inv(j+1) % p

    weights = {U:{x:[v*inv(x) % p for v in card(U,x)] for x in U}
               for n in (2,3,4) for U in permutations(S,n)}
    def row(U,A):
        return {x:sum(v*z for v,z in zip(b,A)) % p for x,b in weights[U].items()}

    def actual_four(r,s,w,xs):
        c = r**3*inv(6) % p
        aff = {x:[ev(card([r,s],z),x) for z in (r,s)] for x in (w,*xs)}
        quad = {x:[ev(card([r,s,w],z),x) for z in (r,s,w)] for x in xs}
        def start(h):
            Hr,Hs,Hw = (h[x] for x in (r,s,w))
            V = row((r,s),[Hr*moment(s,1),Hr*moment(s,2)+c*Hs])
            Es = (sum(x**3*V[x] for x in V)-Hr*moment(s,3))*inv(c) % p
            Fs = (sum(x**4*V[x] for x in V)-Hr*moment(s,4))*inv(c) % p
            Zs = sum(V[x]*h[x] for x in V) % p
            Ys = sum(x*V[x]*h[x] for x in V) % p
            l,b = aff[w]
            Ew = (l*Hs*3*r*inv(2)+b*Es) % p
            Zw = (l*Hr*Hs*r*inv(2)+b*Zs) % p
            U = row((r,s,w),[Hr*Hs*moment(w,1),Hr*Hs*moment(w,2)+c*Hs*Hw,
                              Hr*Hs*moment(w,3)+c*Ew*Hw])
            R0 = (sum(U[x]*h[x] for x in U)-Zw*Hw) % p
            Fw = (sum(x**4*U[x] for x in U)-Hr*Hs*moment(w,4))*inv(c) % p
            Yw = sum(x*U[x]*h[x] for x in U) % p
            return h,Hr,Hs,Hw,Es,Fs,Zs,Ys,Fw,Yw,R0
        def end(state,x,H):
            h,Hr,Hs,Hw,Es,Fs,Zs,Ys,Fw,Yw,_ = state
            l,b = aff[x]
            b0,b1,b2 = quad[x]
            Ex = (l*Hs*3*r*inv(2)+b*Es) % p
            Zx = (l*Hr*Hs*r*inv(2)+b*Zs) % p
            Fx = (b0*Hs*Hw*9*r*r*inv(5)+b1*Fs*Hw+b2*Fw) % p
            Yx = (b0*Hr*Hs*Hw*r*r*inv(2)+b1*Ys*Hw+b2*Yw) % p
            pre = Hr*Hs*Hw % p
            M = row((r,s,w,x),[pre*moment(x,1),pre*moment(x,2)+c*Hs*Hw*H,
                                pre*moment(x,3)+c*Ex*Hw*H,pre*moment(x,4)+c*Fx*H])
            h = {**h,x:H}
            return ((sum(M[z]*h[z] for z in M)-Zx*Hw*H) % p,
                    (sum(z*M[z]*h[z] for z in M)-Yx*H) % p)
        return start,end

    return actual_four,row,moment


# Shared physical-ten fourth comparison, preserving all earlier modes.
if {'--physical-ten-fourth-cube','--six-shared-early-pair',
    '--physical-ten-early-away','--physical-ten-singleton-root-norm',
    '--physical-ten-ignored-a-closure','--physical-ten-reflected-five',
    '--physical-ten-both-six-dependent-square'} & set(__import__('sys').argv[1:]):
    from itertools import combinations, permutations
    aux = run_path(str(Path(__file__).with_name('dirk14-external-clock-replay.py')))
    p = 100279
    S = [26138,39768,49844,50436,60512,74142]
    inv, _, ev, card, J, det, _, _ = aux['helpers'](p,S)
    add,mul,scale,_ = aux['binary_ops'](p)

    def trim(F):
        F = [x % p for x in F]
        while F and not F[-1]:
            F.pop()
        return F

    def rem(F,G):
        F,G = trim(F),trim(G)
        c = inv(G[-1])
        while len(F) >= len(G):
            k = len(F)-len(G)
            y = F[-1]*c % p
            F = trim(F[:k]+[(x-y*z) % p for x,z in zip(F[k:],G)])
        return F

    def gcd(F,G):
        F,G = trim(F),trim(G)
        while G:
            F,G = G,rem(F,G)
        return F

    interpolation = {n:[card(list(range(n)),x) for x in range(n)] for n in (3,4,5,7,11,27,35)}
    def interp(values):
        return [sum(v*b[j] for v,b in zip(values,interpolation[len(values)])) % p
                for j in range(len(values))]
    actual_four,row,moment=_shared_actual_four(p,S,inv,ev,card)

    def leading_four(r,s,w,xs,model,deg,zero_clock=None,fixed_profile=False):
        start,end = actual_four(r,s,w,xs)
        bank = [start(model(T)) for T in range(5)]
        R0 = interp([z[-1] for z in bank[:deg+1]]) if deg else [bank[0][-1]]
        assert R0[-1] and ev(R0,4) == bank[4][-1]
        results = []
        for x in xs:
            if x == zero_clock or fixed_profile:
                R1,R2 = map(interp,zip(*(end(bank[T],x,bank[T][0][x] if fixed_profile else 0)
                                           for T in range(5))))
                unit = gcd(gcd(R0,R1),R2)
            else:
                coeffs = []
                for T in range(5):
                    U,V = map(interp,zip(*(end(bank[T],x,H) for H in range(3))))
                    assert (V[2]-x*U[2]) % p == 0
                    coeffs.append([*U,(V[0]-x*U[0]) % p,(V[1]-x*U[1]) % p])
                A0,A1,A2,K,L = [rem(interp(z),R0) for z in zip(*coeffs)]
                comparison = add(add(mul(A2,mul(K,K)),scale(mul(A1,mul(L,K)),-1)),
                                 mul(A0,mul(L,L)))
                unit = gcd(R0,comparison)
            assert len(unit) == 1 and unit[0], (r,s,w,x,R0,unit)
            results.append(unit[0])
        return R0[-1],results

    counts = [[0]*3 for _ in range(2)]
    products = [[1]*3 for _ in range(2)]
    leaders = [1,1]
    rank_four_counts = [0]*3
    rank_four_products = [[1]*3 for _ in range(3)]

    def record(i,leader,results):
        leaders[i] = leaders[i]*leader % p
        for j,v in enumerate(results):
            counts[i][j] += 1
            products[i][j] = products[i][j]*v % p

    for a in S:
        D = [x for x in S if x != a]
        omega = {x:J(card([0,*S],x),a) for x in S}
        dp = {x:prod(x-y for y in S if x != y) % p for x in S}
        assert all(omega.values()) and all(dp.values())
        for t,u in combinations(D,2):
            B = [x for x in D if x not in (t,u)]
            sca = {x:inv(omega[x]*dp[x]) for x in B}
            for r,s,w in permutations(B):
                record(0,*leading_four(r,s,w,(a,t,u),
                             lambda T:{x:(1+T*(x-a))*sca[x] % p for x in B},3))
            h0 = {x:(x-a)*sca[x] % p for x in B}
            for r,s,w in permutations([a,*B],3):
                if a not in (r,s,w):
                    continue
                x, = set(B)-{r,s,w}
                record(1,*leading_four(r,s,w,(x,t,u),lambda T:{**h0,a:T},2))
            for y in B:
                hy = {x:(x-y)*sca[x] % p for x in B}
                for r,s,w in permutations([a]+[x for x in B if x != y]):
                    _, units = leading_four(r,s,w,(y,t,u),lambda T:{**hy,a:T},2,zero_clock=y)
                    k = (r,s,w).index(a)
                    for j,v in enumerate(units):
                        rank_four_counts[j] += 1
                        rank_four_products[j][k] = rank_four_products[j][k]*v % p

    assert counts == [[360]*3,[1080]*3]
    assert products == [[81278,66817,13735],[65870,94708,33141]]
    assert leaders == [75609,17281]
    print("six-proper physical-ten free fourth, nonzero M(a):",p,counts[0],leaders[0],products[0])
    print("six-proper physical-ten free fourth, ignored old a:",p,counts[1],leaders[1],products[1])

    assert rank_four_counts == [1080]*3
    assert rank_four_products == [[6868]*3,[8201]*3,[7092]*3]
    print("six-proper physical-ten singleton-root rank-four:",p,rank_four_counts,rank_four_products)

    if '--six-shared-early-pair' in __import__('sys').argv[1:]:
        # Six shared, dead literal origin: early pair of weighted stages.
        mask_n, mask_p = [0,0], [1,1]
        const_n, const_p = [0,0], [1,1]
        zero_n, zero_p = 0, 1
        cyc_n, cyc_ld, cyc_p = [0]*3, [1]*3, [1]*3
        contrast_n, contrast_p = 0, 1
        early_weight_p, contrast_weight_p = 1, 1
        theta_n, theta_p = [0,0], [1,1]
        contrast_det = aux['helpers'](p,S)[5]
        leg = [-1,56,-756,4200,-11550,16632,-12012,3432]
        for a,b in permutations(S,2):
            T = [x for x in S if x != b]
            U = [x for x in T if x != a]
            omega = {x:J(card([0,*T],x),a) for x in T}
            W = {x:inv(omega[x]*prod(x-y for y in T if y!=x)) for x in T}
            # Adjacent contrast: genuine cardinal pools at both actual receivers.
            ratio = ev(leg,b)*inv(ev(leg,a)) % p
            cards = {x:card([0,*S],x) for x in U}
            contrast = {x:(J(cards[x],b)-ratio*J(cards[x],a)) % p for x in U}
            assert all(contrast.values())
            early_weight_p = early_weight_p*prod(omega[x] for x in U) % p
            contrast_weight_p = contrast_weight_p*prod(contrast.values()) % p
            for X in combinations(U,3):
                v = contrast_det([[contrast[x],x*contrast[x],omega[x]] for x in X])
                assert v, (a,b,X)
                contrast_n += 1
                contrast_p = contrast_p*v % p
            for j,theta in enumerate((0,a)):
                v = contrast_det([[contrast[x],x*contrast[x],x*x*contrast[x],
                                   omega[x]*(x-theta)] for x in U])
                assert v, (a,b,theta)
                theta_n[j] += 1
                theta_p[j] = theta_p[j]*v % p
            marks = {x:inv(x*(x-a)*omega[x]*
                          prod((x-y)**2 for y in U if y!=x)) for x in U}
            L0 = sum(marks.values()) % p
            L1 = sum(x*q for x,q in marks.items()) % p
            for y in T:
                v = (y*L0-L1) % p
                assert v, (a,b,y)
                k = int(y == a)
                mask_n[k] += 1
                mask_p[k] = mask_p[k]*v % p
                h = {x:(x-y)*W[x] % p for x in T}
                for r,s,w in permutations([x for x in T if x != y],3):
                    v, _ = leading_four(r,s,w,(),lambda _:h,0)
                    const_n[k] += 1
                    const_p[k] = const_p[k]*v % p
                if y == a:
                    for r,s in permutations(U,2):
                        B = row((r,s,a),[moment(a,j) for j in (1,2,3)])
                        v = (B[r]*h[r]+B[s]*h[s]) % p
                        assert v, (a,b,r,s)
                        zero_n += 1
                        zero_p = zero_p*v % p

            g = {x:(x*L0-L1)*W[x] % p for x in T}
            def check(i, lead, units):
                cyc_n[i] += 1
                cyc_ld[i] = cyc_ld[i]*lead % p
                cyc_p[i] = cyc_p[i]*prod(units) % p
            for r,s,w in permutations(T,3):
                xs = tuple(x for x in T if x not in (r,s,w))
                if a not in (r,s,w):
                    check(0,*leading_four(r,s,w,(),lambda _:g,0))
                else:
                    check(1,*leading_four(r,s,w,xs,lambda z:{**g,a:z},2,
                                         fixed_profile=True))
                check(2,*leading_four(r,s,w,xs,
                                     lambda z:{x:W[x]*(1+z*(x-a))%p for x in T},
                                     3,fixed_profile=True))
        assert (mask_n,mask_p) == ([120,30],[55091,49063])
        assert (const_n,const_p) == ([2880,720],[779,41160])
        assert (zero_n,zero_p) == (360,33489)
        assert (cyc_n,cyc_ld,cyc_p) == (
            [720,1080,1800],[53871,24218,95482],[1,44562,51925])
        print("six-shared early pair, masked affine row:",p,mask_n,mask_p)
        print("six-shared early pair, fixed cubic profile:",p,const_n,const_p)
        print("six-shared early pair, F4-clean old a:",p,zero_n,zero_p)
        print("six-shared early pair, cyclic rows:",p,cyc_n,cyc_ld,cyc_p)
        assert (contrast_n,contrast_p,early_weight_p,contrast_weight_p) == (
            120,81816,78608,5459)
        assert (theta_n,theta_p) == ([30,30],[72331,92596])
        print("six-shared adjacent contrast, two strict repeats:",p,
              contrast_n,contrast_p,early_weight_p,contrast_weight_p,theta_n,theta_p)

    if '--physical-ten-early-away' in __import__('sys').argv[1:]:
        I,fit = inv,interp
        resultant = lambda F,G: aux["binary_resultant"](F,G,det)

        def actual_samples(r,s,w,x):
            start,end = actual_four(r,s,w,(x,))
            def sample(h):
                a = start(h)
                return a[-1],*end(a,x,h[x])
            def seeded(h):
                a = start(h)
                return a[-1],lambda H:end(a,x,H)
            return sample,seeded

        def quotient(F,G):
            F = list(F)
            ans = [0]*(len(F)-len(G)+1)
            b = I(G[-1])
            for k in reversed(range(len(ans))):
                ans[k] = c = F[k+len(G)-1]*b % p
                for j,v in enumerate(G):
                    F[k+j] = (F[k+j]-c*v) % p
            assert not any(F)
            return ans

        def tests(r,s,w,x,model):
            sample,_ = actual_samples(r,s,w,x)
            def gate(m):
                F0,F1,F2 = map(fit,zip(*(sample(model(m,T)) for T in range(3))))
                return resultant(F0,F1),resultant(F0,F2)
            return tuple(map(fit,zip(*(gate(m) for m in range(11)))))

        counts = [0]*3
        products = [[1]*3 for _ in range(3)]
        dp = {z:prod(z-y for y in S if z != y) % p for z in S}
        for a in S:
            D = [z for z in S if z != a]
            om = {z:J(card([0,*S],z),a) for z in S}
            sc = {z:I(om[z]*dp[z]) for z in D}
            for t,u in combinations(D,2):
                B = [z for z in D if z not in (t,u)]
                def model(m,T):
                    return {a:T,**{z:(1+(z-a)*m)*sc[z] % p for z in B}}
                for x in B:
                    for r,s,w in permutations([a]+[z for z in B if z != x]):
                        y,z = [q for q in (r,s,w) if q != a]
                        guard = [1,(y-a)+(z-a),(y-a)*(z-a)]
                        P,Q = [quotient(F,guard) for F in tests(r,s,w,x,model)]
                        assert len(P) == len(Q) == 9 and P[-1] and Q[-1]
                        d = resultant(P,Q)
                        assert d,(a,t,u,r,s,w,x)
                        k = (r,s,w).index(a)
                        counts[k] += 1
                        products[k] = [v*b % p for v,b in zip(products[k],(P[-1],Q[-1],d))]
        assert counts == [360,360,360]
        assert products == [[49470,9491,86296]]*3
        print("six-proper physical-ten fourth singleton:",p,counts,products)


        # Fourth clock is a first physical copy of one of the two off-current
        # repeated labels. The same true fourth comparator supplies the free
        # cube gate; another paid cut comes from the scalar sixth/seventh ranks.
        def unit_gcd(F,G):
            U = gcd(F,G)
            assert len(U)==1 and U[0]
            return U[0]

        def free_fourth(g):
            (U0,V0),(U1,V1),(U2,V2) = [g(h) for h in range(3)]
            return U0,U1,U2,V0,V1,V2

        def reduced_rank_bank(a,t,u,B,D,omega,scale_cube,dj):
            q = lambda z: (z-t)*(z-u)%p
            i0 = D.index(B[0])
            def sample(m):
                f0 = {z:(1+(z-a)*m)*scale_cube[z]*q(z)%p if z in B else 0 for z in D}
                f = {z:(z-a)*f0[z]%p for z in D}
                jf = {z:sum(dj[z,y]*f[y] for y in D)%p for z in D}
                # The fourth column of the K bank is quadratic in T.
                def minors(T):
                    ft = {**f0,a:q(a)*T}
                    U = {z:((omega[a]*T-I(dp[a]))*f0[z]
                            -T*sum(dj[z,y]*ft[y] for y in [a,*D]))%p for z in D}
                    K = [[f[z],z*f[z]%p,jf[z],U[z]] for z in D]
                    return [(-1)**i*det(K[:i]+K[i+1:])%p for i in range(5)]
                elcoef = list(map(fit,zip(*(minors(T) for T in range(3)))))
                i = next(i for i,z in enumerate(D) if f[z])
                c = (-1)**(i+i0)*I(f[D[i]])
                def reduced(T):
                    el = {z:ev(F,T) for z,F in zip(D,elcoef)}
                    return c*det([[omega[z],el[z],z*el[z],
                                   sum(el[y]*dj[y,z] for y in D)]
                                   for j,z in enumerate(D) if j!=i])%p
                return fit([reduced(T) for T in range(7)])
            return [sample(m) for m in range(35)]

        cut_counts = [0]*3
        cut_products = [[1]*5 for _ in range(3)]
        for a in S:
            D = [z for z in S if z!=a]
            omega = {z:J(card([0,*S],z),a) for z in S}
            sc = {z:I(omega[z]*dp[z]) for z in D}
            dj = {(x,y):J(card([0,*S],y),x) for x in D for y in S}
            for t,u in combinations(D,2):
                B = [z for z in D if z not in (t,u)]
                G = reduced_rank_bank(a,t,u,B,D,omega,sc,dj)
                for y in B:
                    for r,s,w in permutations([a]+[z for z in B if z!=y]):
                        hroots = [z for z in (r,s,w) if z!=a]
                        guard = [1]
                        for z in hroots:
                            for _ in range(3):
                                guard = mul(guard,[1,z-a])
                        k = (r,s,w).index(a)
                        for x in (t,u):
                            _,actual = actual_samples(r,s,w,x)
                            def third(m,T):
                                return actual({a:T,**{z:(1+(z-a)*m)*sc[z]%p for z in hroots}})
                            H2 = I(2)
                            def residual(m,T):
                                R0,g = third(m,T)
                                A0,U1,U2,V0,V1,V2 = free_fourth(g)
                                A2 = (U2-2*U1+A0)*H2%p
                                A1 = (U1-A2-A0)%p
                                K = (V0-x*A0)%p
                                L = (V1-x*U1-K)%p
                                assert (V2-x*U2-K-2*L)%p==0
                                return R0,(A2*K*K-A1*L*K+A0*L*L)%p
                            norm_c,norm_g = [],[]
                            for m in range(35):
                                if m<27:
                                    pairs = [residual(m,T) for T in range(7)]
                                    F0 = fit([v for v,_ in pairs[:3]])
                                    F1 = fit([v for _,v in pairs])
                                    norm_c.append(resultant(F0,F1))
                                else:
                                    F0 = fit([third(m,T)[0] for T in range(3)])
                                norm_g.append(resultant(F0,G[m]))
                            P = quotient(fit(norm_c),guard)
                            Q = quotient(fit(norm_g),guard)
                            ds = [fit([third(-I(z-a)%p,T)[0] for T in range(3)])[1]
                                  for z in hroots]
                            assert all(ds) and len(P)==21 and len(Q)==29 and P[-1] and Q[-1]
                            unit = unit_gcd(P,Q)
                            cut_counts[k] += 1
                            cut_products[k] = [v*b % p for v,b in zip(
                                cut_products[k],(*ds,P[-1],Q[-1],unit))]
        assert cut_counts == [720,720,720]
        assert cut_products == [[65937,65937,23130,27019,80261]]*3
        print("six-proper physical-ten doubled fourth:",p,cut_counts,cut_products)

    if '--physical-ten-singleton-root-norm' in __import__('sys').argv[1:]:
        I,fit = inv,interp

        def algebra(g,lead,L):
            a,b,c = g[:3]
            zero = (0,0,0)
            def minus(u,v):
                return tuple((x-y)%p for x,y in zip(u,v))
            def shift(u):
                x,y,z=u
                return -a*z%p,(x-b*z)%p,(y-c*z)%p
            def red(F):
                u=zero
                for w in reversed(F):
                    x,y,z=shift(u)
                    u=((x+w)%p,y,z)
                return u
            def mul(u,v):
                x,y,z=u; r,s,t=v
                return red((x*r,x*s+y*r,x*t+y*s+z*r,y*t+z*s,z*t))
            h,k,_ = lead
            if k:
                root=-h*I(k)%p
                j=-I(k*ev(g,root))%p
                invlead = ((b+c*root+root*root)*j%p,(c+root)*j%p,j)
            else:
                invlead = (I(h),0,0)
            assert mul(lead,invlead)==(1,0,0)
            def vshift(U,Q):
                u = U[-1]
                return [minus(x,mul(u,y)) for x,y in zip([zero,*U[:-1]],Q)]
            def reduce_v(F,Q):
                R=[zero]*L
                for a0 in reversed(F):
                    R=vshift(R,Q)
                    R[0]=tuple((x+y)%p for x,y in zip(R[0],a0))
                return R
            def norm(R,Q):
                columns=[]
                V=R
                for j in range(L):
                    U=V
                    for i in range(3):
                        columns.append([x for a0 in U for x in a0])
                        U=[shift(a0) for a0 in U]
                    V=vshift(V,Q)
                return det(columns)
            return red,mul,invlead,reduce_v,norm

        guard_n=0; guard_p=[1]*8
        lead_n=[0,0]; lead_p=[1,1]
        case_n=[0,0]; norm_p=[1,1]
        dp={z:prod(z-w for w in S if z!=w)%p for z in S}
        for a in S:
            D=[z for z in S if z!=a]
            om={z:J(card([0,*S],z),a) for z in S}
            J0={(z,w):J(card([0,*S],w),z) for z in D for w in S}
            for t,u in combinations(D,2):
                B=[z for z in D if z not in (t,u)]
                q=lambda z:(z-t)*(z-u)%p
                for y in B:
                    E=[z for z in B if z!=y]; W=[t,u,y]; A=[a,*E]
                    hp={z:(z-y)*I((a-y)*om[z]*dp[z])%p for z in E}
                    JP={x:sum(J0[x,z]*q(z)*hp[z] for z in E)%p for x in W}
                    JF={x:sum(J0[x,z]*(z-a)*q(z)*hp[z] for z in E)%p for x in W}
                    vals=[*[JF[z] for z in W],det([[JF[x],JP[x],J0[x,a]] for x in W])]
                    for j,k in combinations(W,2):
                        w,=set(W)-{j,k}
                        z=E[0]
                        def lj(i):return (JF[k]*J0[j,i]-JF[j]*J0[k,i])%p
                        vals.append((om[z]*lj(w)-om[w]*lj(z))%p)
                    def gw(T):
                        U={z:(JP[z]+T*q(a)*J0[z,a])%p for z in W}
                        el={x:(JF[W[i-2]]*U[W[i-1]]-JF[W[i-1]]*U[W[i-2]])%p for i,x in enumerate(W)}
                        return det([[om[z],el.get(z,0),z*el.get(z,0),
                                     sum(el[x]*J0[x,z] for x in W)] for z in D if z!=E[0]])
                    G=fit([gw(T) for T in range(4)])
                    vals.append(G[-1])
                    assert all(vals)
                    guard_n+=1
                    guard_p=[v*z%p for v,z in zip(guard_p,vals)]
                    g=[v*I(G[-1])%p for v in G]
                    CH={z:[sum(hp[x]*ev(card(A,x),z) for x in E)%p,
                           ev(card(A,a),z),prod(z-x for x in A)%p] for z in [*A,t,u]}
                    def model(T,V):return {z:(v+T*l+V*d)%p for z,(v,l,d) in CH.items()}
                    grid=[[model(T,V) for V in range(5)] for T in range(5)]
                    for r,s,w in permutations([*A,t,u],3):
                        k=sum(x in (t,u) for x in (r,s,w))
                        if not k:
                            continue
                        cand=tuple(z for z in CH if z not in (r,s,w))
                        start,end=actual_four(r,s,w,cand)
                        bank=[[start(h) for h in row] for row in grid]
                        L=k+1
                        f0=list(map(fit,zip(*(fit([v[-1] for v in row[:L+1]])
                                               for row in bank[:4]))))
                        lead=f0[-1]
                        assert not any(lead[2:]) and (k==1 or lead[1]==0)
                        c,d=lead[:2]
                        v=ev(G,-c*I(d)) if d else c
                        assert v
                        lead_n[k-1]+=1
                        lead_p[k-1]=lead_p[k-1]*v%p
                        red,mul,invlead,reduce_v,norm=algebra(g,(c,d,0),L)
                        Q=[mul(red(v),invlead) for v in f0[:-1]]
                        for x in cand:
                            vals=[fit([end(z,x,z[0][x])[0] for z in row]) for row in bank]
                            F=[red(fit(v)) for v in zip(*vals)]
                            nr=norm(reduce_v(F,Q),Q)
                            assert nr,(a,t,u,y,r,s,w,x)
                            case_n[k-1]+=1
                            norm_p[k-1]=norm_p[k-1]*nr%p

        assert (guard_n,guard_p)==(
            180,[4473,87669,97057,78391,78868,13955,66883,72620])
        assert (lead_n,lead_p)==([6480,3240],[31256,95362])
        assert (case_n,norm_p)==([12960,6480],[99117,740])
        print("six-proper physical-ten singleton root, scalar guards:",p,guard_n,guard_p)
        print("six-proper physical-ten singleton root, monic leaders:",p,lead_n,lead_p)
        print("six-proper physical-ten singleton root, fourth norms:",p,case_n,norm_p)

    if '--physical-ten-ignored-a-closure' in __import__('sys').argv[1:]:
        def check_ignored_a_closure():
            I,fit = inv,interp

            def r_ops(g):
                a,b,c=g[:3]
                def add(U,V,sgn=1):
                    return tuple((x+sgn*y)%p for x,y in zip(U,V))
                def scale(U,s):
                    return tuple(x*s%p for x in U)
                def shift(u):
                    x,y,z=u
                    return -a*z%p,(x-b*z)%p,(y-c*z)%p
                def red(F):
                    u=zero
                    for w in reversed(F):
                        x,y,z=shift(u)
                        u=((x+w)%p,y,z)
                    return u
                def mul(u,v):
                    x,y,z=u; r,s,t=v
                    return red((x*r,x*s+y*r,x*t+y*s+z*r,y*t+z*s,z*t))
                def invA(v):
                    P=list(zip(v,shift(v),shift(shift(v))))
                    d=det(P)
                    if not d:return None
                    U=[1,0,0]
                    return tuple(det([list(row[:j])+[u]+list(row[j+1:])
                                      for row,u in zip(P,U)])*I(d)%p for j in range(3))
                def trim(U):
                    while U and U[-1]==zero:U.pop()
                    return U
                def pa(U,V,sgn=1):
                    return trim([add(U[i] if i<len(U) else zero,
                                     V[i] if i<len(V) else zero,sgn)
                                 for i in range(max(len(U),len(V)))])
                def ps(U,v):
                    return trim([mul(u,v) for u in U])
                def pm(U,V):
                    if not U or not V:return []
                    R=[zero]*(len(U)+len(V)-1)
                    for j,u in enumerate(U):
                        for k,v in enumerate(V):
                            R[j+k]=add(R[j+k],mul(u,v))
                    return trim(R)
                def mod(F,Q):
                    R=list(F);L=len(Q)
                    while len(R)>L:
                        c=R[-1];k=len(R)-1-L
                        for j,q in enumerate(Q):
                            R[k+j]=add(R[k+j],mul(c,q),-1)
                        R.pop();trim(R)
                    return R
                def norm(F,Q):
                    L=len(Q)
                    V=mod(F,Q);cols=[]
                    for j in range(L):
                        U=V
                        for i in range(3):
                            cols.append([c for a0 in U+[zero]*(L-len(U)) for c in a0])
                            U=[shift(a0) for a0 in U]
                        V=mod([zero]+V,Q)
                    return det(cols)
                return add,scale,shift,red,mul,invA,trim,pa,ps,pm,mod,norm

            dpf={z:prod(z-x for x in S if z!=x)%p for z in S}
            zero=(0,0,0)
            guard_count=0; guard_products=[1,1]
            fixed_count=[0,0,0]; fixed_products=[[1,1] for _ in range(3)]
            one_count=[0,0,0]; one_products=[[1,1] for _ in range(3)]
            two_count=[0,0,0]; two_products=[[1,1,1] for _ in range(3)]
            def record(count,products,k,*vals):
                assert all(vals)
                count[k]+=1
                products[k]=[u*v%p for u,v in zip(products[k],vals)]

            for a in S:
                D=[z for z in S if z!=a]
                om={z:J(card([0,*S],z),a) for z in S}
                LC={(x,z):J(card([0,*S],z),x) for x in D for z in S}
                for t,u in combinations(D,2):
                    B=[z for z in D if z not in (t,u)]
                    q=lambda z:(z-t)*(z-u)%p
                    h={z:(z-a)*I(om[z]*dpf[z])%p for z in B}
                    p0={z:q(z)*h[z] if z in B else 0 for z in D}
                    F={z:(z-a)*p0[z]%p for z in D}
                    JF={x:sum(LC[x,z]*F[z] for z in D)%p for x in D}
                    def gate(T):
                        pp={**p0,a:q(a)*T}
                        U={x:(om[a]*p0[x]-sum(LC[x,z]*pp[z] for z in S))%p for x in D}
                        K=[[F[x],x*F[x],JF[x],U[x]] for x in D]
                        el={z:(-1)**i*det(K[:i]+K[i+1:])%p for i,z in enumerate(D)}
                        return det([[om[z],el[z],z*el[z],sum(el[x]*LC[x,z] for x in D)]
                                    for z in D if z!=B[0]])
                    G=fit([gate(T) for T in range(4)])
                    assert G[0] and G[-1]
                    guard_count+=1
                    guard_products=[d*b%p for d,b in zip(guard_products,[G[0],G[-1]])]
                    g=[v*I(G[-1])%p for v in G]
                    add,sca,shift,red,mul,invA,trim,pa,ps,pm,mod,norm=r_ops(g)
                    norm_a=lambda A:det([A,shift(A),shift(shift(A))])
                    for e,x1 in ((t,u),(u,t)):
                        # Exactly one off-current clock in the first four; old a absent.
                        for x in B:
                            for r,s,w in permutations([e]+[z for z in B if z!=x]):
                                start,end=actual_four(r,s,w,(x,))
                                def sample_fixed(V):
                                    v=start({**h,e:V})
                                    return v[-1],*end(v,x,h[x])
                                F0,F1,F2=map(fit,zip(*(sample_fixed(V) for V in range(3))))
                                d=gcd(gcd(F0,F1),F2)
                                assert len(d)==1
                                record(fixed_count,fixed_products,(r,s,w).index(e),F0[2],d[0])

                        # One free early cube; either two B and old a or last x1 free.
                        grid=[[{**h,a:T,e:V} for V in range(5)] for T in range(5)]
                        cases=[]
                        for b,c in combinations(B,2):
                            U=[a,e,b,c]
                            for r,s,w in permutations(U,3):
                                if e in (r,s,w):
                                    x,=set(U)-{r,s,w}
                                    cases.append((r,s,w,x,int(x==a)))
                        for b,c in combinations([a,*B],2):
                            cases.extend((*T,x1,2) for T in permutations([e,b,c]))
                        for r,s,w,x,k in cases:
                            start,end=actual_four(r,s,w,(x,))
                            bank=[[start(v) for v in row] for row in grid]
                            f0=list(map(fit,zip(*(fit([v[-1] for v in row[:3]]) for row in bank[:4]))))
                            cc,dd,*hi=f0[-1]
                            assert not any(hi)
                            leader=red(f0[-1]); il=invA(leader)
                            assert il is not None
                            Q=[mul(red(v),il) for v in f0[:-1]]
                            def field_fit(tbl):
                                return mod([red(fit(v)) for v in zip(*(fit(row) for row in tbl))],Q)
                            if k<2:
                                residual=field_fit([[end(v,x,v[0][x])[0] for v in row] for row in bank])
                            else:
                                def cofs(z):
                                    (A0,V0),(U1,V1),(U2,V2)=[end(z,x,W) for W in range(3)]
                                    A2=(U2-2*U1+A0)*I(2)%p
                                    A1=(U1-A0-A2)%p
                                    K=(V0-x*A0)%p
                                    L=(V1-x*U1-K)%p
                                    assert (V2-x*U2-K-2*L)%p==0
                                    return A2,A1,A0,K,L
                                F0=[[cofs(v) for v in row] for row in bank]
                                A2,A1,A0,K,L=[field_fit([[z[i] for z in row] for row in F0])
                                               for i in range(5)]
                                residual=pa(pa(pm(A2,pm(K,K)),pm(A1,pm(L,K)),-1),pm(A0,pm(L,L)))
                            record(one_count,one_products,k,norm_a(leader),norm(residual,Q))

                    # Both off-current clocks occur in the first three; W denotes u's cube.
                    for v in [a,*B]:
                        for r,s,w in permutations([t,u,v]):
                            for x in [z for z in [a,*B] if z!=v]:
                                k=0 if a==v else (1 if a==x else 2)
                                start,end=actual_four(r,s,w,(x,))
                                def rows(T,V,W):
                                    H={**h,a:T,t:V,u:W}
                                    A0=start(H)
                                    return [A0[-1],*end(A0,x,H[x])]
                                vals=[[[rows(T,V,W) for W in range(3)]
                                       for V in range(3)] for T in range(3)]
                                Fs=[]
                                for i in range(3):
                                    coeffs=[list(map(fit,zip(*(fit([v[i] for v in row]) for row in vals[T]))))
                                            for T in range(3)]
                                    Fs.append([[tuple(fit([v[j][l] for v in coeffs]))
                                                for l in range(3)] for j in range(3)])
                                cv=[P[1][2] for P in Fs]
                                cw=[P[2][1] for P in Fs]
                                assert all(P[2][2]==zero for P in Fs)
                                lam=[add(mul(cv[j],cw[l]),mul(cv[l],cw[j]),-1)
                                     for j,l in ((1,2),(2,0),(0,1))]
                                Qw=[[] for _ in range(3)]
                                for P,s0 in zip(Fs,lam):
                                    Qw=[pa(v,ps(w,s0)) for v,w in zip(Qw,P)]
                                assert all(len(v)<=3-i for i,v in enumerate(Qw)) and Qw[2]
                                iq=invA(Qw[2][0])
                                assert iq is not None
                                Q0,Q1=[ps(P,iq) for P in Qw[:2]]
                                A=[pa(U[0],pm(Q0,U[2]),-1) for U in Fs[:2]]
                                C=[pa(U[1],pm(Q1,U[2]),-1) for U in Fs[:2]]
                                H=pa(pm(A[0],C[1]),pm(A[1],C[0]),-1)
                                assert len(H)==6 and H[0]==zero
                                ih=invA(H[-1])
                                assert ih is not None
                                QV=ps(H[1:-1],ih); QV=QV+[zero]*(4-len(QV))
                                AA,BB=A[0],C[0]
                                N=pa(pa(pm(pm(BB,BB),Q0),pm(pm(AA,BB),Q1),-1),pm(AA,AA))
                                assert not N or N[0]==zero
                                record(two_count,two_products,k,norm_a(Qw[2][0]),norm_a(H[-1]),norm(N[1:],QV))

            assert (guard_count,guard_products)==(60,[71998,45693])
            assert (fixed_count,fixed_products)==([720]*3,[[40801,92282],[40801,92282],[40801,38096]])
            assert (one_count,one_products)==([4320,2160,4320],[[44569,73942],[22266,63641],[34432,20848]])
            assert (two_count,two_products)==([1080,1080,2160],[[29121,66494,26926],[26532,57108,74557],[70854,62859,87667]])
            print("six-proper ignored a, fixed fourth:",p,fixed_count,fixed_products)
            print("six-proper ignored a, one early cube:",p,one_count,one_products)
            print("six-proper ignored a, two early cubes:",p,two_count,two_products)

        check_ignored_a_closure()

    if '--physical-ten-reflected-five' in __import__('sys').argv[1:]:
        def check_reflected_five():
            I=inv
            cache={n:[card(list(range(n)),x) for x in range(n)] for n in (3,4,5,6)}
            def fit(V):
                return [sum(y*q[j] for y,q in zip(V,cache[len(V)]))%p for j in range(len(V))]

            def base_ring(G):
                G=[z*I(G[-1])%p for z in G];N=len(G)-1
                zero=tuple([0]*N)
                def add(a,b,sgn=1):return tuple((x+sgn*y)%p for x,y in zip(a,b))
                def sc(a,s):return tuple(s*x%p for x in a)
                def shift(a):return tuple(((a[j-1] if j else 0)-a[-1]*G[j])%p for j in range(N))
                def red(F):
                    C=list(F)+[0]*max(0,N-len(F))
                    for j in range(len(C)-1,N-1,-1):
                        w=C[j]%p
                        if w:
                            for k in range(N):C[j-N+k]-=w*G[k]
                    return tuple(x%p for x in C[:N])
                def mul(A,B):
                    C=[0]*(2*N-1)
                    for j,a in enumerate(A):
                        if a:
                            for k,b in enumerate(B):C[j+k]+=a*b
                    return red(C)
                def matrix(a):
                    L=[]
                    for _ in range(N):
                        L.append(a);a=shift(a)
                    return list(zip(*L))
                def norm(a): return det(matrix(a))
                def inverse(a):
                    m=matrix(a);d=det(m)
                    if not d:return None
                    return tuple(det([list(row[:j])+[int(i==0)]+list(row[j+1:]) for i,row in enumerate(m)])*I(d)%p
                                 for j in range(N))
                return zero,add,sc,red,mul,norm,inverse
            def quadratic_ring(g,c0,c1):
                z,add0,sc0,red0,mul0,norm0,inv0=g
                zz=(z,z);one=(red0([1]),z)
                def add(A,B,sgn=1):return add0(A[0],B[0],sgn),add0(A[1],B[1],sgn)
                def scale(A,s):return sc0(A[0],s),sc0(A[1],s)
                def mul(A,B):
                    P=mul0(A[1],B[1])
                    return (add0(mul0(A[0],B[0]),mul0(c0,P),-1),
                            add0(add0(mul0(A[0],B[1]),mul0(A[1],B[0])),mul0(c1,P),-1))
                def shift(A):return sc0(mul0(c0,A[1]),-1),add0(A[0],mul0(c1,A[1]),-1)
                def reduce(F):
                    u=zz
                    for v in reversed(F):
                        u=add(shift(u),(v,z))
                    return u
                def trace_norm(A):
                    b0,b1=A
                    return add0(add0(mul0(b0,b0),mul0(c1,mul0(b0,b1)),-1),mul0(c0,mul0(b1,b1)))
                def norm(A):return norm0(trace_norm(A))
                def inverse(A):
                    N=inv0(trace_norm(A))
                    if N is None:return None
                    b0,b1=A
                    return mul0(N,add0(b0,mul0(c1,b1),-1)),sc0(mul0(N,b1),-1)
                return zz,one,add,scale,mul,reduce,norm,inverse

            def central(a,t,u):
                D=[z for z in S if z!=a]; T=[0,*S]
                B=[z for z in D if z not in (t,u)]
                Om={z:J(card(T,z),a) for z in S}
                DP={z:prod(z-y for y in S if y!=z)%p for z in S}
                L={(x,z):J(card(T,z),x) for x in D for z in S}
                b={z:(z-a)*(z-u)*I(Om[z]*DP[z])%p if z!=u else 0 for z in D}
                q=lambda z:(z-t)*(z-u)%p
                def gate(m):
                    H={z:b[z]*(1+m*(z-a))%p for z in D}
                    K=[[H[x],x*H[x],x*x*H[x],sum(L[x,z]*H[z] for z in D)] for x in D]
                    F=[sum(L[x,z]*z*H[z] for z in D) for x in D]
                    G=det([r+[f] for r,f in zip(K,F)])
                    E={z:(-1)**i*det(K[:i]+K[i+1:])%p for i,z in enumerate(D)}
                    p0={z:q(z)*(1+m*(z-a))*I(Om[z]*DP[z])%p for z in B}
                    U0=-sum(E[z]*p0[z] for z in B)*I(DP[a])%p
                    U1=sum(E[x]*(Om[a]*p0.get(x,0)-sum(L[x,z]*p0[z] for z in B)) for x in D)%p
                    U2=-q(a)*sum(E[z]*L[z,a] for z in D)%p
                    return G,U0,U1,U2,K[D.index(u)][3]
                vals=list(map(fit,zip(*(gate(i) for i in range(6)))))
                G,U0,U1,U2,Jhu=vals
                assert G[-1] and G[0] and U2[-1]==0
                ring=base_ring(G)
                _,_,_,red,mul,norm,inv0=ring
                units=[G[-1],G[0],*[norm(red(v)) for v in (Jhu,U2,U0,[1,t-a],[1,u-a])]]
                assert all(units)
                li=inv0(red(U2)); assert li is not None
                c0=mul(li,red(U0));c1=mul(li,red(U1))
                A=quadratic_ring(ring,c0,c1)
                coeff1={z:I(Om[z]*DP[z]) for z in B}
                cc={z:card([a,*B],z) for z in [a,*B]}
                def model(m,T,V=0):
                    H={z:(1+m*(z-a))*coeff1[z]%p for z in B}
                    H[a]=T; H[u]=sum(ev(cc[z],u)*H[z] for z in cc)%p; H[t]=V
                    return H
                return A,ring,model,c0,c1,units


            count_j=0; prod_j=1
            for a in S:
                D=[z for z in S if z!=a]
                w={z:J(card([0,*S],z),a) for z in S}
                dP={z:prod(z-x for x in S if x!=z)%p for z in S}
                for t,u in permutations(D,2):
                    if D.index(t)>D.index(u):continue
                    B=[z for z in D if z not in (t,u)]
                    F={z:(z-a)*(z-t)*(z-u)*I(w[z]*dP[z])%p for z in B}
                    Jc={(x,z):J(card([0,*S],z),x) for x in (t,u) for z in B}
                    g=det([[sum(F[z]*Jc[x,z] for z in B),sum(z*F[z]*Jc[x,z] for z in B)]
                           for x in (t,u)])
                    assert g
                    count_j+=1;prod_j=prod_j*g%p
            counts=[0]*3; pairs=[0]*3
            products=[1]*3; norms=[1]*3; count0=0; norm0p=1
            guard_count=0; guard_products=[1]*7
            for a in S:
                D=[z for z in S if z!=a]
                for t,u in permutations(D,2):
                    AR,M,h,c0,c1,units=central(a,t,u)
                    guard_count+=1
                    guard_products=[x*y%p for x,y in zip(guard_products,units)]
                    zz,one,add,scale,mul,red,norm,invA=AR
                    zero,add0,sc0,red0,mul0,norm0,inv0=M
                    class El:
                        __slots__=('v',)
                        def __init__(self,v):
                            self.v=v if isinstance(v,tuple) else scale(one,v)
                        def __add__(self,b):
                            return El(add(self.v,b.v if isinstance(b,El) else scale(one,b)))
                        __radd__=__add__
                        def __sub__(self,b):
                            return El(add(self.v,b.v if isinstance(b,El) else scale(one,b),-1))
                        def __rsub__(self,b):
                            return El(add(scale(one,b),self.v,-1))
                        def __mul__(self,b):
                            return El(mul(self.v,b.v) if isinstance(b,El) else scale(self.v,b))
                        __rmul__=__mul__
                        def __mod__(self,n):
                            assert n==p
                            return self
                    em=El((red0([0,1]),zero)); et=El((zero,red0([1])))
                    eg0=h(0,0); egm=h(1,0); egt=h(0,1)
                    def model(V):
                        return {z:eg0[z]+(egm[z]-eg0[z])*em+(egt[z]-eg0[z])*et
                                if z!=t else V for z in S}
                    hs=[model(V) for V in range(3)]
                    half=I(2)
                    def quad(vals):
                        f0,f1,f2=vals
                        q=(f2-2*f1+f0)*half
                        return f0,f1-q-f0,q
                    for r,s,w in permutations(S,3):
                        if t not in (r,s,w):
                            if u in (r,s,w):
                                start,_=actual_four(r,s,w,())
                                d0=norm(start(hs[0])[-1].v)
                                assert d0,(a,t,u,r,s,w)
                                count0+=1;norm0p=norm0p*d0%p
                            continue
                        cand=tuple(z for z in S if z not in (r,s,w))
                        start,end=actual_four(r,s,w,cand)
                        bank=[start(H) for H in hs]
                        F0=quad([z[-1] for z in bank])
                        li=invA(F0[2].v)
                        k=(r,s,w).index(t)
                        assert li is not None,(a,t,u,r,s,w)
                        L=norm(F0[2].v)
                        counts[k]+=1;products[k]=products[k]*L%p
                        P0=F0[0]*El(li);P1=F0[1]*El(li)
                        def residue(A0):
                            b0,b1,b2=quad(A0)
                            return b0-b2*P0,b1-b2*P1
                        def qnorm(r):
                            A0,A1=r
                            return norm((A0*A0-P1*A0*A1+P0*A1*A1).v)
                        for x in cand:
                            F1,F2=zip(*(end(v,x,H[x]) for v,H in zip(bank,hs)))
                            n=qnorm(residue(F1))
                            assert n,(a,t,u,r,s,w,x)
                            pairs[k]+=1;norms[k]=norms[k]*n%p
            assert (count_j,prod_j)==(60,88659)
            assert (guard_count,guard_products)==(120,[87987,49515,94583,772,23895,23693,40115])
            assert (count0,norm0p)==(4320,89834)
            assert (counts,products)==([2400]*3,[69957]*3)
            assert (pairs,norms)==([7200]*3,[83563]*3)
            print("six-proper reflected five, strict visible axis:",p,count_j,prod_j)
            print("six-proper reflected five, quintic and quadratic units:",p,guard_count,guard_products)
            print("six-proper reflected five, no early extra cube:",p,count0,norm0p)
            print("six-proper reflected five, leading free cube units:",p,counts,products)
            print("six-proper reflected five, actual fourth residual norms:",p,pairs,norms)

        check_reflected_five()


if '--six-shared-first-seven' in __import__('sys').argv[1:]:
    if 'actual_four' not in globals():
        raise SystemExit('Use --physical-ten-fourth-cube --six-shared-first-seven')
    def check_six_shared_first_seven():
        _,hull,_,_,_,_,_,_ = aux['helpers'](p,S)
        def res(F,G): return aux['binary_resultant'](F,G,det)
        # The all-present first proper receiver has seven scalar labels.
        def geometry(b):
            T=[0,*S]
            K={x:J(hull([z for z in T if z!=x]),b) for x in T}
            D={x:prod(x-z for z in T if z!=x)%p for x in T}
            return T,K,D

        C=[0]*5
        P=[1]*5
        guard=[1]*5
        def rec(j,value):
            assert value%p
            C[j]+=1
            P[j]=P[j]*value%p

        for b,y in permutations(S,2):
            T,K,D=geometry(b)
            U=[i for i in S if i not in (b,y)]
            dp={x:prod(x-z for z in U if z!=x)%p for x in U}
            # Invisible genuine fifth: the received Hankel numerator is constant.
            c=[sum(x**j*K[x]*inv(dp[x]) for x in U)%p for j in range(3)]
            rec(0,c[0]*c[2]-c[1]**2)
            den=prod(K[x]-K[b] for x in U)%p
            assert den
            guard[0]=guard[0]*den%p
            h={x:D[x]*inv((K[x]-K[b])*dp[x])%p for x in U}
            for r,s,w in permutations(U,3):
                start,_=actual_four(r,s,w,())
                rec(1,start(h)[-1])

            # Zero old proper scalar weight (including every visible true fifth).
            den=prod(K[x]-K[y] for x in T if x!=y)%p
            assert den
            c={x:inv((K[x]-K[y])*dp[x]) for x in U}
            L=[sum(x**j*(x-y)*c[x] for x in U)%p for j in range(2)]
            N={x:(L[0]*x-L[1])%p for x in T}
            assert N[y] and N[b]
            h={x:D[x]*c[x]%p for x in U}
            h[y]=-D[y]*sum(N[x]*c[x] for x in U)*inv(N[y])%p
            assert h[y]
            for i,z in enumerate((den,N[y],N[b],h[y]),1):
                guard[i]=guard[i]*z%p
            for r,s,w in permutations([*U,y],3):
                start,_=actual_four(r,s,w,())
                rec(2,start(h)[-1])

        # Regular cyclic fifth, with arbitrary t=eta*L(b); no nonleading
        # specialization is removed except the proved scalar denominator zeros.
        cache={}
        leader=[1,1]
        def sample_fit(nodes,values):
            if nodes not in cache:
                cache[nodes]=[card(nodes,t) for t in nodes]
            return [sum(b*P[j] for b,P in zip(values,cache[nodes]))%p
                    for j in range(len(nodes))]

        def strip(F,r):
            # Exact division by T+r.
            Q=[0]*(len(F)-1)
            for j in range(len(Q)-1,-1,-1):
                Q[j]=(F[j+1]-(r*Q[j+1] if j+1<len(Q) else 0))%p
            assert (F[0]-r*Q[0])%p==0
            return Q

        for b in S:
            T,K,_=geometry(b)
            U=[x for x in S if x!=b]
            for r,s,w,x in permutations(U,4):
                B=(r,s,w,x)
                start,end=actual_four(r,s,w,(x,))
                def projection(t):
                    Q={i:(t+K[i])%p for i in B}
                    assert all(Q.values())
                    dq=[prod(Q[i] for i in B[:n])**2%p for n in (3,4)]
                    h={i:i*(i-b)*inv(Q[i])%p for i in B}
                    def sample(m):
                        H={i:(1+m*(i-r))*h[i]%p for i in B}
                        bank=start(H)
                        f=bank[-1]*dq[0]%p
                        g,k=end(bank,x,H[x])
                        return f,g*dq[1]%p,k*dq[1]%p
                    F,G,H=map(interp,zip(*(sample(m) for m in range(5))))
                    assert not F[-1]
                    return res(F[:4],G),res(F[:4],H)

                nodes=tuple(v for v in range(30) if all((v+K[i])%p for i in B))
                ts=nodes[:25]
                evals=list(zip(*(projection(t) for t in ts)))
                A,E=[sample_fit(ts,vs) for vs in evals]
                assert A[-1] and E[-1]
                assert tuple(ev(f,nodes[25]) for f in (A,E))==projection(nodes[25])
                leader=[z*f[-1]%p for z,f in zip(leader,(A,E))]
                for i in B[:3]:
                    for _ in range(4):
                        A,E=strip(A,K[i]),strip(E,K[i])
                assert len(A)==len(E)==13
                unit=gcd(A,E)
                assert len(unit)==1 and unit[0],(b,r,s,w,x)
                rec(3,unit[0])
                rec(4,prod(K[i]-K[j] for j in U for i in U if i>j))
        assert C==[30,720,1800,720,720] and P==[34239,26437,89766,94369,64765]
        assert guard==[52900,32333,94714,49063,38886] and leader==[76133,7293]
        print("all-present first seven:",p,C,P,guard,leader)

    check_six_shared_first_seven()


if {'--physical-ten-both-six-dependent-square', '--physical-eleven-active-old-a-cyclic-two-level'} & set(__import__('sys').argv[1:]):
    def check_both_six_dependent_square(active_eleven=False):
        from itertools import combinations
        shared = globals().get('aux')
        if shared is None:
            shared = run_path(str(Path(__file__).with_name('dirk14-external-clock-replay.py')))
        p, S = 100279, [26138,39768,49844,50436,60512,74142]
        inv, _, ev, card, J, det, _, _ = shared['helpers'](p,S)
        actual_four, _, _ = _shared_actual_four(p,S,inv,ev,card)
        resultant=shared["binary_resultant"]
        fit_bank={n:[card(range(n),i) for i in range(n)] for n in (3,4,12)}
        def fit(values):
            return [sum(x*B[j] for x,B in zip(values,fit_bank[len(values)]))%p
                    for j in range(len(values))]
        def replace(M,i,b):
            return [row[:i]+[x]+row[i+1:] for row,x in zip(M,b)]

        roles0=0
        simple=[1,1]
        for r,s,w in permutations(S,3):
            start,_=actual_four(r,s,w,())
            for j,(hr,hs) in enumerate(((1,0),(0,1))):
                Q=fit([start({r:hr,s:hs,w:i})[-1] for i in range(3)])
                assert Q[0]==0 and Q[1], (r,s,w,j,Q)
                simple[j]=simple[j]*Q[1]%p
            roles0+=1

        weight=1;model_roles=0;model_product=1
        case_roles=[0]*4
        case_prod=[[1]*3 for _ in range(4)]
        Pprime={z:prod(z-v for v in S if z!=v)%p for z in S}
        for a in S:
            O={z:J(card([0,*S],z),a) for z in S}
            assert all(O.values())
            weight=weight*prod(O[z]*Pprime[z] for z in S)%p
            for t,u in combinations([z for z in S if z!=a],2):
                B=[z for z in S if z not in (a,t,u)]
                marks=[a,*B]
                W={z:inv(O[z]*Pprime[z]) for z in B}
                C={z:card(marks,z) for z in marks}
                h={x:[sum(ev(C[z],x)*W[z] for z in B)%p,
                      sum(ev(C[z],x)*W[z]*(z-a) for z in B)%p,
                      ev(C[a],x)] for x in S}
                for r,s,w in permutations(S,3):
                    if active_eleven:
                        if a not in (r,s,w) or t in (r,s,w) or u in (r,s,w):
                            continue
                    elif t not in (r,s,w) and u not in (r,s,w):
                        continue
                    A=[h[z] for z in (r,s,w)]
                    d=det(A);assert d
                    model_roles+=1
                    model_product=model_product*d%p
                    columns=[[det(replace(A,i,[int(k==j) for j in range(3)]))*inv(d)%p
                              for i in range(3)] for k in range(3)]
                    Xs=[x for x in S if x not in (r,s,w)]
                    start,end=actual_four(r,s,w,Xs)
                    bank=[[start({r:1,s:S0,w:V}) for V in range(4)] for S0 in range(12)]
                    R0=[fit([A0[-1] for A0 in row[:3]]) for row in bank]
                    assert all(ev(f0,3)==row[3][-1] for f0,row in zip(R0,bank))
                    for x in Xs:
                        H=[sum(g*v for g,v in zip(h[x],b))%p for b in columns]
                        # Three exact zero coefficients: the other two early
                        # labels and x are the three singleton labels B.
                        zeros=[all(z in B for z in pair+(x,))
                               for pair in ((s,w),(r,w),(r,s))]
                        assert [v==0 for v in H]==zeros
                        case=(1+zeros.index(True)) if any(zeros) else 0
                        assert sum(zeros)<=1
                        F=[[],[]]
                        for s0,row in enumerate(bank):
                            for f,values in zip(F,zip(*(end(A0,x,
                                    (H[0]+H[1]*s0+H[2]*V)%p)
                                    for V,A0 in enumerate(row)))):
                                q=fit(values)
                                if case==3:
                                    assert q[-1]==0
                                    q=q[:3]
                                f.append(q)
                        # Form the actual bounded W-Sylvesters, retaining zero
                        # leading coefficients at individual sample values.
                        Ds=9 if case in (2,3) else 10
                        Div=2 if case==1 else 1
                        Qs=[]
                        for ff in F:
                            res=fit([resultant(f0,f1,det) for f0,f1 in zip(R0,ff)])
                            assert not any(res[:Div]+res[Ds+1:]) and res[Ds], (
                                a,t,u,r,s,w,x,case,"degree",res)
                            Qs.append(res[Div:Ds+1])
                        unit=resultant(*Qs,det)
                        assert unit,(a,t,u,r,s,w,x,case,"common")
                        case_roles[case]+=1
                        case_prod[case]=[v*z%p for v,z in zip(case_prod[case],
                                                               (Qs[0][-1],Qs[1][-1],unit))]
        assert (roles0,simple)==(120,[85674,85674])
        if active_eleven:
            assert (weight,model_roles,model_product)==(52439,1080,47219)
            assert case_roles==[2160,360,360,360]
            assert case_prod==[[44279,27621,62244],[64781,34608,28784],
                               [70330,73868,28784],[70439,68350,74842]]
            print("physical eleven, active old a all-six a+2B:",p,weight,model_roles,
                  model_product,case_roles,case_prod)
            return
        assert (weight,model_roles,model_product)==(52439,5760,41236)
        assert case_roles==[15120,720,720,720]
        assert case_prod==[[94596,87544,96377],[50648,16826,79940],
                           [20675,36665,79940],[18789,41036,17070]]
        print("both-six dependent square, simple slopes:",p,roles0,simple)
        print("both-six dependent square, scalar units:",p,weight,model_roles,model_product)
        print("both-six dependent square, first-four Sylvesters:",p,case_roles,case_prod)

    if '--physical-ten-both-six-dependent-square' in __import__('sys').argv[1:]:
        check_both_six_dependent_square()


if '--physical-ten-cubic-grid-retap' in __import__('sys').argv[1:]:
    def check_cubic_grid_retap():
        import contextlib
        import io
        from itertools import combinations

        shared = globals().get('aux')
        if shared is None:
            with contextlib.redirect_stdout(io.StringIO()):
                shared = run_path(str(Path(__file__).with_name('dirk14-external-clock-replay.py')))
        p = 100279
        S = [26138,39768,49844,50436,60512,74142]
        inv,hull,ev,card,J,det,*_ = shared["helpers"](p,S)
        Q = hull([0,*S])
        g = {x:J(Q,x) for x in S}
        w = {(x,z):J(card([0,*S],z),x) for x in S for z in S}
        core = prod(g.values())*prod(w.values())%p
        assert core
        counts=[0,0]
        products=[[1],[1]*7]
        def rec(k,values):
            assert all(v%p for v in values)
            counts[k]+=1
            products[k]=[u*v%p for u,v in zip(products[k],values)]
        for a in S:
            for t,u in combinations([x for x in S if x!=a],2):
                B=[x for x in S if x not in (a,t,u)]
                C={x:inv(prod(x-z for z in B if z!=x)) for x in B}
                for b in (t,u):
                    K={x:(g[a]*w[b,x]*inv(g[b]*w[a,x])-1)%p for x in B}
                    rec(0,[det([[K[x],(x-a)*K[x],1] for x in B])])
                for b in B:
                    c,d=[x for x in B if x!=b]
                    E={x:(w[b,x]*inv(g[b])-w[a,x]*inv(g[a]))%p for x in S}
                    K={x:E[x]*inv(w[a,x])%p for x in (c,d)}
                    a1=(K[c]*(c-a)-K[d]*(d-a))%p
                    assert a1
                    m=(K[d]-K[c])*inv(a1)%p
                    M={x:(1+m*(x-a))%p for x in B}
                    scale=K[c]*M[c]%p
                    assert scale and all(M.values())
                    q={x:-w[a,x]*inv(M[x])%p for x in B}
                    q[t]=-E[t]*inv(scale)%p
                    q[u]=-E[u]*inv(scale)%p
                    # The omitted old-a/current source column gives
                    # w[a,x]/q[x]=-M(x), affine, so its cofactor is zero.
                    r=sum(C[x]*inv(q[x])*sum(w[z,x]*q[z] for z in q)
                          for x in B)%p
                    rec(1,[a1,scale,*[M[x] for x in B],r,q[t]*q[u]])
        assert counts==[120,180]
        assert products==[[77163],[74065,23791,24242,17199,92261,65352,56350]]
        print("both-six cubic grid retap:",p,core,counts,products)

    check_cubic_grid_retap()


if '--physical-twelve-cubic-grid-closure' in __import__('sys').argv[1:]:
    def check_physical_twelve_cubic_grid_closure():
        import contextlib
        import io
        from itertools import combinations, permutations

        shared = globals().get('aux')
        if shared is None:
            with contextlib.redirect_stdout(io.StringIO()):
                shared = run_path(str(Path(__file__).with_name('dirk14-external-clock-replay.py')))
        p=100279
        S=[26138,39768,49844,50436,60512,74142]
        inv,hull,ev,card,J,det,*_=shared['helpers'](p,S)
        res=shared['binary_resultant']
        Pprime={x:prod(x-z for z in S if x!=z)%p for x in S}
        g={x:J(hull([0,*S]),x) for x in S}
        W={(x,z):J(card([0,*S],z),x) for x in S for z in S}
        core=prod(Pprime.values())*prod(g.values())*prod(W.values())%p
        assert core

        def replace(A,j,B):
            return [row[:j]+[x]+row[j+1:] for row,x in zip(A,B)]

        fits={n:[card(range(n),i) for i in range(n)] for n in (3,4)}
        def coefficients(values):
            return [sum(x*P[j] for x,P in zip(values,fits[len(values)]))%p
                    for j in range(len(values))]

        # If the physical-twelve fit has p(b)=0, all p,Xp,Jp are
        # genuine scalar sevenths on the entire 12-row crop.
        vanishing_count=0
        vanishing_products=[1,1]
        for a,b in permutations(S,2):
            X=[x for x in S if x not in (a,b)]
            for j,k in combinations(X,2):
                c,d=[x for x in X if x not in (j,k)]
                A=[[W[a,j],W[a,k]],[W[b,j],W[b,k]]]
                pivot=det(A)
                assert pivot

                def minors(U,V):
                    q={c:U,d:V}
                    rhs=[-U*W[x,c]-V*W[x,d] for x in (a,b)]
                    q.update({x:det(replace(A,i,rhs))*inv(pivot)%p
                              for i,x in enumerate((j,k))})
                    bank=[[q[x],x*q[x],sum(W[x,y]*q[y] for y in X)]
                          for x in (j,k,c,d)]
                    return det(bank[1:]),det(bank[:1]+bank[2:])

                forms=list(map(coefficients,zip(*(minors(1,V) for V in range(4)))))
                assert [f[-1] for f in forms]==list(minors(0,1))
                unit=res(*forms,det)
                assert unit,(a,b,j,k)
                vanishing_count+=1
                vanishing_products=[x*y%p for x,y in zip(vanishing_products,(pivot,unit))]

        counts=[0,0,0]
        products=[[1]*5 for _ in range(3)]
        for a in S:
            D=[x for x in S if x!=a]
            for t,u in combinations(D,2):
                B=[x for x in D if x not in (t,u)]
                for theta in B:
                    c,d=[x for x in B if x!=theta]
                    Z=[t,u,theta]
                    PZ={z:inv(prod(z-x for x in Z if x!=z)) for z in Z}
                    for b in (t,u,theta,c,d):
                        kind=(2 if b in (c,d) else int(b==theta))
                        E={x:(W[b,x]*inv(g[b])-W[a,x]*inv(g[a]))%p for x in S}
                        K={x:E[x]*inv(W[a,x])%p for x in (c,d)}
                        leader=(K[c]*(c-a)-K[d]*(d-a))%p
                        assert leader
                        m=(K[d]-K[c])*inv(leader)%p
                        M={x:(1+m*(x-a))%p for x in B}
                        assert all(M.values())
                        v={x:(x-a)*(x-t)*(x-u)*M[x]*inv(W[a,x]*Pprime[x])%p
                           if x in B else 0 for x in S}
                        jv={z:(sum(W[z,x]*v[x] for x in S)-
                               (b-theta)*v[theta]*int(z==theta))*PZ[z]%p for z in Z}
                        rows={x:[W[a,x],W[b,x],E[x]*(x-b)] for x in D}
                        A=list(map(list,zip(*(rows[x] for x in Z))))
                        pivot=det(A)
                        assert pivot
                        others=[x for x in Z if x!=b]

                        def tests(U,V):
                            q={c:U,d:V}
                            rhs=[-U*x-V*y for x,y in zip(rows[c],rows[d])]
                            q.update({x:det(replace(A,i,rhs))*inv(pivot)%p
                                      for i,x in enumerate(Z)})
                            R=sum(jv[z]*prod(q[x] for x in Z if x!=z) for z in Z)%p
                            if kind==2:
                                H=sum(PZ[x]*sum(W[x,j]*q[j] for j in D)*
                                      prod(q[z] for z in Z if z!=x) for x in Z)%p
                            else:
                                x,y=others
                                H=((x-b)*q[x]*sum(W[y,j]*q[j] for j in D)-
                                   (y-b)*q[y]*sum(W[x,j]*q[j] for j in D))%p
                            return R,H

                        samples=list(zip(*(tests(1,V) for V in range(4 if kind==2 else 3))))
                        forms=[coefficients(samples[0][:3]),coefficients(samples[1])]
                        assert [f[-1] for f in forms]==list(tests(0,1))
                        unit=res(*forms,det)
                        assert unit,(a,t,u,theta,b)
                        counts[kind]+=1
                        units=[leader,pivot,unit,prod(M.values())%p,prod(jv.values())%p]
                        products[kind]=[x*y%p for x,y in zip(products[kind],units)]

        assert vanishing_count==180 and vanishing_products==[80182,95794]
        assert core==50968 and counts==[360,180,360]
        assert products==[[62088,88634,97472,24260,91754],
                          [74065,18516,67281,97824,85178],
                          [28414,82704,88520,54739,74580]]
        print("physical twelve, vanishing current scalar:",p,vanishing_count,vanishing_products)
        print("physical twelve, scalar kernel:",p,core,counts,products)

    check_physical_twelve_cubic_grid_closure()


def _dirk14_external_shared():
    import contextlib
    import io
    shared = globals().get('aux')
    if shared is None:
        with contextlib.redirect_stdout(io.StringIO()):
            shared = run_path(str(Path(__file__).with_name('dirk14-external-clock-replay.py')))
    return shared


def _physical_thirteen_clock_bank(p, S):
    shared=_dirk14_external_shared()
    inv,hull,ev,card,J,det,*_=shared["helpers"](p,S)
    Pprime={x:prod(x-y for y in S if y!=x)%p for x in S}
    bw={x:J(card([0,*S,1],x),1) for x in S}
    g={x:J(hull([0,*S]),x) for x in S}
    W={(x,y):J(card([0,*S],y),x) for x in S for y in S}
    core=prod(g.values())*prod(W.values())*prod(bw.values())*prod(Pprime.values())%p
    assert core
    return inv,hull,ev,card,J,det,shared["binary_resultant"],Pprime,bw,g,W,core


def _physical_thirteen_interpolator(p, card):
    cards={}
    def fit(V, X=None):
        X=tuple(range(len(V)) if X is None else X)
        if X not in cards:
            cards[X]=[card(X,x) for x in X]
        return [sum(v*r[i] for v,r in zip(V,cards[X]))%p for i in range(len(V))]
    return fit


def _physical_thirteen_reverse_bank(p, inv, hull, ev, card, J, Pprime, bw, D, Z, b, raw):
    strict=[0,*[1-x for x in D if x!=b]]
    H=hull(strict)
    seed=[0,*[1-x for x in D]]
    JR={(x,y):J(card(seed,1-y),1-x) for x in D for y in Z}
    F={x:prod(x-y for y in raw)*inv(Pprime[x]*bw[x])%p for x in Z}
    f1={x:-J(H,1-x)%p for x in D}
    return strict,H,ev(H,1-b),f1,JR,F


if '--physical-thirteen-two-triples' in __import__('sys').argv[1:]:
    def check_physical_thirteen_two_triples():
        from itertools import combinations

        p=100279
        S=[26138,39768,49844,50436,60512,74142]
        inv,hull,ev,card,J,det,resultant,Pprime,bw,g,W,core=_physical_thirteen_clock_bank(p,S)
        fit=_physical_thirteen_interpolator(p,card)

        counts=[0,0]
        guards=[[1]*7 for _ in range(2)]
        earlier=[1,1]
        reverse=[[1]*4 for _ in range(2)]
        def record(values,new):
            return [v*x%p for v,x in zip(values,new)]

        for a in S:
            D=[x for x in S if x!=a]
            for t,u in combinations(D,2):
                B=[x for x in D if x not in (t,u)]
                for theta in B:
                    c,d=[x for x in B if x!=theta]
                    Z=[t,u,theta]
                    PZ={x:inv(prod(x-y for y in Z if y!=x)) for x in Z}
                    for b in Z:
                        kind=int(b==theta)
                        r,s=([t,u] if kind else [x for x in Z if x!=b])
                        if not kind and r==theta:
                            r,s=s,r
                        E={x:(W[b,x]*inv(g[b])-W[a,x]*inv(g[a]))%p for x in S}
                        K={x:E[x]*inv(W[a,x])%p for x in (c,d)}
                        leader=(K[c]*(c-a)-K[d]*(d-a))%p
                        assert leader
                        m=(K[d]-K[c])*inv(leader)%p
                        M={x:(1+m*(x-a))%p for x in B}
                        assert all(M.values())
                        D0=K[c]*M[c]%p
                        h=M[theta]*inv(W[a,theta]*Pprime[theta])%p
                        Ftheta=(theta-a)*(theta-t)*(theta-u)%p
                        f={x:(x-a)*(x-t)*(x-u)*M[x]*inv(W[a,x]*Pprime[x])%p for x in B}
                        Jf={x:sum(W[x,y]*f[y] for y in B)%p for x in Z}
                        prior,H,Hr,f1,JR,F=_physical_thirteen_reverse_bank(
                            p,inv,hull,ev,card,J,Pprime,bw,D,Z,b,(c,d))
                        jc,jd=[J(H,1-x) for x in (c,d)]
                        A={x:(J(card(prior,1-x),1-c)*inv(jc)-
                              J(card(prior,1-x),1-d)*inv(jd))%p for x in (r,s)}
                        qs=-A[r]*F[r]*inv(A[s])%p
                        Ps=F[s]*inv(qs)%p
                        Q={r:1,s:Ps}
                        G=(g[b]*(M[theta]*inv(g[a])+D0)*inv(Pprime[theta])-
                           W[b,theta]*h)%p
                        L={x:(E[x]*(x-b)-(a-b)*W[b,x]*inv(g[b]))%p for x in D}
                        pivot=det([[W[a,c],W[a,d]],[L[c],L[d]]])
                        assert pivot
                        guards[kind]=record(guards[kind],
                            [leader,prod(M.values()),jc,jd,A[r]*A[s],pivot,Jf[t]*Jf[u]])
                        assert all(guards[kind])

                        # Forward a-copy first, so the first square multiplier
                        # is exactly zero on the a-triple.
                        slope=-Jf[r]*inv(r-a)%p
                        if kind:
                            unit=(-Jf[s]-(s-a)*slope*Ps)%p
                        else:
                            Qb=-Jf[b]*inv(slope*(b-a))%p
                            ds=(Jf[theta]+Ps*slope*(theta-a))*inv(f[theta])%p
                            db=(b-theta-ds)%p
                            q={r:F[r],s:qs,b:F[b]*inv(Qb)%p}
                            j={x:sum(JR[x,y]*v for y,v in q.items())%p for x in (b,r,s,c)}
                            f1b=(f1[b]+db*Hr)%p
                            wc=j[c]*inv(f1[c])%p
                            unit=det([[q[r],r*q[r],j[r]-wc*f1[r]],
                                      [q[s],s*q[s],j[s]-wc*f1[s]],
                                      [q[b],b*q[b],j[b]-wc*f1b]])
                        assert unit,(a,t,u,theta,b,"a-first")
                        earlier[kind]=earlier[kind]*unit%p

                        # Theta first, then a. Use z=Pi_b/Pi_r and U=delta_b*z.
                        lra, lrb = [ev(card([t,u],x),a) for x in (t,u)]
                        lrh, lbh = [ev(card([t,u],x),theta) for x in (t,u)]
                        def coeffs(z,U):
                            q2={r:z*F[r],s:z*qs,b:F[b]}
                            j={x:sum(JR[x,y]*v for y,v in q2.items())%p
                               for x in (b,r,s,c)}
                            R=det([[F[r],r*F[r],f1[c]*j[r]-j[c]*f1[r]],
                                   [qs,s*qs,f1[c]*j[s]-j[c]*f1[s]],
                                   [F[b],b*F[b],z*f1[c]*j[b]-j[c]*(z*f1[b]+U*Hr)]])
                            p0={b:-z,r:-1,s:-Ps}
                            rhs1=-sum(W[a,x]*q for x,q in p0.items())%p
                            rhs2=((a-b)*U*inv(g[b])-sum(L[x]*q for x,q in p0.items()))%p
                            p0[c]=(rhs1*L[d]-W[a,d]*rhs2)*inv(pivot)%p
                            p0[d]=(W[a,c]*rhs2-rhs1*L[c])*inv(pivot)%p
                            jp={x:sum(W[x,y]*v for y,v in p0.items())%p for x in Z}
                            Q0=sum(PZ[x]*jp[x]*prod(p0[y] for y in Z if y!=x) for x in Z)%p
                            A0=-Jf[t]*lra*(1 if t==b else z*inv(Q[t]))
                            A0-=Jf[u]*lrb*(1 if u==b else z*inv(Q[u]))
                            I=-Jf[t]*lrh*(1 if t==b else z*inv(Q[t]))
                            I-=Jf[u]*lbh*(1 if u==b else z*inv(Q[u]))
                            U0=-U-jp[b]
                            if kind:
                                Is=-Jf[t]*lrh*inv(Q[t])-Jf[u]*lbh*inv(Q[u])
                                ds=(Jf[theta]+z*Is)*inv(f[theta])%p
                                C=(-G*(U+z*ds)-h*U*ds-U0*A0*inv(Ftheta))%p
                            else:
                                zds=(z*Jf[theta]+Ps*I)*inv(f[theta])%p
                                C=(G*((b-theta)*z-U-zds)-U0*A0*inv(Ftheta))%p
                            return R,Q0,C

                        M1=[];M2=[]
                        for z in range(4):
                            r0,q0,c0=coeffs(z,0)
                            r1,q1,c1=[(x-y)%p for x,y in zip(coeffs(z,1),(r0,q0,c0))]
                            assert coeffs(z,2)==tuple((x+2*y)%p for x,y in
                                                     zip((r0,q0,c0),(r1,q1,c1)))
                            M1.append((r0*q1-q0*r1)%p)
                            M2.append((r0*c1-c0*r1)%p)
                        P,T=fit(M1),fit(M2)
                        r0,q0,c0=coeffs(7,0)
                        r1,q1,c1=[(x-y)%p for x,y in zip(coeffs(7,1),(r0,q0,c0))]
                        assert (ev(P,7),ev(T,7))==((r0*q1-q0*r1)%p,(r0*c1-c0*r1)%p)
                        unit=resultant(P,T,det)
                        assert P[-1] and T[-1] and unit,(a,t,u,theta,b,"a-last")
                        reverse[kind]=record(reverse[kind],[pivot,P[-1],T[-1],unit])
                        counts[kind]+=1
        assert core==3034 and counts==[360,180]
        assert guards==[[62088,24260,30354,983,15320,20073,6497],
                        [74065,97824,10684,39295,32480,26322,38554]]
        assert earlier==[26509,29978]
        assert reverse==[[20073,40980,28352,74628],[26322,46684,2476,15161]]
        print("physical thirteen two triples, shared guards:",p,core,counts,guards)
        print("physical thirteen two triples, a-copy first:",p,counts,earlier)
        print("physical thirteen two triples, a-copy last:",p,counts,reverse)

    check_physical_thirteen_two_triples()


if '--physical-thirteen-one-triple-at-a' in __import__('sys').argv[1:]:
    def check_physical_thirteen_one_triple():
        from itertools import combinations

        p = 100931
        S = [19534, 20887, 49996, 50936, 80045, 81398]
        iv,hull,ev,card,J,det,res,Pprime,bw,g,W,core=_physical_thirteen_clock_bank(p,S)
        fit=_physical_thirteen_interpolator(p,card)
        def remove_root(F,r):
            Q = [0]*(len(F)-1)
            for i in range(len(Q)-1,-1,-1):
                Q[i] = (F[i+1]+(r*Q[i+1] if i+1<len(Q) else 0))%p
            assert (F[0]+r*Q[0])%p == 0
            return Q
        def record(A,B):
            assert all(B)
            return [x*y%p for x,y in zip(A,B)]

        counts, shared_units = 0, [1]*3
        earlier, later, exceptional = [1]*4, [1]*3, [1]*3
        for a in S:
            D = [x for x in S if x!=a]
            for t,u in combinations(D,2):
                B = [x for x in D if x not in (t,u)]
                for theta,b,c in permutations(B):
                    Z = [t,u,theta]
                    zcard = {x:iv(prod(x-y for y in Z if y!=x)) for x in Z}
                    E = {x:(W[b,x]*iv(g[b])-W[a,x]*iv(g[a]))%p for x in D}
                    K = {x:E[x]*iv(W[a,x])%p for x in D}
                    Ft = (theta-a)*(theta-t)*(theta-u)%p
                    I = [x for x in S if x!=c]
                    Iprime = {x:prod(x-y for y in I if y!=x)%p for x in (b,theta)}
                    S0 = Iprime[b]*iv(Iprime[theta]*W[a,b]*Pprime[b])%p
                    _,_,Hb,f1,JR,F = _physical_thirteen_reverse_bank(
                        p,iv,hull,ev,card,J,Pprime,bw,D,Z,b,(b,c))
                    inv_pivot = iv(W[a,c]*K[c]*(c-b))
                    inv_b = iv(W[a,b])
                    shared_units = record(shared_units,[f1[c],Hb,K[c]])

                    def interp(m):
                        M = {x:(1+m*(x-a))%p for x in D}
                        Db = K[c]*M[c]%p
                        Mb = M[b]
                        B0 = ((W[b,b]-g[b]*W[a,b]*iv(g[a]))*Mb-g[b]*W[a,b]*Db)%p
                        G = (g[b]*(M[theta]*iv(g[a])+Db)*iv(Pprime[theta])-
                             W[b,theta]*M[theta]*iv(W[a,theta]*Pprime[theta]))%p
                        f = {x:(x-a)*(x-t)*(x-u)*M[x]*iv(W[a,x]*Pprime[x])%p for x in D}
                        j = {x:sum(W[x,y]*f[y] for y in B)%p for x in Z}
                        alpha = [(Mb*f1[c]*JR[b,x]-(Mb*f1[b]+B0*Hb)*JR[c,x])*F[x]%p
                                 for x in Z]
                        pc = {x:-inv_pivot*W[a,x]*((x-a)*K[x]*Mb-(b-a)*Db)%p for x in Z}
                        return Mb,B0,G,f,j,alpha,pc

                    def reverse(q):
                        j = {x:sum(JR[x,y]*q[y] for y in Z)%p for x in D}
                        test = det([[q[x],x*q[x],f1[c]*j[x]-f1[x]*j[c]] for x in Z])
                        return j,test

                    def a_first(m):
                        Mb,B0,G,f,j,_,_ = interp(m)
                        Nt = (((b-theta)*Mb-B0)*G-S0*B0*B0)%p
                        L = (j[theta]*Mb*G-f[theta]*Nt)%p
                        q = {t:F[t]*(t-a)*j[u]*L%p,
                             u:F[u]*(u-a)*j[t]*L%p,
                             theta:F[theta]*(theta-a)*Mb*G*j[t]*j[u]%p}
                        Jq,test = reverse(q)
                        R = (Mb*f1[c]*Jq[b]-(Mb*f1[b]+B0*Hb)*Jq[c])%p
                        return R,test

                    P = fit([a_first(m)[0] for m in range(6)])
                    T = fit([a_first(m)[1] for m in range(13)])
                    assert (ev(P,27),ev(T,27))==a_first(27)
                    j0,j1 = [interp(m)[4] for m in (0,1)]
                    earlier = record(earlier,[det([[j0[x],j1[x]-j0[x]] for x in (t,u)]),
                                              P[-1],T[-1],res(P,T,det)])

                    def tests(data,R):
                        Mb,B0,G,f,j,_,pc = data
                        Rt,Ru,Rh = [R[x] for x in Z]
                        P = {x:-prod(R[y] for y in Z if y!=x)%p for x in Z}
                        P[c] = sum(pc[x]*P[x] for x in Z)%p
                        P[b] = -inv_b*sum(W[a,x]*P[x] for x in (*Z,c))%p
                        JP = {x:sum(W[x,y]*P[y] for y in D)%p for x in D}
                        Q = sum(R[x]*JP[x]*zcard[x] for x in Z)%p
                        Dc = reverse({x:F[x]*R[x]%p for x in Z})[1]
                        la,lh = [(j[t]*Rt*(u-x)+j[u]*Ru*(x-t))*iv(t-u)%p for x in (a,theta)]
                        U0 = (B0*P[b]-Mb*JP[b])%p
                        C = (G*Rt*Ru*(f[theta]*Rh*((b-theta)*Mb-B0)-
                                       Mb*(j[theta]*Rh+lh))-
                             U0*la*f[theta]*iv(Ft)-S0*B0*B0*f[theta]*Rt*Ru*Rh)%p
                        return Dc,Q,C

                    a0,a1 = [interp(m)[5] for m in (0,1)]
                    al = [(v,(w-v)%p) for v,w in zip(a0,a1)]
                    roots = [-v*iv(w)%p for v,w in al]
                    assert len(set(roots))==3
                    for i,m in enumerate(roots):
                        data = interp(m)
                        alpha = data[5]
                        j,k = [x for x in range(3) if x!=i]
                        assert alpha[i]==0 and alpha[j] and alpha[k]
                        def simple(s):
                            R = {Z[i]:s,Z[j]:alpha[k],Z[k]:-alpha[j]}
                            return tests(data,R)[:2]
                        polys = [fit(v) for v in zip(*(simple(s) for s in range(3)))]
                        assert tuple(ev(v,17) for v in polys)==simple(17)
                        unit = res(*polys,det)
                        exceptional[i] = record([exceptional[i]],[unit])[0]

                    def univariate_test(m):
                        data = interp(m)
                        At,Au,Ah = data[5]
                        ia = iv(Ah)
                        def binary(s,v):
                            out = tests(data,{t:Ah*s,u:Ah*v,theta:-At*s-Au*v})
                            return out[0]*ia%p,out[1]*ia%p,out[2]*ia*ia%p
                        A,Q,C = [fit(v) for v in zip(*(binary(1,s) for s in range(4)))]
                        assert (A[-1],Q[-1],C[-1])==binary(0,1)
                        return res(A,Q,det),res(A,C,det)

                    ms = [m for m in range(24) if m!=roots[2]]
                    samples = list(zip(*(univariate_test(m) for m in ms[:22])))
                    A = fit(samples[0][:16],ms[:16])
                    H = fit(samples[1],ms[:22])
                    assert (ev(A,ms[22]),ev(H,ms[22]))==univariate_test(ms[22])
                    assert A[-1] and H[-1]
                    for r in [*roots,roots[2]]:
                        A,H = remove_root(A,r),remove_root(H,r)
                    later = record(later,[A[-1],H[-1],res(A,H,det)])
                    counts += 1
        assert core==80284 and counts==360 and shared_units==[12592,55786,43192]
        assert earlier==[91649,59529,2829,58583] and later==[62187,6815,1047]
        assert exceptional==[44043,19010,16643]
        print("physical thirteen, one triple guards:",p,core,counts,shared_units)
        print("physical thirteen, one triple a-first:",p,counts,earlier)
        print("physical thirteen, one triple a-last:",p,counts,later)
        print("physical thirteen, one triple coordinate roots:",p,[counts]*3,exceptional)

    check_physical_thirteen_one_triple()

if '--physical-ten-second-proper-fifteen' in __import__('sys').argv[1:]:
    def check_physical_ten_second_proper_fifteen():
        from itertools import combinations, product

        p=100931
        S=[(1-x)%p for x in [19534,20887,49996,50936,80045,81398]]
        shared=_dirk14_external_shared()
        iv,hull,ev,card,J,det,*_=shared["helpers"](p,S)
        inv=iv
        res=shared["binary_resultant"]
        fit=_physical_thirteen_interpolator(p,card)
        actual_four,_,_=_shared_actual_four(p,S,iv,ev,card)

        def times(P,x):
            return [((P[i-1] if i else 0)-x*(P[i] if i<len(P) else 0))%p
                    for i in range(len(P)+1)]

        def J2(P,x):
            return sum(v*pow(x,i+2,p)*iv((i+1)*(i+2)) for i,v in enumerate(P))%p

        def record(A,B):
            assert all(B)
            return [x*y%p for x,y in zip(A,B)]

        # Exact ties and two distinct raws before the third seed.
        tie=[1,1,1]
        for u,v in permutations(S,2):
            q=hull([0,u,v])
            tie=record(tie,[(2*v-u)%p,J(q,u)*J(q,v)%p,1])
        for U in combinations(S,3):
            q=hull([0,*U])
            tie=record(tie,[1,1,prod(J(q,x) for x in U)%p])
        assert tie==[83775,8643,80917]

        guard2=[1]*4
        after2=[]
        for u,v,w,tau in permutations(S,4):
            def le(Y):
                return (3*u*iv(2)+(u+v-3*u*iv(2))*(Y-u)*iv(tau-u))%p
            p3=hull([0,u,v])
            jv=J(p3,v)
            cv=(le(v)-u-v)%p
            dv=-jv*iv(cv)%p
            du=u**3*iv(6)%p
            lv=((u+v)*le(v)-u*v-J([0]+p3,v)*iv(dv))%p
            shape=[(u,9*u*u*iv(5)%p),(v,lv),(tau,(u*u+u*v+v*v)%p)]
            l4w=sum(x*ev(card([u,v,tau],y),w) for y,x in shape)%p
            jw=J(hull([0,u,v,w]),w)
            cw=(l4w-(u+v+w)*le(w)+u*v+u*w+v*w)%p
            dw=-jw*iv(cw)%p
            guard2=record(guard2,[jv,cv,jw,cw])
            U=[u,v,w]
            d=dict(zip(U,[du,dv,dw]))
            last=sum(ev(card(U,x),tau)*iv(d[x])*
                     sum(J(times(card([0,*U],y),tau),x)*d[y] for y in U)
                     for x in U)%p
            assert last
            after2.append(last)

        after3=[];guard3=[1]*2
        for tau in S:
            for U in combinations([x for x in S if x!=tau],3):
                H=hull([0,*U])
                h={x:J(H,x) for x in U}
                C={x:ev(card(U,x),tau) for x in U}
                weights={x:iv(prod(x-y for y in U if x!=y)) for x in U}
                J1={(x,y):J(card([0,*U],y),x) for x in U for y in U}
                J_2={(x,y):J2(card([0,*U],y),x) for x in U for y in U}
                guard3=record(guard3,[prod(h.values())%p,prod(C.values())%p])
                u,v,w=U
                def form(s,t):
                    r={u:s,v:t,w:-(C[u]*h[u]*s+C[v]*h[v]*t)*iv(C[w]*h[w])%p}
                    def val(M,L):
                        return sum(L[x]*r[x]*M[x,y]*prod(r[z] for z in U if z!=y)
                                   for x in U for y in U)%p
                    return val(J1,weights),val(J_2,C)
                forms=[fit(V) for V in zip(*(form(1,i) for i in range(4)))]
                assert tuple(v[-1] for v in forms)==form(0,1)
                last=res(*forms,det)
                assert last
                after3.append(last)

        assert len(after2)==360 and len(after3)==60
        assert guard2==[80640,3770,53741,7037] and guard3==[99234,1]
        assert [prod(after2)%p,prod(after3)%p]==[40922,17557]
        print("reverse first raw, tied and two-seed guards:",p,tie)
        print("reverse first raw, after two proper seeds:",p,len(after2),guard2,prod(after2)%p)
        print("reverse first raw, after three proper seeds:",p,len(after3),guard3,prod(after3)%p)

        def coefficients(f):
            h=f[-1];a=f[0];z=f[1]
            return a,(z-h)*inv(2)%p,((z+h)*inv(2)-a)%p

        common=[1,1]
        counts=[0]*5
        products=[[1,1,1] for i in range(5)]
        for r,s,w,x in permutations(S,4):
            D=[r,s,w,x]
            start,end=actual_four(r,s,w,(x,))
            def vector(u,v):
                h={r:1,s:u,w:v}
                state=start(h)
                records={k:end(state,x,k) for k in (-1,0,1)}
                R=[records[k][0] for k in (0,1,-1)]
                E=[(records[k][1]-x*records[k][0])%p for k in (0,1,-1)]
                R0,R1,R2=coefficients(R)
                K,L,Z=coefficients(E)
                assert not Z
                return state[-1],R0,R1,R2,K,L

            def f_v(u):
                return (vector(u,1)[0]-vector(u,-1)[0])*inv(2)%p
            l0=f_v(0)
            l2=((f_v(-1)+f_v(1))*inv(2)-l0)%p
            common=record(common,[l0,l2])
            F4=hull([0,*D])
            C={y:card([0,*D],y) for y in D}
            R={y:[((C[y][j-1] if j else 0)-C[y][-1]*F4[j])%p
                  for j in range(5)] for y in D}
            J0={(y,z):J(C[z],y) for y,z in product(D,repeat=2)}
            J1={(y,z):J(R[z],y) for y,z in product(D,repeat=2)}

            # A tied fourth seed gives a direct linear equation independent of h_x.
            T=[(J1[x,z]-x*J0[x,z])%p for z in D]
            assert T[-1]==0 and T[2]
            def tied_last(u):
                v=(-T[0]-T[1]*u)*inv(T[2])%p
                F,A0,A1,A2,K,L=vector(u,v)
                return F,(A2*K*K-A1*K*L+A0*L*L)%p
            F=fit([tied_last(u)[0] for u in range(4)])
            G=fit([tied_last(u)[1] for u in range(11)])
            assert (ev(F,23),ev(G,23))==tied_last(23)
            unit=res(F,G,det)
            products[4]=record(products[4],[T[2],F[-1],unit])
            counts[4]+=1

            tab={(u,v):vector(u,v) for u in [*range(19),23] for v in range(6)}
            for tau in [y for y in S if y!=x]:
                if tau not in (r,s,w):
                    kind=0
                    dG,dQ,RG,RQ,zG,zQ=4,5,14,18,2,3
                    Co={z:[ev(card([r,s,w],y),tau)*(J1[y,z]-tau*J0[y,z])%p
                           for y in (r,s,w)] for z in D}
                    def raw(u,v):
                        v0,v1,v2,v3=[sum(a*b for a,b in zip(Co[z],(u*v,v,u)))%p for z in D]
                        return (v0+u*v1+v*v2)%p,v3
                else:
                    kind=D.index(tau)+1
                    dG,dQ,RG,RQ,zG,zQ={1:(3,3,10,10,2,2),
                                        2:(3,3,9,9,1,1),
                                        3:(2,2,9,9,1,1)}[kind]
                    T=[(J1[tau,z]-tau*J0[tau,z])%p for z in D]
                    assert not T[kind-1]
                    def raw(u,v):
                        return (T[0]+T[1]*u+T[2]*v)%p,T[3]

                def fins(u):
                    fo,go,qo=[],[],[]
                    for v in range(max(dG,dQ)+1):
                        F,A0,A1,A2,K,L=tab[u,v]
                        T0,T1=raw(u,v)
                        fo.append(F);go.append((K*T1-L*T0)%p)
                        qo.append((A0*T1*T1-A1*T0*T1+A2*T0*T0)%p)
                    F,G,Q=fit(fo[:3]),fit(go[:dG+1]),fit(qo)
                    return res(F,G,det),res(F,Q,det)

                vals=list(zip(*(fins(u) for u in range(max(RG,RQ)+1))))
                G,Q=fit(vals[0][:RG+1]),fit(vals[1][:RQ+1])
                assert (ev(G,23),ev(Q,23))==fins(23)
                assert not any(G[:zG]) and not any(Q[:zQ])
                G,Q=G[zG:],Q[zQ:]
                unit=res(G,Q,det)
                products[kind]=record(products[kind],[G[-1],Q[-1],unit])
                counts[kind]+=1

        assert common==[28433,28433] and counts==[720,360,360,360,360]
        assert products==[[39165,35317,92092],[31162,64075,743],[3815,97184,743],
                          [73899,33925,23979],[73741,82399,24851]]
        print("reverse first raw, fifth-seed simple-root guards:",p,common)
        print("reverse first raw, fifth-seed closure:",p,counts,products)

    check_physical_ten_second_proper_fifteen()


if {'--physical-ten-both-six-closure',
    '--physical-eleven-reverse-five-fifteen',
    '--six-proper-reverse-five-ingress',
    '--physical-eleven-four-varied-unequal',
    '--physical-eleven-four-varied-uniform',
    '--physical-twelve-unique-global-active',
    '--physical-twelve-repeated-both-six-unequal',
    '--physical-twelve-reverse-five',
    '--physical-twelve-one-active-crossed-primitives',
    '--physical-thirteen-fourteen-one-active'} & set(__import__('sys').argv[1:]):
    def check_physical_fifteen_profiles(run_both,run_five,late_one_active_receipts):
        from itertools import combinations

        p=100931
        S=[(1-x)%p for x in [19534,20887,49996,50936,80045,81398]]
        shared=_dirk14_external_shared()
        inv,hull,ev,card,J,det,*_=shared["helpers"](p,S)
        res=shared["binary_resultant"]
        actual_four,_,_=_shared_actual_four(p,S,inv,ev,card)

        class B:
            def __init__(self,a):
                self.f={k:v%p for k,v in (a if isinstance(a,dict) else {(0,0,0):a}).items() if v%p}
            def __add__(a,b):
                b=b if isinstance(b,B) else B(b)
                return B({x:a.f.get(x,0)+b.f.get(x,0) for x in a.f.keys()|b.f.keys()})
            __radd__=__add__
            def __neg__(a):return B({x:-v for x,v in a.f.items()})
            def __sub__(a,b):return a+-b
            def __rsub__(a,b):return b+-a
            def __mul__(a,b):
                if isinstance(b,int):return B({x:v*b for x,v in a.f.items()})
                P={}
                for x,v in a.f.items():
                    for y,w in b.f.items():
                        z=tuple(i+j for i,j in zip(x,y));P[z]=P.get(z,0)+v*w
                return B(P)
            __rmul__=__mul__
            def __mod__(a,b):return a
            def deg(a):return tuple(max((t[i] for t in a.f),default=-1) for i in range(3))
            def H(a,j):return B({(u,v,0):b for (u,v,k),b in a.f.items() if k==j})
            def eval_U(a,U,m):
                R=[0]*(m+1)
                for (i,j,k),v in a.f.items():
                    assert not k
                    R[j]=(R[j]+U[i]*v)%p
                return R
        U=B({(1,0,0):1});V=B({(0,1,0):1});H=B({(0,0,1):1})


        def profile(r,s,w,x,y):
            start,end=actual_four(r,s,w,(x,))
            leading=start({r:1,s:U,w:V})
            F=leading[-1]
            R1,R2=end(leading,x,H)
            Lin=R2-x*R1
            A0,A1,A2=[R1.H(j) for j in range(3)]
            K,L=Lin.H(0),Lin.H(1)
            G=A2*K*K-A1*K*L+A0*L*L
            assert all(i and j and not k for i,j,k in G.f)
            G=B({(i-1,j-1,k):v for (i,j,k),v in G.f.items()})
            return F,G,K,L


        def trim(F):
            while F and not F[-1]:
                F.pop()
            return F

        def add(F,G):
            T=[0]*max(len(F),len(G))
            for i,x in enumerate(F):T[i]=x
            for i,x in enumerate(G):T[i]=(T[i]+x)%p
            return trim(T)
        def neg(F):return [(-x)%p for x in F]
        def mul(F,G):
            if not F or not G:return []
            T=[0]*(len(F)+len(G)-1)
            for i,x in enumerate(F):
                for j,y in enumerate(G):T[i+j]=(T[i+j]+x*y)%p
            return trim(T)
        def qr(F,G):
            F=trim(F[:]);Q=[0]*max(0,len(F)-len(G)+1)
            l=inv(G[-1])
            while len(F)>=len(G):
                i=len(F)-len(G);a=F[-1]*l%p
                Q[i]=a;F=trim(F[:i]+[(x-a*y)%p for x,y in zip(F[i:],G)])
            return trim(Q),F
        def mi(F,P):
            A,B=P[:],F[:];R,S=[],[1]
            while B:
                Q,T=qr(A,B);A,B=B,T
                R,S=S,add(R,neg(mul(Q,S)))
            assert len(A)==1
            return qr([x*inv(A[0])%p for x in R],P)[1]
        def ring(P):
            def red(P0):return qr(P0,P)[1]
            def times(x,y):return red(mul(x,y))
            def pw(x,n):
                u=[1]
                for _ in range(n):u=times(u,x)
                return u
            def meval(B,U,V,H):
                k=B.deg()
                up=[pw(U,j) for j in range(k[0]+1)]
                vp=[pw(V,j) for j in range(k[1]+1)]
                hp=[pw(H,j) for j in range(k[2]+1)]
                t=[]
                for (i,j,k),v in B.f.items():
                    t=add(t,times([v],times(up[i],times(vp[j],hp[k]))))
                return t
            return red,times,meval

        def norm(P,F):
            out=1
            P,F=P[:],F[:]
            while len(F)>1:
                d,e=len(P)-1,len(F)-1
                R=qr(P,F)[1]
                if not R:
                    return 0
                out=out*pow(F[-1],d-len(R)+1,p)*(-1 if d*e%2 else 1)%p
                P,F=F,R
            return out*pow(F[0],len(P)-1,p)%p if F else 0


        def record(A,B):
            assert all(B)
            return [x*y%p for x,y in zip(A,B)]


        interp=[card(range(17),u) for u in range(17)]
        def stage4(F,G):
            def sample(u):
                x=[pow(u,i,p) for i in range(6)]
                return res(F.eval_U(x,2),G.eval_U(x,5),det)
            values=[sample(u) for u in range(17)]
            R=[sum(v*c[i] for v,c in zip(values,interp))%p for i in range(17)]
            assert not any(R[:3]) and R[-1] and ev(R,23)==sample(23)
            lf=lower(F,2)
            assert len(lf)==2 and lf[0] and lf[1]
            u0=-lf[0]*inv(lf[1])%p
            P,rest=qr(R[3:],[-u0,1])
            assert not rest and len(P)==13
            return [v*inv(P[-1])%p for v in P],[F.f[0,1,0],F.f[2,1,0],
                    R[-1],lf[0],lf[1]]


        def lower(B,j):
            L=[0]*(B.deg()[0]+1)
            for (i,k,s),v in B.f.items():
                assert not s
                if k==j:L[i]=v
            return trim(L)


        fwd=[1-z for z in S]
        PW={z:prod(z-q for q in fwd if q!=z)%p for z in fwd}
        BW={z:J(card([0,*fwd,1],z),1) for z in fwd}
        WW={(x,y):J(card([0,*fwd],y),x) for x in fwd for y in fwd}
        clock=prod(PW.values())*prod(BW.values())*prod(WW.values())%p
        assert clock
        scalar_guards=[1]*5
        profile_units=[1]*8
        mask_units=[1,1];counts=[0,0]
        five_counts=[0]*3; five_norms=[1]*3; five_units=[1]*6
        run_four='--physical-eleven-four-varied-unequal' in __import__('sys').argv[1:]
        four_counts=[0]*3; four_norms=[1]*3
        run_ingress='--six-proper-reverse-five-ingress' in __import__('sys').argv[1:]
        cut_counts=[0,0]; cut_products=[1,1]; cut_guards=[1,1]
        run_uniform='--physical-eleven-four-varied-uniform' in __import__('sys').argv[1:]
        uniform_count=[0]; uniform_units=[1]*3
        run_twelve='--physical-twelve-unique-global-active' in __import__('sys').argv[1:]
        twelve_count=0; twelve_unit=1
        run_repeat_twelve='--physical-twelve-repeated-both-six-unequal' in __import__('sys').argv[1:]
        repeat_counts=[0]*4; repeat_units=[1]*4
        run_twelve_five='--physical-twelve-reverse-five' in __import__('sys').argv[1:]
        run_crossed='--physical-twelve-one-active-crossed-primitives' in __import__('sys').argv[1:]
        run_late_one_active='--physical-thirteen-fourteen-one-active' in __import__('sys').argv[1:]
        fourpair_count=[0,0]; fourpair_products=[1,1]
        if run_late_one_active:
            no_late_count=0
            no_late_products=[1,1]
            no_late_deflation=[1,1]
            no_late_G=hull([0,*fwd])
            no_late_ga={a:J(no_late_G,a) for a in fwd}
            assert prod(no_late_ga.values())%p==1301
        five_twelve_counts=[0,0]; five_twelve_units=[[1,1],[1,1]]
        five_twelve_lead=1

        def remove_monomial_profiles(P,X,h):
            r,s=X[:2]
            roots=[pow(s*inv(r)%p,m,p) for m in (1,2,3)]
            distinct=prod(roots)*prod(roots[j]-roots[i]
                           for j in range(3) for i in range(j))%p
            assert distinct
            for m,z in enumerate(roots,1):
                assert all(ev(g,z)==pow(i*inv(r)%p,m,p) for i,g in h.items())
                for _ in range(m):
                    P,rem=qr(P,[-z,1])
                    assert not rem,(X,roots)
            assert len(P)==7 and P[-1]==1
            return P,roots,distinct

        def repeated_twelve(X,a,P,h,ih,times,JL):
            aa=1-a
            P6,_,_=remove_monomial_profiles(P,X,h)
            ML={j:card([0,*X],j) for j in X}
            LL={i:ev(card(X[:4],i),aa) for i in X[:4]}
            KA=[]
            for j in X:
                z=1-j
                KA=add(KA,times(ih[j],[WW[a,z]*inv(BW[z]*PW[z])%p]))
            ct=WW[a,a]*inv(BW[a]*PW[a])%p
            sumq=lambda rows:__import__('functools').reduce(add,rows,[])
            scale=lambda h,n:times(h,[n%p])
            for R in combinations(S,2):
                Q=hull(R)
                m={j:scale(h[j],ev(Q,j)) for j in X}
                jp=sumq(scale(m[j],J(ML[j],aa)) for j in X)
                pp=sumq(scale(m[j],ev(ML[j],aa)) for j in X)
                cj=sumq(scale(times(ih[i],sumq(scale(m[j],JL[i,j])
                             for j in X)),LL[i]) for i in X[:4])
                case=int(aa not in R)
                nz=add(scale(jp,ev(Q,aa)),neg(times(pp,cj))) if case else pp
                zz=add(times(KA,jp),scale(cj,ct))
                for k,v in ((case,nz),(case+2,zz)):
                    u=norm(P6,qr(v,P6)[1])
                    assert u,(X,R,k)
                    repeat_counts[k]+=1
                    repeat_units[k]=repeat_units[k]*u%p

        def twocut_tables():
            # Labels here are reflected; JP is evaluated at the forward clock.
            table,guards={},[1]*4
            for omitted in S:
                D=[i for i in S if i!=omitted]
                BDP={i:BW[1-i]*prod(j-i for j in D if j!=i)%p for i in D}
                for T in combinations(D,3):
                    R=set(D)-set(T)
                    T0=[1-i for i in T]
                    base=[1-i for i in S if i not in T]
                    psi=[mul(hull([0,*T0]),card(base,j)) for j in base]
                    M=[[J(v,1-i) for v in psi] for i in T]
                    mdet=det(M)%p
                    assert mdet
                    MI=[[(-1)**(j+k)*det([[M[i][l] for l in range(3) if l!=j]
                                          for i in range(3) if i!=k])*inv(mdet)%p
                         for k in range(3)] for j in range(3)]
                    assert all(sum(M[i][l]*MI[l][j] for l in range(3))%p==(i==j)
                               for i in range(3) for j in range(3))
                    JP={x:[sum(J(psi[l],1-x)*MI[l][j] for l in range(3))*inv(BDP[i])%p
                           for j,i in enumerate(T)] for x in S}
                    JL={x:[J(card([0,*D],j),x)*prod(j-i for i in R)%p for j in T]
                        for x in S}
                    a,b=JP[omitted],JL[omitted]
                    cross=[[sum(BW[1-x]*JP[x][i]*JL[x][j] for x in S)%p
                            for j in range(3)] for i in range(3)]
                    guards=record(guards,[mdet,prod(BDP[i] for i in T)%p,
                                          prod(b)%p,prod(a)%p])
                    table[omitted,T]=(a,b,cross)
            return table,guards

        if run_crossed:
            twocut_table,twocut_clock=twocut_tables()
        twocut_count=[0]*4
        twocut_products=[1]*4

        def twocut_norms(X,omitted,P,h,ih,times):
            def scale(v,c):
                return trim([c*x%p for x in v])
            def sumvec(items):
                out=[]
                for v in items:out=add(out,v)
                return out
            y=X[-1]
            for T in combinations([i for i in S if i!=omitted],3):
                a,b,cross=twocut_table[omitted,T]
                for delta in (0,1):
                    last=y in T
                    role=2*delta+int(last)
                    if not last:
                        weights,values=(b,h) if delta else (a,ih)
                        target=sumvec(scale(values[i],k) for i,k in zip(T,weights))
                    else:
                        j=T.index(y)
                        # Recover the fifth cube projectively, never invert its unknown.
                        if not delta:
                            den=sumvec(scale(ih[T[i]],a[i]) for i in range(3) if i!=j)
                            projected=[times(den,h[T[i]]) if i!=j else [(-a[j])%p]
                                       for i in range(3)]
                        else:
                            num=sumvec(scale(h[T[i]],-b[i]) for i in range(3) if i!=j)
                            projected=[scale(h[T[i]],b[j]) if i!=j else num for i in range(3)]
                        target=sumvec(scale(times(times(projected[j],projected[(i+1)%3]),
                                                  projected[(i+2)%3]),cross[i][j])
                                      for i in range(3) for j in range(3))
                    unit=norm(P,qr(target,P)[1])
                    assert unit,(X,T,delta)
                    twocut_count[role]+=1
                    twocut_products[role]=twocut_products[role]*unit%p

        def reverse_five(X,a,P,h,ih,times,evalq,JL):
            nonlocal five_twelve_lead,no_late_count
            sc=lambda value,poly:trim([(value*z)%p for z in poly])
            sumq=lambda objs: __import__('functools').reduce(add,objs,[])
            sub=lambda f,g:add(f,neg(g))
            r,s,w,x,y=X
            c=r**3*inv(6)%p
            start,_=actual_four(r,s,w,(x,))
            _,_,_,_,Es,Fs,Zs,Ys,Fw,Yw,_=start({r:1,s:U,w:V})
            recover=lambda B:evalq(B,h[s],h[w],[])
            sw=times(ih[s],ih[w])
            Z={r:[r*inv(2)%p],s:times(recover(Zs),ih[s])}
            Y={r:[r*r*inv(2)%p],s:times(recover(Ys),ih[s]),w:times(recover(Yw),sw)}
            D3={r:[3*r*inv(2)%p],s:times(recover(Es),ih[s])}
            D4={r:[9*r*r*inv(5)%p],s:times(recover(Fs),ih[s]),w:times(recover(Fw),sw)}
            ca=lambda T,A,z:sumq(sc(ev(card(T,j),z),A[j]) for j in T)
            Ey,Dy,Zy,Yy=ca((r,s),D3,y),ca((r,s,w),D4,y),ca((r,s),Z,y),ca((r,s,w),Y,y)
            C4={i:card((0,r,s,w,x),i) for i in (r,s,w,x)}
            pred={i:sc(c,add([C4[i][2]],add(sc(C4[i][3],Ey),sc(C4[i][4],Dy)))) for i in C4}
            hv=sumq(sc(ev(C4[i],y),h[i]) for i in C4)
            hyv=sumq(sc(i*ev(C4[i],y),h[i]) for i in C4)
            # Both columns use the actual fifth diagonal and a free fifth cube.
            qcols=([neg(hv),[1]],[neg(hyv),[y]])
            bcols=[]
            for j,tr in enumerate((Zy,Yy)):
                bcols.append([neg(sumq(sc(i**j*J(C4[i],y),h[i]) for i in C4)),
                        sub(tr,sumq(sc(i**j,times(pred[i],h[i])) for i in C4))])
            def bprod(v,w):
                out=[[] for _ in range(len(v)+len(w)-1)]
                for i,a0 in enumerate(v):
                    for j,b0 in enumerate(w):out[i+j]=add(out[i+j],times(a0,b0))
                return out
            def bsub(v,w):
                return [sub(v[j] if j<len(v) else [],w[j] if j<len(w) else [])
                        for j in range(max(len(v),len(w)))]
            sy=bsub(bprod(qcols[0],bcols[1]),bprod(qcols[1],bcols[0]))
            def detq(M):
                z=[]
                for sigma in permutations(range(len(M))):
                    sgn=(-1)**sum(sigma[i]>sigma[j] for i in range(len(M)) for j in range(i+1,len(M)))
                    s0=[1]
                    for i,j in enumerate(sigma):s0=times(s0,M[i][j])
                    z=add(z,sc(sgn,s0))
                return z
            def resq(F,G):
                d,e=len(F)-1,len(G)-1
                if not e:return times(G[0],G[0])
                M=[[[] for _ in range(d+e)] for i in range(d+e)]
                for i in range(e):
                    for j,v in enumerate(F):M[i][i+j]=v
                for i in range(d):
                    for j,v in enumerate(G):M[i+e][i+j]=v
                return detq(M)
            if run_late_one_active:
                for omit in X:
                    Tr=[i for i in X if i!=omit]
                    Fwd=[1-i for i in Tr]
                    x0=1-omit
                    hh={i:([[],[1]] if i==y else [h[i]]) for i in Tr}
                    for b in Fwd:
                        Pg=hull([0,*[t for t in Fwd if t!=b]])
                        Pr=[Pg,[0]+Pg,[0,0]+Pg]
                        ratio={t:[BW[t]*(t-x0)*J(g,t)%p for g in Pr] for t in Fwd}
                        poly=[]
                        for i,j,k in combinations(Tr,3):
                            t,u,w0=1-i,1-j,1-k
                            co=(u-t)*(w0-t)*(w0-u)*det([ratio[t],ratio[u],ratio[w0]])
                            poly=bsub(poly,[sc(-co,q) for q in bprod(bprod(hh[i],hh[j]),hh[k])])
                        case=int(omit!=y)
                        assert not any(poly[case+1:])
                        residue=resq(sy,poly) if case else poly[0]
                        unit0=norm(P,residue)
                        assert unit0,(X,omit,b)
                        fourpair_count[case]+=1
                        fourpair_products[case]=fourpair_products[case]*unit0%p
                quotient,roots,distinct=remove_monomial_profiles(P,X,h)
                no_late_deflation[:]=record(no_late_deflation,
                                             [prod(ev(v2,t) for t in roots)%p,distinct])
                r0=1-a
                hh={i:([[],[1]] if i==y else [h[i]]) for i in X}
                ihh={i:([[1]] if i==y else [[],ih[i]]) for i in X}
                rcard={i:card([0,*X],i) for i in X}
                ev0={i:ev(rcard[i],r0) for i in X}
                cone=[]
                for i,j in combinations(X,2):
                    c=(j-i)*(rcard[i][5]*ev0[j]-rcard[j][5]*ev0[i])
                    cone=bsub(cone,[sc(-c,z0) for z0 in bprod(hh[i],hh[j])])
                cunit=norm(quotient,qr(resq(sy,cone),quotient)[1])
                assert cunit,X

                # Project the actual weighted eighth after the cone forces delta*p(a)=0.
                fcard={i:card([0,*fwd],1-i) for i in (*X,r0)}
                mat={(t,l):(J(fcard[l],1-t)-no_late_ga[1-t]*J(fcard[l],a)*inv(no_late_ga[a]))%p
                     for t in X for l in (*X,r0)}
                den={i:BW[1-i]*prod(j-i for j in X if j!=i)%p for i in X}
                assert all(den.values())
                E,F=[],[]
                for j in range(2):
                    e=[];f=[]
                    for t in X:
                        num=BW[1-t]*pow(1-t,j,p)%p
                        f=bsub(f,[sc(-num*mat[t,r0],q) for q in hh[t]])
                        for l in X:
                            e=bsub(e,[sc(-num*mat[t,l]*inv(den[l]),q)
                                      for q in bprod(hh[t],ihh[l])])
                    E.append(e+[[]]*(3-len(e)))
                    F.append(f+[[]]*(2-len(f)))
                d=bsub(bprod(E[0],F[1]),bprod(E[1],F[0]))
                dunit=norm(quotient,qr(resq(sy,d),quotient)[1])
                assert dunit,X
                no_late_count+=1
                no_late_products[:]=record(no_late_products,[cunit,dunit])
            if run_twelve_five or run_late_one_active:
                r0=1-a
                DL={i:card([0,*X],i) for i in X}
                JQ={(z,i):J(DL[i],z) for z in (*X,r0) for i in X}
                pp={i:ev(DL[i],r0) for i in X}
                hh={i:([[],[1]] if i==y else [h[i],[]]) for i in X}
                for R in combinations(X,2):
                    t,s0=R
                    case=int(y not in R)
                    Q={i:((i-t)*(i-s0))%p for i in X}
                    def fit(row):
                        return [sumq(sc(Q[i]*row[i],hh[i][j]) for i in X)
                                for j in range(2)]
                    T={z:[sc(BW[1-z]*inv(WW[a,1-z]),v)
                          for v in fit({i:JQ[z,i] for i in X})] for z in (*R,r0)}
                    row=lambda z:[sc(r0-z,v) for v in T[z]]
                    zz=bsub(bprod(bsub(T[t],T[r0]),row(s0)),
                            bprod(row(t),bsub(T[s0],T[r0])))
                    assert not any(zz[2*case+1:])
                    det0=norm(P,resq(sy,zz[:2*case+1]))
                    c0,c1=fit(pp)
                    if case:
                        assert len(c1)==1 and c1[0]
                        five_twelve_lead=five_twelve_lead*c1[0]%p
                        H=sc(-inv(c1[0]),c0)
                        F=[]
                        for v in reversed(sy):F=add(times(F,H),v)
                        det1=norm(P,F)
                    else:
                        assert not c1
                        det1=norm(P,c0)
                    assert det0 and det1,(X,R)
                    five_twelve_counts[case]+=1
                    five_twelve_units[0][case]=five_twelve_units[0][case]*det0%p
                    five_twelve_units[1][case]=five_twelve_units[1][case]*det1%p

            if run_ingress:
                omitted=1-a
                Drev={i:card([0,*X],i) for i in X}
                WQ={(z,i):J(Drev[i],z) for z in (*X,omitted) for i in X}
                dp={i:inv(prod(i-j for j in X if j!=i)) for i in X}
                def bscale(c,v):return [sc(c,b) for b in v]
                def badd(v,w):return bsub(v,bscale(-1,w))
                hh={i:([[],[1]] if i==y else [h[i],[]]) for i in X}
                bank=[]
                for j in range(3):
                    def fit(co):
                        return [sumq(sc(pow(i,j,p)*co[i],hh[i][k]) for i in X)
                                for k in range(2)]
                    J0={z:fit({i:WQ[z,i] for i in X}) for z in (*X,omitted)}
                    L=[[],[],[]]
                    for i in X:
                        T=J0[i] if i==y else [[]]+[times(v,ih[i]) for v in J0[i]]
                        L=badd(L,bscale(dp[i],T))
                    bank.append((L,J0,fit({i:ev(Drev[i],omitted) for i in X})))

                P6,roots,ds=remove_monomial_profiles(P,X,h)
                cut_guards[:]=record(cut_guards,[prod(ev(v2,t) for t in roots)%p,ds])
                for t in X:
                    A=[bsub(bank[j+1][1][t],bscale(t,bank[j][1][t])) for j in (0,1)]
                    B=[bsub(bank[j+1][0],bscale(t,bank[j][0])) for j in (0,1)]
                    G=bsub(bprod(A[0],B[1]),bprod(A[1],B[0]))
                    assert not any(G[4:])
                    d=norm(P6,qr(resq(sy,G[:4]),P6)[1])
                    assert d,(X,t)
                    cut_counts[0]+=1
                    cut_products[0]=cut_products[0]*d%p

                rows=[[b[0] for b in bank],[b[1][omitted] for b in bank],[b[2] for b in bank]]
                G=[[]]
                for I0 in permutations(range(3)):
                    sig=(-1)**sum(I0[i]>I0[j] for i in range(3) for j in range(i+1,3))
                    G=badd(G,bscale(sig,bprod(bprod(rows[0][I0[0]],rows[1][I0[1]]),rows[2][I0[2]])))
                assert not any(G[5:])
                d=norm(P6,qr(resq(sy,G[:5]),P6)[1])
                assert d,X
                cut_counts[1]+=1
                cut_products[1]=cut_products[1]*d%p

            if run_uniform:
                h5=sumq(sc(ev(card(X[:4],i),y),h[i]) for i in X[:4])
                assert not add(qcols[1][0],sc(y,h5))
                mark=add(bcols[1][0],times(h5,bcols[1][1]))
                Q,roots,distinct=remove_monomial_profiles(P,X,h)
                leads=prod(ev(v2,z) for z in roots)%p
                uniform_units[:]=record(uniform_units,[leads,distinct,norm(Q,qr(mark,Q)[1])])
                uniform_count[0]+=1
            if not run_five:
                return
            Xf=[1-z for z in X]
            hb={1-i:([[],[1]] if i==y else [h[i]]) for i in X}
            der=lambda T,z:prod(z-q for q in T if q!=z)%p
            factor=lambda m,z:1 if not m else z-a
            # L1 uses the strict silent pair; L2 masks the actual first two raws.
            for t,u0 in combinations(Xf,2):
                B0=[z for z in Xf if z not in (t,u0)]
                cf=[]
                for k in range(2):
                    jj={z:sum(WW[z,i]*factor(k,i)*inv(WW[a,i]*der(B0,i)) for i in B0)%p for z in (t,u0)}
                    cf.append(bsub([sc(BW[t]*jj[t]*der(Xf,t),q) for q in hb[t]],
                                   [sc(BW[u0]*jj[u0]*der(Xf,u0),q) for q in hb[u0]]))
                for l,m in combinations(B0,2):
                    lr,mr=1-l,1-m
                    qh=hull((lr,mr))
                    pm={}
                    for v in (l,m):
                        pm[v]=[sumq(sc(ev(qh,i)*JL[1-v,i],hb[1-i][j]) for i in X
                                      if j<len(hb[1-i])) for j in range(2)]
                    cm=[]
                    for k in range(2):
                        cm.append(bsub([sc(BW[l]*factor(k,l)*inv(WW[a,l]),q) for q in pm[l]],
                                       [sc(BW[m]*factor(k,m)*inv(WW[a,m]),q) for q in pm[m]]))
                    vv=bsub(bprod(cf[0],cm[1]),bprod(cf[1],cm[0]))
                    case=0 if 1-y in (l,m) else 1 if 1-y in B0 else 2
                    assert not any(vv[case+1:])
                    rr=norm(P,resq(sy,vv[:case+1]))
                    assert rr,(X,(t,u0),(l,m),case)
                    five_counts[case]+=1
                    five_norms[case]=five_norms[case]*rr%p

        def reverse_four_varied(X,a,P,h,times,JL):
            y=X[-1]
            Xf=[1-i for i in X]
            der=lambda T,z:prod(z-q for q in T if q!=z)%p

            def affine(row):
                constant,linear=[],0
                for z,f in row.items():
                    if z==1-y:linear=f%p
                    else:constant=add(constant,times([f%p],h[1-z]))
                return constant,linear

            for pair in combinations(Xf,2):
                l,m=pair
                U0=[z for z in Xf if z not in pair]
                jp=lambda z:sum(WW[z,b]*inv(WW[a,b]*der(pair,b)) for b in pair)%p
                Q=hull(pair)
                for theta in U0:
                    t,u0=[z for z in U0 if z!=theta]
                    a0,a1=affine({t:BW[t]*jp(t)*der(Xf,t),
                                  u0:-BW[u0]*jp(u0)*der(Xf,u0)})
                    k0,k1=[BW[b]*(b-theta)*inv(WW[a,b])%p for b in pair]
                    b0,b1=affine({z:ev(Q,z)*(k0*JL[1-l,1-z]-k1*JL[1-m,1-z])
                                  for z in U0})
                    case=0 if (1-y in pair) else 1 if 1-y==theta else 2
                    unit=(norm(P,add(times(a0,[b1]),neg(times(b0,[a1])))) if case
                          else norm(P,a0) or norm(P,b0))
                    assert unit,(X,pair,theta,case)
                    four_counts[case]+=1
                    four_norms[case]=four_norms[case]*unit%p

        for X in permutations(S,5):
            r,s,w,x,y=X
            aa,=set(S)-set(X)
            a=1-aa
            F,G,K,L=profile(*X)
            P,gate=stage4(F,G)
            scalar_guards=record(scalar_guards,gate)
            red,times,evalq=ring(P)
            u=[0,1]
            v2=red(lower(F,2))
            iv2=mi(v2,P)
            F0,F1=[times(lower(F,j),iv2) for j in (0,1)]
            # Pseudo-remainder of G over the finite profile algebra modulo monic F.
            vr0,vr1=[],[]
            for j in reversed(range(6)):
                vr0,vr1=add(lower(G,j),neg(times(vr1,F0))),add(vr0,neg(times(vr1,F1)))
            vq=times(neg(vr0),mi(vr1,P))
            assert not evalq(F,u,vq,[])
            lv=evalq(L,u,vq,[])
            wq=times(neg(evalq(K,u,vq,[])),mi(lv,P))
            h={r:[1],s:u,w:vq,x:wq}
            ih={z:mi(h[z],P) for z in X[:4]}

            JL={(i,j):J(card([0,*X],j),i) for i in X for j in X}
            if (run_ingress or run_five or run_four or run_uniform or run_twelve_five
                    or run_crossed or run_late_one_active):
                five_units=record(five_units,[norm(P,z) for z in (v2,vr1,lv,h[s],h[w],h[x])])
            if run_ingress or run_five or run_uniform or run_twelve_five or run_late_one_active:
                reverse_five(X,a,P,h,ih,times,evalq,JL)
            if run_four:
                reverse_four_varied(X,a,P,h,times,JL)
            if run_crossed:
                twocut_norms(X,aa,P,h,ih,times)
            if not (run_both or run_twelve or run_repeat_twelve):
                continue
            PQ={z:inv(prod(z-q for q in X if z!=q)) for z in X}
            jv={}
            for i in X:
                v=[]
                for j in X[:4]:
                    v=add(v,times(h[j],[JL[i,j]*(j-y)*PQ[i]%p]))
                jv[i]=v
            ey=[]
            for i in X[:4]:
                ey=add(ey,times(jv[i],ih[i]))
            h[y]=times(neg(jv[y]),mi(ey,P))
            ih[y]=mi(h[y],P)
            profile_units=record(profile_units,[norm(P,v) for v in
                                             (v2,vr1,lv,ey,h[s],h[w],h[x],h[y])])

            if run_repeat_twelve:
                repeated_twelve(X,a,P,h,ih,times,JL)

            if run_twelve:
                # Both actual raw reads are at the omitted seed-clock aa.
                # Their pure sixth forces a root of the weighted cubic ratio there.
                marked=[]
                for i in X[:4]:
                    row=[]
                    for j in X:
                        row=add(row,times(h[j],[JL[i,j]*(j-aa)%p]))
                    marked=add(marked,times(times(row,ih[i]),[ev(card(X[:4],i),aa)]))
                unit=norm(P,marked)
                assert unit,X
                twelve_count+=1
                twelve_unit=twelve_unit*unit%p
            if not run_both:
                continue

            # Common scaling makes the late a inverse cube equal to one.
            ca=[]
            for z in X:
                x0=1-z
                s0=-PW[a]*WW[a,x0]*inv(PW[x0]*BW[x0])%p
                ca=add(ca,times([s0],ih[z]))
            ls={aa:([1],[])}
            for z in X:
                x0=1-z
                l0=times(times(ca,h[z]),[BW[x0]*inv(WW[a,x0])%p])
                ls[z]=(l0,times(l0,[(x0-a)%p]))

            bank={}
            for d in (2,3):
                geometric=X[:d+2]
                for tau in S:
                    for j in X:
                        v=[]
                        for i in geometric:
                            v=add(v,times(ih[i],[ev(card(geometric,i),tau)*JL[i,j]%p]))
                        bank[d,tau,j]=times(h[j],v)
            def masked(R,tau):
                Q=hull(R);v=[]
                for j in X:
                    v=add(v,times(bank[len(R),tau,j],[ev(Q,j)]))
                return v

            first_pair={}
            for R in combinations(S,2):
                tau,sig=R
                f,g=[masked(R,t) for t in R]
                first_pair[R]=[add(times(f,a),neg(times(g,b))) for a,b in zip(ls[tau],ls[sig])]
            for R in combinations(S,3):
                j0,j1=[],[]
                for t in R:
                    w=times(masked(R,t),[inv(prod(t-z for z in R if t!=z))])
                    a0,a1=ls[t]
                    j0=add(j0,times(w,a0))
                    j1=add(j1,times(w,a1))
                for Q in combinations(R,2):
                    k0,k1=first_pair[Q]
                    unit=norm(P,add(times(k0,j1),neg(times(k1,j0))))
                    assert unit,(X,R,Q)
                    i=int(aa in R)
                    counts[i]+=1
                    mask_units[i]=mask_units[i]*unit%p

        assert clock==57393 and scalar_guards==[79110,79110,38942,79110,79110]
        if run_both:
            assert clock==57393 and counts==[21600,21600]
            assert profile_units==[4609,20377,33433,39154,1,1,99990,65470]
            assert mask_units==[27871,93447]
            print("physical fifteen, monic profile split and scalar guards:",p,clock,720,scalar_guards)
            print("physical fifteen, actual profile denominators:",p,720,profile_units)
            print("physical fifteen, two actual raw masks:",p,counts,mask_units)

        if run_repeat_twelve:
            assert profile_units==[4609,20377,33433,39154,1,1,99990,65470]
            assert repeat_counts==[3600,7200,3600,7200]
            assert repeat_units==[17216,70690,80096,71384]
            print("physical twelve distinct two raws, inherited both-six guards:",p,720,scalar_guards,profile_units)
            print("physical twelve distinct two raws, separate nonzero/zero diagonals:",p,repeat_counts,repeat_units)

        if run_twelve:
            assert twelve_count==720 and twelve_unit==67527
            assert profile_units==[4609,20377,33433,39154,1,1,99990,65470]
            print("physical twelve unique current, inherited both-six profile:",p,twelve_count,scalar_guards,profile_units)
            print("physical twelve unique current, same-clock pure sixth:",p,twelve_count,twelve_unit)

        if run_twelve_five or run_late_one_active:
            assert five_units==[4609,20377,33433,1,1,99990]
            assert five_twelve_counts==[2880,4320]
            assert five_twelve_units==[[21140,56988],[35397,37592]]
            assert five_twelve_lead==50106
        if run_late_one_active:
            assert fourpair_count==[2880,11520] and fourpair_products==[50855,35435]
            late_one_active_receipts[13]=(p,fourpair_count,fourpair_products)
            assert no_late_count==720 and no_late_products==[32423,65374]
            assert no_late_deflation==[13439,37925]
            late_one_active_receipts[14]=(p,scalar_guards,five_units,
                                          no_late_deflation,no_late_count,no_late_products)
        if run_twelve_five:
            print("physical twelve reverse-five inherited:",p,720,scalar_guards,five_units)
            print("physical twelve reverse-five diagonals:",p,five_twelve_counts,five_twelve_units,[five_twelve_lead])

        if run_ingress:
            assert scalar_guards==[79110,79110,38942,79110,79110]
            assert five_units==[4609,20377,33433,1,1,99990] and cut_guards==[13439,37925]
            assert cut_counts==[3600,720] and cut_products==[28671,41868]
            print('reverse-five ingress shared exact guards:',p,720,scalar_guards,five_units,cut_guards)
            print('reverse-five first raw and no raw comparison:',p,cut_counts,cut_products)

        if run_five:
            assert five_units==[4609,20377,33433,1,1,99990]
            assert five_counts==[8640,4320,8640] and five_norms==[7366,20502,41174]
            print("physical eleven reverse-five at fifteen, inherited prefix guards:",p,720,scalar_guards,five_units)
            print("physical eleven reverse-five at fifteen, actual mixed two-raw norm:",p,five_counts,five_norms)

        if run_four:
            assert five_units==[4609,20377,33433,1,1,99990]
            assert four_counts==[8640,4320,8640] and four_norms==[90884,85488,55317]
            print("four varied masked continuation, inherited first-four guards:",p,720,scalar_guards,five_units)
            print("four varied masked continuation, two paid rows:",p,four_counts,four_norms)

        if run_uniform:
            assert five_units==[4609,20377,33433,1,1,99990]
            assert uniform_count==[720] and uniform_units==[13439,37925,40197]
            print("uniform cyclic fifth, inherited guards:",p,uniform_count[0],scalar_guards,five_units)
            print("uniform cyclic fifth, monomial deflation:",p,uniform_count[0],uniform_units)

        if run_crossed:
            assert twocut_clock==[56823,40558,92269,23550]
            assert five_units==[4609,20377,33433,1,1,99990]
            assert twocut_count==[2880,4320,2880,4320]
            assert twocut_products==[68018,96856,4098,49442]
            return p,twocut_clock,scalar_guards,five_units,twocut_count,twocut_products

    def check_pure_cyclic_raw_masks():
        from itertools import combinations

        shared=_dirk14_external_shared()
        for p,S,want_two,want_one in (
            (1237,[184,435,507,731,803,1054],[746,796],[532,532]),
            (100279,[26138,39768,49844,50436,60512,74142],[40121,86921],[78608,95753]),
        ):
            inv,_,_,card,J,det,*_=shared["helpers"](p,S)
            add,mul,sc,_=shared["binary_ops"](p)
            two=[1,1]; one=[1,1]
            counts=[0,0]
            for a in S:
                D=[x for x in S if x!=a]
                W={(x,y):J(card([0,*D],y),x) for x in D for y in D}
                def dp(I,x):
                    return prod(x-y for y in I if y!=x)
                for pair in combinations(D,2):
                    I=[x for x in D if x not in pair]
                    A=[[W[t,u] for u in I] for t in pair]
                    h=[(-1)**i*det([r[:i]+r[i+1:] for r in A])%p for i in range(3)]
                    assert all(h)
                    f=[sum(W[x,y]*h[j] for j,y in enumerate(I))%p for x in I]
                    v=sum(f[i]*prod(h[j] for j in range(3) if j!=i)*
                          inv(dp(I,x)) for i,x in enumerate(I))%p
                    assert v
                    two=[two[0]*prod(h)%p,two[1]*v%p]
                    counts[0]+=1
                for r in D:
                    I=[x for x in D if x!=r]
                    s,t,x,y=I
                    vp=prod(W[r,i] for i in I)%p
                    assert vp
                    zx=sc([y-s,y-t],inv(x-y))
                    zy=add([-1,-1],sc(zx,-1))
                    u={i:sc(z,inv(W[r,i])) for i,z in zip(I,([1,0],[0,1],zx,zy))}
                    G=[]
                    for j in (0,1):
                        q=[0]*5
                        for i in I:
                            f=[0,0]
                            for l in I:
                                f=add(f,sc(u[l],W[i,l]*l**j))
                            f=sc(f,inv(dp(I,i)))
                            for l in I:
                                if l!=i:f=mul(f,u[l])
                            q=add(q,f)
                        G.append(q)
                    unit=shared["binary_resultant"](*G,det)
                    assert unit
                    one=[one[0]*vp%p,one[1]*unit%p]
                    counts[1]+=1
            assert counts==[60,30] and (two,one)==(want_two,want_one)
            print("purely cyclic sixth two-active mask:",p,counts[0],two)
            print("four varied one-active raw window:",p,counts[1],one)

    if '--physical-eleven-four-varied-unequal' in __import__('sys').argv[1:]:
        check_pure_cyclic_raw_masks()
    _late_one_active_receipts = {}
    _physical_twelve_crossed_receipt = check_physical_fifteen_profiles(
        '--physical-ten-both-six-closure' in __import__('sys').argv[1:],
        '--physical-eleven-reverse-five-fifteen' in __import__('sys').argv[1:],
        _late_one_active_receipts)


if '--physical-ten-zero-adjoint-a-split-one-zero' in __import__('sys').argv[1:]:
    def check_zero_adjoint_a_split_one_zero():
        p,S=100279,[26138,39768,49844,50436,60512,74142]
        I,_,E,L,_,det,res,Pp,_,_,W,_=_physical_thirteen_clock_bank(p,S)
        actual_four,_,_=_shared_actual_four(p,S,I,E,L)
        fit=_physical_thirteen_interpolator(p,L)
        lead=roots=1
        counts=[0]*3
        units=[1]*3
        for a,t in permutations(S,2):
            B=[x for x in S if x not in (a,t)]
            D=[x for x in S if x!=a]
            den={x:I(W[a,x]*Pp[x]) for x in B}
            values=lambda m:{x:(1+m*(x-a))*den[x]%p for x in B}
            def scalar_gate(m):
                vv=values(m)
                f={x:(x-a)*(x-t)*vv.get(x,0)%p for x in D}
                js=[{x:sum(f[z]*pow(z,j,p)*W[x,z] for z in B)%p for x in D}
                    for j in (0,1)]
                return det([[f[x],x*f[x],x*x*f[x],js[0][x],js[1][x]] for x in D])
            G=fit([scalar_gate(m) for m in range(6)])
            assert G[-1] and E(G,17)==scalar_gate(17)
            lead=lead*G[-1]%p
            for y in D:
                v=E(G,-I(y-a))
                assert v
                roots=roots*v%p
            K={(x,z):E(L(B,z),x) for x in S for z in B}
            def cube_model(m):
                v=values(m)
                return {x:sum(v[z]*K[x,z] for z in B)%p for x in S}
            H=[cube_model(m) for m in range(4)]
            test=cube_model(17)
            for U in permutations(S,3):
                start,_=actual_four(*U,())
                F=fit([start(v)[-1] for v in H])
                assert E(F,17)==start(test)[-1]
                v=res(G,F,det)
                assert v,(a,t,U)
                j=len(set(U)&{a,t})
                counts[j]+=1
                units[j]=units[j]*v%p
        assert (lead,roots,counts,units)==(81980,10444,[720,2160,720],[94175,52018,77668])
        print("zero-adjoint old-a zero/active split, cyclic fixed profiles:",p,lead,roots,counts,units)

    check_zero_adjoint_a_split_one_zero()


if '--physical-ten-zero-adjoint-nonzero-cubic' in __import__('sys').argv[1:]:
    def check_zero_adjoint_nonzero_cubic():
        p,S=100279,[26138,39768,49844,50436,60512,74142]
        I,_,E,L,_,det,res,P,_,_,W,_=_physical_thirteen_clock_bank(p,S)
        resf=lambda F,G:res(F,G,det)
        fit=_physical_thirteen_interpolator(p,L)
        actual_four,_,_=_shared_actual_four(p,S,I,E,L)

        def scalar_bank(D,h):
            primitive=lambda x,k:sum(W[x,z]*pow(z,k,p)*h[z] for z in D)%p
            return [[h[x],x*h[x],x*x*h[x],primitive(x,0)] for x in D],primitive

        jnorm=1
        counts=[0]*3
        units=[1]*3
        for a,t in permutations(S,2):
            B=[x for x in S if x not in (a,t)]
            D=[x for x in S if x!=a]
            den={x:I(W[a,x]*P[x]) for x in B}
            def values(m):
                return {x:(1+m*(x-a))*den[x]%p for x in B}
            def gate(m):
                v=values(m)
                h={x:(x-a)*(x-t)*v.get(x,0)%p for x in D}
                A,J=scalar_bank(D,h)
                return det([r+[J(x,1)] for r,x in zip(A,D)]),J(t,0)
            G=fit([gate(m)[0] for m in range(6)])
            assert G[-1] and E(G,17)==gate(17)[0]
            j0=gate(0)[1]
            unit=resf(G,[j0,(gate(1)[1]-j0)%p])
            assert unit
            jnorm=jnorm*unit%p
            K={z:E(L(B,z),t) for z in B}
            def model(m):
                v=values(m)
                return {**v,t:sum(v[z]*K[z] for z in B)%p}
            models=[model(m) for m in range(11)]
            extra=model(17)
            for U in permutations(S,3):
                if a not in U:
                    continue
                k=U.index(a)
                for x in S:
                    if x in U:
                        continue
                    start,end=actual_four(*U,(x,))
                    def first4(v):
                        f,g=[],[]
                        for cube in range(3):
                            h={**v,a:cube}
                            state=start(h)
                            f.append(state[-1])
                            g.append(end(state,x,h[x])[0])
                        return resf(fit(f),fit(g))
                    R=fit([first4(v) for v in models])
                    assert E(R,17)==first4(extra)
                    unit=resf(G,R)
                    assert unit,(a,t,U,x)
                    counts[k]+=1
                    units[k]=units[k]*unit%p
        assert (jnorm,counts,units)==(29332,[1800,1800,1800],[41096,41096,41096])
        print("zero-adjoint two active old a, silent t mate:",p,jnorm,counts,units)

        count=0
        gprod=kprod=1
        for a,t,u in permutations(S,3):
            B=[x for x in S if x not in (a,t,u)]
            D=[x for x in S if x!=a]
            T=I(W[a,a]*P[a])
            q=lambda x:(x-t)*(x-u)%p
            def masks(m):
                h={x:(x-a)*(x-u)*(1+m*(x-a))*I(W[a,x]*P[x])%p for x in D}
                A,J=scalar_bank(D,h)
                b={**{x:q(x)*(1+m*(x-a))*I(W[a,x]*P[x])%p for x in B},a:q(a)*T}
                jp=[sum(W[x,z]*b[z] for z in b)%p for x in D]
                return (det([r+[J(x,1)] for r,x in zip(A,D)]),
                        det([r+[j] for r,j in zip(A,jp)]))
            G,K=map(fit,zip(*(masks(m) for m in range(6))))
            assert G[-1] and (E(G,17),E(K,17))==masks(17)
            unit=resf(G,K)
            assert unit,(a,t,u)
            count+=1
            gprod=gprod*G[-1]%p
            kprod=kprod*unit%p
        assert (count,gprod,kprod)==(120,87987,75815)
        print("zero-adjoint two off-current contrasts, five reflected labels:",p,count,gprod,kprod)

    check_zero_adjoint_nonzero_cubic()


if '--physical-ten-silent-old-a-two-active' in __import__('sys').argv[1:]:
    def check_silent_two_active(p,S):
        I,H,E,L,J,_,_,Pp,_,_,W,_=_physical_thirteen_clock_bank(p,S)
        add,mul,scale,_=_dirk14_external_shared()['binary_ops'](p)
        core=prod(W.values())*prod(Pp.values())%p
        assert core

        def trim(P):
         while P and not P[-1]:P.pop()
         return P
        def sf(F,s):
            return trim(scale(F,s))

        def qr(F,G):
            F=trim(F[:])
            inv=I(G[-1]); n=len(G)
            Q=[0]*max(0,len(F)-n+1)
            while len(F)>=n:
                k=len(F)-n; v=F[-1]*inv%p
                Q[k]=v
                F=trim(F[:k]+[(a-v*b)%p for a,b in zip(F[k:],G)])
            return trim(Q),F

        def gcd(F,G):
            F,G=trim(F[:]),trim(G[:])
            while G:
                F,G=G,qr(F,G)[1]
            return sf(F,I(F[-1])) if F else []

        def psum(xs):
         z=[]
         for x in xs:z=add(z,x)
         return z
        def pp(xs):
         z=[1]
         for x in xs:z=mul(z,x)
         return z

        # Two binary shape charts; factor Q^2 times the known selected reads symbolically.
        counts=[[0]*5 for _ in (0,1)];leads=[[1]*5 for _ in (0,1)];guards=[1,1]
        for typ in (0,1):
         for a in S:
          D=[x for x in S if x!=a]
          if typ==0:
           dd=[sum((x-a)*x**j*I(W[a,x]*x*Pp[x]**2) for x in D)%p for j in range(3)]
           assert dd[0]
           guards[0]=guards[0]*dd[0]%p
           ell={x:sf([(x-dd[1]*I(dd[0]))%p,(x*x-dd[2]*I(dd[0]))%p],I(W[a,x]*Pp[x])) for x in D}
          else:
           ell={x:sf([1,x],I(W[a,x]*prod(x-y for y in D if y!=x))) for x in D}
          for U in permutations(S,4):
           T=U[:3];C=[{x:J(H([0,*R]),x)*I(prod(x-z for z in R if z!=x))%p for x in R} for R in (T,U)]
           assert all(C[0].values()) and all(C[1].values())
           guards[1]=guards[1]*prod(C[0].values())*prod(C[1].values())%p
           loc=U.index(a) if a in U else 4
           if loc==4:
            zz={x:ell[x] for x in U}
            residual=[psum(sf(pp(ell[t] for t in R if t!=x),c[x]) for x in R) for R,c in zip((T,U),C)]
            fac={x:pp(ell[t] for t in U if t!=x) for x in U}
            degs=[2,3,4,4]
           else:
            R,c=(T,C[0]) if loc<3 else (U,C[1])
            Q=psum(sf(pp(ell[t] for t in R if t not in (a,x)),c[x]) for x in R if x!=a)
            rho=sf(pp(ell[t] for t in R if t!=a),-c[a])
            zz={x:rho if x==a else mul(Q,ell[x]) for x in U}
            fac={x:(mul(Q,pp(ell[j] for j in U if j not in R)) if x==a else
                    sf(pp(ell[j] for j in U if j not in (a,x)),-c[a])) for x in U}
            if loc<3:
             residual=[psum(sf(fac[x],C[1][x]) for x in U)]
             degs=[2,4,4]
            else:
             residual=[psum(sf(pp(ell[t] for t in T if t!=x),C[0][x]) for x in T)]
             degs=[2,5,5]
           jM={(x,z):J(L([0,*U],z),x) for x in U for z in U}
           for k in (0,1):
            jv={x:psum(sf(zz[z],jM[x,z]*pow(z,k,p)) for z in U) for x in U}
            residual.append(psum(sf(mul(fac[x],jv[x]),I(prod(x-t for t in U if t!=x))) for x in U))
           residual=[trim(F) for F in residual]
           G=[]
           for F in residual:G=gcd(G,F)
           leader=next((F[-1] for F,d in zip(residual,degs) if len(F)==d+1),0)
           assert len(G)==1 and leader,(typ,loc,a,U,G,leader)
           counts[typ][loc]+=1
           leads[typ][loc]=leads[typ][loc]*leader%p

        # Three affine numerator coefficients: normalize first read and use the first-three hull.
        count3=0;lead3=gb=1
        for a in S:
         for R in permutations(S,4):
          U=R[:3];x,y,z,w=R
          c={x:J(H([0,*U]),x)*I(prod(x-t for t in U if t!=x))%p for x in U}
          assert all(c.values())
          P=[c[y],c[x]]
          Z={x:P,y:[0,*P],z:[0,-c[z]%p]}
          Z[w]=psum(sf(Z[i],E(L(U,i),w)*W[a,i]*Pp[i]*I(W[a,w]*Pp[w])) for i in U)
          JH={x:J(H([0,*R]),x) for x in R}
          jM={(i,j):J(L([0,*R],j),i) for i in R for j in R}
          forms=[JH]+[{i:psum(sf(Z[j],jM[i,j]*j**k) for j in R) for i in R} for k in (0,1)]
          Eqs=[]
          base=[0,*P]
          for f in forms:
           e=psum(sf(mul(f[i] if isinstance(f[i],list) else [f[i]],pp(Z[j] for j in R if j!=i)),I(prod(i-j for j in R if j!=i))) for i in R)
           q,en=qr(e,base)
           assert not en
           Eqs.append(q)
          G=[]
          for F in Eqs:G=gcd(G,F)
          lead=next((F[-1] for F,d in zip(Eqs,[3,5,5]) if len(F)==d+1),0)
          lead3=lead3*lead%p
          gb=gb*prod(c.values())*prod(JH.values())%p
          count3+=1
          assert len(G)==1 and lead,(a,R,G,lead)

        assert counts==[[360,360,360,360,720]]*2 and count3==2160
        return core,guards,counts,leads,count3,gb,lead3

    expected={
        1237: ([1197,197],[[330,330,330,237,504],[69,69,69,499,364]],388,431),
        100279: ([69288,70341],[[43212,43212,43212,8894,83384],[82858,82858,82858,59573,68519]],23159,72718),
    }
    for p,S in ((1237,[184,435,507,731,803,1054]),(100279,[26138,39768,49844,50436,60512,74142])):
        core,guards,counts,leads,n,gb,lead=check_silent_two_active(p,S)
        assert (guards,leads,gb,lead)==expected[p]
        print("silent old a, two active, passive hulls:",p,core,guards,counts,leads,n,gb,lead)


if '--physical-ten-one-active-measured-rank-three' in __import__('sys').argv[1:]:
    def check_one_active_measured_rank_three():
        for p,S in ((1237,[184,435,507,731,803,1054]),
                    (100279,[26138,39768,49844,50436,60512,74142])):
            inv,_,_,card,J,det,res,pp,_,_,W,_=_physical_thirteen_clock_bank(p,S)
            add,mul,sc,_=_dirk14_external_shared()['binary_ops'](p)
            def summ(seq):
                q=[]
                for f in seq:q=add(q,f)
                return q
            def product(seq):
                q=[1]
                for f in seq:q=mul(q,f)
                return q
            def minor(v,w):
                return add(mul(v[0],w[1]),sc(mul(v[1],w[0]),-1))
            n=0;top=unit=1
            for a,t in permutations(S,2):
                T=[x for x in S if x!=t]
                Jp=[{x:summ(sc([1,z],(z-t)*pow(z,i,p)*W[x,z]*inv(W[a,z]*pp[z]))
                        for z in T) for x in S} for i in (0,1)]
                A=[summ(sc([1,z],(z-t)*pow(z,i,p)*inv(W[a,z]*z*pp[z]**2))
                        for z in T) for i in (0,1)]
                K=[summ(mul(Jp[i][x],sc(product([1,z] for z in T if z!=x),W[a,x]*(x-t)))
                        for x in T) for i in (0,1)]
                E,F=minor(A,[Jp[0][t],Jp[1][t]]),minor(A,K)
                assert (len(E),len(F))==(3,7)
                u=res(E,F,det)
                d=(A[0][0]*A[1][1]-A[0][1]*A[1][0])%p
                assert u and d,(a,t)
                top=top*d%p;unit=unit*u%p;n+=1
            assert (n,top,unit)=={1237:(30,327,103),100279:(30,34248,15072)}[p]
            print("one active, measured rank three, zero adjoint:",p,n,top,unit)

    check_one_active_measured_rank_three()


if '--physical-ten-one-active-measured-lower-rank' in __import__('sys').argv[1:]:
    def check_one_active_lower_measured(p,S):
        from itertools import combinations
        inv,_,_,_,_,_,_,pp,_,_,W,_=_physical_thirteen_clock_bank(p,S)
        core=prod(W.values())*prod(pp.values())%p
        assert core

        def scale(F,s):return {m:v*s%p for m,v in F.items()}
        def summ(seq):
            T={}
            for F in seq:
                for m,v in F.items():T[m]=(T.get(m,0)+v)%p
            return T
        def prodpol(seq):
            T=None
            for F in seq:
                if T is None:
                    T=F
                    continue
                Q={}
                for u,c in T.items():
                    for v,d in F.items():
                        m=tuple(i+j for i,j in zip(u,v))
                        Q[m]=(Q.get(m,0)+c*d)%p
                T=Q
            return T
        def mons(d,k):
            if k==1:return [(d,)]
            return [(i,*m) for i in range(d+1) for m in mons(d-i,k-1)]
        def lin(a):return dict(zip(reversed(mons(1,len(a))),a))
        def cofactors(F,z,R):
            return [summ(scale(prodpol([F[x],*[z[y] for y in T if y!=x]]),
                              inv(prod(x-y for y in T if y!=x))) for x in T)
                    for T in combinations(R,4)]
        def full_rank(forms,d,k):
            M=mons(d,k); k0={x:i for i,x in enumerate(M)}
            base={}; w=1
            for F in forms:
                for m in mons(d-4,k):
                    U=[0]*len(M)
                    for t,v in F.items():
                        U[k0[tuple(i+j for i,j in zip(m,t))]]=v
                    for j in range(len(U)):
                        c=U[j]  # Read after all earlier row subtractions.
                        if not c:continue
                        if j in base:
                            U=[(x-c*y)%p for x,y in zip(U,base[j])]
                        else:
                            base[j]=[x*inv(c)%p for x in U]
                            w=w*c%p
                            break
            return w if len(base)==len(M) else 0

        piv=binary=ternary=1
        counts=[0,0,0]
        for a in S:
            D=[x for x in S if x!=a]
            e=[sum((x-a)*x**i*inv(W[a,x]*x*pp[x]**2) for x in D)%p for i in range(3)]
            assert e[0]
            piv=piv*e[0]%p
            z={x:scale(lin([(x-e[1]*inv(e[0]))%p,(x*x-e[2]*inv(e[0]))%p]),
                       inv(W[a,x]*pp[x])) for x in D}
            vals={x:summ(scale(z[y],(y-a)*W[x,y]) for y in D) for x in D}
            u=full_rank(cofactors(vals,z,D),7,2)
            assert u,a
            binary=binary*u%p;counts[0]+=1

            z={x:scale(lin([1,x,x*x]),inv(W[a,x]*pp[x])) for x in S}
            alpha=[summ(scale(z[x],pow(x,i,p)*inv(x*pp[x])) for x in S) for i in (0,1)]
            jv=[{x:summ(scale(z[y],pow(y,i,p)*W[x,y]) for y in S)
                 for x in S} for i in (0,1)]
            tests=[cofactors(v,z,S) for v in jv]
            for last in S:
                g=inv(last*pp[last])
                column={x:{(0,0,0):(W[x,last]-(a-last)*int(x==last))%p} for x in S}
                C=cofactors(column,z,S)
                forms=[summ([prodpol([v,r]),scale(q,-g)])
                       for v,rows in zip(alpha,tests) for r,q in zip(C,rows)]
                d=6 if a==last else 5
                u=full_rank(forms,d,3)
                assert u,(a,last)
                ternary=ternary*u%p;counts[1+int(a==last)]+=1
        assert counts==[6,30,6]
        return core,piv,counts,binary,ternary

    for p,S in ((1237,[184,435,507,731,803,1054]),(100279,[26138,39768,49844,50436,60512,74142])):
        result=check_one_active_lower_measured(p,S)
        assert result=={1237:(258,1197,[6,30,6],344,1028),
                        100279:(65139,69288,[6,30,6],97884,23499)}[p]
        print("one active, measured hidden fifth:",p,*result)


if '--physical-ten-one-active-unmeasured-old-a' in __import__('sys').argv[1:]:
    def check_one_active_unmeasured_old_a():
        from itertools import combinations
        for p,S in ((1237,[184,435,507,731,803,1054]),
                    (100279,[26138,39768,49844,50436,60512,74142])):
            inv,_,_,_,_,_,_,_,_,_,W,_=_physical_thirteen_clock_bank(p,S)
            goods=[prod(W.values())%p,1,1,1]
            counts=[0,0,0]
            for a in S:
                D=[x for x in S if x!=a]
                dP={x:prod(x-y for y in D if x!=y)%p for x in D}
                g={x:inv(W[a,x]*dP[x]) for x in D}
                T0,T1=[sum(x**j*g[x]*inv(x*dP[x]) for x in D)%p for j in (0,1)]
                assert T0
                goods[1]=goods[1]*T0%p;counts[0]+=1
                z={x:(T0*x-T1)*g[x]%p for x in D}
                for t in D:
                    r=(T1-t*T0)%p
                    assert r
                    goods[2]=goods[2]*r%p;counts[1]+=1
                Jp={x:sum((y-a)*z[y]*W[x,y] for y in D)%p for x in D}
                for U in combinations(D,4):
                    r=sum(Jp[x]*prod(z[y] for y in U if x!=y)
                          *inv(prod(x-y for y in U if x!=y)) for x in U)%p
                    assert r
                    goods[3]=goods[3]*r%p;counts[2]+=1
            assert all(goods) and counts==[6,30,30]
            assert goods=={1237:[33,1114,786,542],100279:[21935,10233,79569,30036]}[p]
            print("one active, unmeasured old a:",p,counts,goods)

    check_one_active_unmeasured_old_a()


if '--physical-ten-seed-zero-old-a-two-hulls' in __import__('sys').argv[1:]:
    from itertools import combinations

    def check_two_hulls(p, S):
        I,H,_,_,J,det,res,Pp,_,_,W,core=_physical_thirteen_clock_bank(p,S)
        add,mul,scale,_=_dirk14_external_shared()["binary_ops"](p)
        def dp(R,x):
            return prod(x-y for y in R if y!=x)%p
        def cofactor(R,ell):
            T=H([0,*R])
            f=[0]*len(R)
            for x in R:
                q=[1]
                for y in R:
                    if y!=x:
                        q=mul(q,ell[y])
                f=add(f,scale(q,J(T,x)*I(dp(R,x))))
            assert len(f)==len(R)
            return f

        counts=[0,0]
        products=[1,1]
        shape=1
        for a in S:
            D=[x for x in S if x!=a]
            e=[sum((x-a)*x**j*I(W[a,x]*x*Pp[x]**2) for x in D)%p
               for j in range(3)]
            assert e[0]
            shape=shape*e[0]%p
            ell=[
                {x:scale([x-e[1]*I(e[0]),x*x-e[2]*I(e[0])],
                         I(W[a,x]*Pp[x])) for x in D},
                {x:scale([1,x],I(W[a,x]*dp(D,x))) for x in D},
            ]
            for U in combinations(D,4):
                for T in combinations(U,3):
                    for typ in (0,1):
                        v=res(cofactor(T,ell[typ]),cofactor(U,ell[typ]),det)
                        assert v,(p,typ,a,T,U)
                        products[typ]=products[typ]*v%p
                        counts[typ]+=1
        assert counts==[120,120]
        assert (core,shape,products)=={
            1237:(731,1197,[536,1211]),
            100279:(3034,69288,[59496,1770]),
        }[p]
        print("seed-zero old a, two actual hulls:",p,core,shape,counts,products)

    for p,S in ((1237,[184,435,507,731,803,1054]),
                (100279,[26138,39768,49844,50436,60512,74142])):
        check_two_hulls(p,S)


if '--physical-eleven-unique-three-active' in __import__('sys').argv[1:]:
    from itertools import combinations

    def mons(d,k):
        if k==1:return [(d,)]
        return [(i,*m) for i in range(d+1) for m in mons(d-i,k-1)]
    def test_physical_eleven_unique_three(p,S):
        ext=_dirk14_external_shared()
        inv,hull,_,card,J,*_=ext["helpers"](p,S)
        def poladd(F,G):
            T=F.copy()
            for m,v in G.items():
                T[m]=(T.get(m,0)+v)%p
            return T
        def scale(F,v):return {m:c*v%p for m,c in F.items()}
        def mul(F,G):
            T={}
            for m,c in F.items():
                for n,d in G.items():
                    w=tuple(x+y for x,y in zip(m,n))
                    T[w]=(T.get(w,0)+c*d)%p
            return T
        def linear(c):return dict(zip(reversed(mons(1,len(c))),c))
        def coef(z,F,C):
            A={}
            for x in C:
                u=F[x]
                for y in C:
                    if y!=x:
                        u=mul(u,z[y])
                A=poladd(A,scale(u,inv(prod(x-y for y in C if y!=x))))
            return A
        k=4
        def rank(F,d):
            cols=mons(d,k)[1:] # exclude pure T^d
            j={c:i for i,c in enumerate(cols)}
            L={}
            pp=1
            for f in F:
                for b in mons(d-3,k):
                    v=[0]*len(cols)
                    for c,y in f.items():
                        cb=tuple(i+j for i,j in zip(c,b))
                        if cb not in j:
                            assert not y
                        else:
                            v[j[cb]]=y
                    for i in range(len(v)):
                        w=v[i]  # Read after all earlier row subtractions.
                        if not w:continue
                        if i in L:v=[(x-w*y)%p for x,y in zip(v,L[i])]
                        else:
                            pp=pp*w%p
                            L[i]=[x*inv(w)%p for x in v];break
            return len(L),pp
        product=guard=1
        count=0
        for a,t in permutations(S,2):
            D=[x for x in S if x!=a]
            T=[0,*D]
            def shapes(x):
                z=inv(J(card([0,*S],x),a)*prod(x-y for y in D if y!=x))
                return [z,z*x,z*x*x,0]
            z={x:linear(shapes(x) if x!=t else [0,0,0,1]) for x in D}
            Jp={};Jpp={}
            for x in D:
                Jp[x]={}
                Jpp[x]={}
                for y in D:
                    L=card(T,y)
                    Jp[x]=poladd(Jp[x],scale(z[y],J(L,x)))
                    Jpp[x]=poladd(Jpp[x],scale(z[y],J([0]+L,x)-t*J(L,x)))
            E=[coef(z,Jp,C) for C in combinations(D,3)]
            B=[x for x in D if x!=t]
            C={x:J(hull(T),x) for x in D}
            assert C[t]
            guard=guard*C[t]%p
            w={x:poladd(scale(Jpp[x],C[t]),scale(Jpp[t],-C[x])) for x in B}
            zp={x:scale(z[x],x-t) for x in B}
            E.extend(coef(zp,w,R) for R in combinations(B,3))
            assert len(E)==14
            r,v=rank(E,4)
            assert r==34,(p,a,t,r)
            product=product*v%p
            count+=1
        assert (count,guard,product)=={1237:(30,1036,69),100279:(30,41952,89399)}[p]
        print("physical eleven, three cubic labels, paid seventh:",p,count,guard,product)
    for p,S in ((1237,[184,435,507,731,803,1054]),(100279,[26138,39768,49844,50436,60512,74142])):
        test_physical_eleven_unique_three(p,S)


if '--physical-eleven-unique-low-active' in __import__('sys').argv[1:]:
    from itertools import combinations

    def check_physical_eleven_unique_low(p,S):
        ext=_dirk14_external_shared()
        I,_,_,card,J,det,*_=ext["helpers"](p,S)
        add,mul,scale,_=ext["binary_ops"](p)
        p2=p3=g=1;n2=n3=0
        for a in S:
            D=[x for x in S if x!=a];T=[0,*D]
            weight={x:J(card([0,*S],x),a) for x in D}
            geom={x:I(weight[x]*prod(x-y for y in D if x!=y)) for x in D}
            M={(y,x):J(card(T,x),y) for y in D for x in D}
            for t,r in permutations(D,2):
                F={x:scale([1,x],(x-r)*geom[x]) for x in D if x!=t}
                assert M[r,t]
                F[t]=scale([sum(F[x][j]*M[r,x] for x in D if x!=t)%p for j in (0,1)],-I(M[r,t]))
                R=[x for x in D if x!=r]
                Jp={x:[sum(M[x,y]*F[y][j] for y in D)%p for j in (0,1)] for x in R}
                Es=[]
                for U in combinations(R,3):
                    A=[0]*4
                    for x in U:
                        i,j=[y for y in U if y!=x]
                        A=add(A,scale(mul(Jp[x],mul(F[i],F[j])),I(prod(x-y for y in U if x!=y))))
                    Es.append(A)
                u=det(Es)
                assert u,(p,a,t,r)
                p2=p2*u%p
                g=g*M[r,t]%p
                n2+=1
            for t in D:
                for r,s in combinations([x for x in D if x!=t],2):
                    F={x:(x-r)*(x-s)*geom[x]%p for x in D if x!=t}
                    jr=sum(M[r,x]*v for x,v in F.items())%p
                    js=sum(M[s,x]*v for x,v in F.items())%p
                    u=(jr*M[s,t]-js*M[r,t])%p
                    assert u,(p,a,t,r,s)
                    p3=p3*u%p
                    n3+=1
        assert [n2,n3]==[120,180]
        assert [g,p2,p3]=={1237:[532,483,286],100279:[78608,46545,96219]}[p]
        print("physical eleven, cyclic passive last columns:",p,[n2,n3],[g,p2,p3])
    for p,S in ((1237,[184,435,507,731,803,1054]),(100279,[26138,39768,49844,50436,60512,74142])):
        check_physical_eleven_unique_low(p,S)


if '--physical-eleven-silent-old-a-three-active' in __import__('sys').argv[1:]:
    from itertools import combinations

    def check_physical_eleven_silent_three(p,S):
        I,_,_,card,J,det,*_=_dirk14_external_shared()["helpers"](p,S)
        T=[0,*S]
        L={x:card(T,x) for x in S}
        a={x:L[x][-1] for x in S}
        JL={(x,y):J(L[y],x) for x in S for y in S}
        def V(x,e,f):return (a[f]*JL[x,e]-a[e]*JL[x,f])%p
        def trim(F):
            while F and not F[-1]:F.pop()
            return F
        def gcd(F,G):
            F,G=trim(F[:]),trim(G[:])
            while G:
                u=I(G[-1]);F=F[:]
                while len(F)>=len(G):
                    j=len(F)-len(G);c=F[-1]*u%p
                    F=trim(F[:j]+[(x-c*y)%p for x,y in zip(F[j:],G)])
                F,G=G,F
            return [(c*I(F[-1]))%p for c in F] if F else []
        interpolate=_physical_thirteen_interpolator(p,card)
        def fit(v):return trim(interpolate(v))
        bg=qg=1
        lead=[1,1]
        cnt=[0,0]
        for P in combinations(S,3):
            U=[x for x in S if x not in P]
            e,f,g=U
            v,w=[V(x,e,f) for x in P],[V(x,e,g) for x in P]
            co=[(v[(i+1)%3]*w[(i+2)%3]-v[(i+2)%3]*w[(i+1)%3])%p for i in range(3)]
            assert all(co),(P,co)
            bg=bg*prod(co)%p
            z0={x:I(c*prod(x-y for y in P if x!=y)) for x,c in zip(P,co)}
            for x in U:
                e,f=[y for y in U if y!=x]
                u,v,w=P
                c0=V(u,e,f)*I(z0[u])%p
                c1=V(v,e,f)*I(z0[v])%p
                q=lambda y:(c0+(y-u)*(c1-c0)*I(v-u))%p
                assert V(w,e,f)==z0[w]*q(w)%p
                assert q(x),(P,x)
                qg=qg*q(x)%p
                Z={**z0,x:V(x,e,f)*I(q(x))%p}
                for r in S:
                    l,t=(f,e) if e!=r else (e,f)
                    B={i:(i-r)*JL[r,i]%p for i in S}
                    assert B[t]
                    a0=-sum(B[i]*u for i,u in Z.items())*I(B[t])%p
                    a1=-B[l]*I(B[t])%p
                    vals=[[] for _ in range(6)]
                    for k in range(5):
                        z=Z.copy();z[l]=k;z[t]=(a0+a1*k)%p
                        zJ={i:sum(z[j]*JL[i,j] for j in S)%p for i in S}
                        zCJ={i:sum(j*z[j]*JL[i,j] for j in S)%p for i in S}
                        M=[[z[i],i*z[i],i*i*z[i],zJ[i],zCJ[i]] for i in S]
                        for j in range(6):
                            vals[j].append(det(M[:j]+M[j+1:]))
                    fs=[fit(v) for v in vals]
                    G=[]
                    for f0 in fs:G=gcd(G,f0)
                    s=1+int(r not in (l,t))
                    assert all(len(F)<=2*s+1 for F in fs)
                    dd=next((F[-1] for F in fs if len(F)==2*s+1),0)
                    assert len(G)==1 and dd,(P,x,r,G,dd,s)
                    lead[s-1]=lead[s-1]*dd%p
                    cnt[s-1]+=1
        assert (cnt,bg,qg,lead)==([120,240],97262,34629,[59737,26865])
        print("physical eleven, sole silent old a, three active:",p,cnt,[bg,qg],lead)

    check_physical_eleven_silent_three(100279,[26138,39768,49844,50436,60512,74142])


if {'--physical-eleven-silent-current-cyclic', '--physical-eleven-active-old-a-cyclic-two-level'} & set(__import__('sys').argv[1:]):
    def check_physical_eleven_silent_current_cyclic(active_root=False):
        from itertools import combinations, permutations
        from math import prod
        from pathlib import Path
        from runpy import run_path
        p, S = 100279, [26138,39768,49844,50436,60512,74142]
        ext = run_path(str(Path(__file__).with_name('dirk14-external-clock-replay.py')))
        I, _, ev, card, J, det, *_ = ext['helpers'](p,S)
        four, _, _ = _shared_actual_four(p,S,I,ev,card)
        res = lambda F,G: ext['binary_resultant'](F,G,det)
        cards = {n:[card(range(n),i) for i in range(n)] for n in (3,4,11,12)}
        def fit(values):
            return [sum(v*f[j] for v,f in zip(values,cards[len(values)]))%p
                    for j in range(len(values))]

        def free_cut(start,end,x,fixed,z):
            def at(t):
                bank = start({**fixed,z:t})
                R = [end(bank,x,H) for H in range(3)]
                B0,B1,B2 = fit([u for u,v in R])
                K,L,N = fit([(v-x*u)%p for u,v in R])
                assert N==0
                return bank[-1], (B2*K*K-B1*L*K+B0*L*L)%p
            vals = [at(t) for t in range(11)]
            F = fit([u for u,v in vals[:3]])
            assert F[2] and all(ev(F,t)==f for t,(f,g) in enumerate(vals))
            G = fit([v for u,v in vals])
            assert ev(G,11)==at(11)[1]
            F = [v*I(F[2])%p for v in F]
            while len(G)>2:
                c = G.pop()
                G[-1] = (G[-1]-c*F[1])%p
                G[-2] = (G[-2]-c*F[0])%p
            return res(F,G)

        def linked_cut(end,bank,x,H,sparse):
            n = 4 if H[2] else 3
            rows = [[],[]]
            for U,bs in enumerate(bank):
                GG = [fit(v) for v in zip(*(end(b,x,(H[0]+H[1]*U+H[2]*V)%p)
                                           for V,b in enumerate(bs[:n])))]
                if sparse==1 and U:
                    GG = [[v*I(U)%p for v in g] for g in GG]
                if sparse==2:
                    assert all(not g[0] for g in GG)
                    GG = [g[1:] for g in GG]
                for out,g in zip(rows,GG): out.append(g)
            if sparse==1:
                ell = [ev(card((1,2,3,4),i),0) for i in (1,2,3,4)]
                for row in rows:
                    row[0] = [sum(ell[i-1]*row[i][j] for i in (1,2,3,4))%p
                              for j in range(3)]
            D = 10 if sparse is None else 7
            RR = []
            for row in rows:
                R = fit([res(fit([b[-1] for b in bs[:3]]),g)
                         for bs,g in zip(bank,row)])
                assert not R[0] and R[D] and not any(R[D+1:])
                RR.append(R[1:D+1])
            return res(*RR)

        weights = {a:{x:J(card([0,*S],x),a) for x in S} for a in S}
        counts, units, guard = [0]*5, [1]*5, 1
        bank_cache = {}
        roles = permutations(S,2) if active_root else ((a,a) for a in S)
        for a,y in roles:
            D = [x for x in S if x!=y]
            Dp = {x:prod(x-y for y in D if y!=x)%p for x in D}
            K = {x:I(weights[a][x]*Dp[x]) for x in D}
            for pair in combinations([x for x in D if x!=a],2):
                t,u,v = [x for x in D if x not in pair]
                k = sum(K[x]*I(Dp[x]) for x in pair)%p
                assert k
                guard=guard*k%p
                model = {x:[K[x],0,0] for x in pair}
                model.update({t:[0,1,0],u:[0,0,1],
                              v:[-Dp[v]*k%p,-Dp[v]*I(Dp[t])%p,-Dp[v]*I(Dp[u])%p]})
                for r,s,w,x in permutations(D,4):
                    R = (r,s,w)
                    if R not in bank_cache:
                        start,end=four(*R,[y for y in S if y not in R])
                        bank=[[start({r:1,s:U,w:V}) for V in range(4)] for U in range(12)]
                        bank_cache[R]=start,end,bank
                    start,end,bank = bank_cache[R]
                    leading = [j for j,y in enumerate(R) if y in pair]
                    if len(leading)==2:
                        case=1
                        z=next(y for y in R if y not in pair)
                        value=free_cut(start,end,x,K,z)
                    else:
                        sparse=leading[0] if leading and x in pair else None
                        A = [model[y] for y in R]
                        d = det(A)
                        assert d
                        invd=I(d)
                        H=[sum(h*det([row[:i]+[int(k==j)]+row[i+1:]
                                      for k,row in enumerate(A)])
                               for i,h in enumerate(model[x]))*invd%p for j in range(3)]
                        if sparse is None:
                            assert all(H)
                            case=0
                        else:
                            assert [bool(h) for h in H]==[j==sparse for j in range(3)]
                            case=2+sparse
                        value=linked_cut(end,bank,x,H,sparse)
                    assert value,(a,pair,R,x,case)
                    counts[case]+=1
                    units[case]=units[case]*value%p
        if active_root:
            assert guard==27807 and counts==[8640,6480,2160,2160,2160]
            assert units==[88561,16076,98331,98331,94393]
            print("physical eleven, active old a singleton-root cyclic first four:",p,guard,counts,units)
            return
        assert guard==93243 and counts==[2880,2160,720,720,720]
        assert units==[58445,92080,4621,4621,18458]
        print("physical eleven, silent-old-a cyclic first four:",p,guard,counts,units)

    if '--physical-eleven-silent-current-cyclic' in __import__('sys').argv[1:]:
        check_physical_eleven_silent_current_cyclic()


if '--physical-eleven-active-old-a-cyclic-two-level' in __import__('sys').argv[1:]:
    def check_active_old_a_scalar_support():
        shared = run_path(str(Path(__file__).with_name('dirk14-external-clock-replay.py')))
        for p,S,expect in ((1237,[184,435,507,731,803,1054],328),
                           (100279,[26138,39768,49844,50436,60512,74142],34730)):
            _,_,_,card,J,det,*_=shared['helpers'](p,S)
            L={x:card([0,*S],x) for x in S}
            M={(r,x):J(L[x],r) for r in S for x in S}
            values=[det([[x**j*M[r,x] for x in S if x not in (a,l)]
                         for r in (a,l) for j in (0,1)])
                    for a,l in permutations(S,2)]
            assert len(values)==30 and all(values) and prod(values)%p==expect
            print("physical eleven, active old a triple-contrast scalar support:",p,30,expect)

    check_active_old_a_scalar_support()
    check_both_six_dependent_square(active_eleven=True)
    check_physical_eleven_silent_current_cyclic(active_root=True)


if '--physical-eleven-silent-old-a-two-active' in __import__('sys').argv[1:]:
    from itertools import combinations

    def check_physical_eleven_silent_two():
        p = 100279
        S = [26138,39768,49844,50436,60512,74142]
        shared = _dirk14_external_shared()
        I,H,ev,L,J,det,*_ = shared["helpers"](p,S)
        add,_,scale,_ = shared["binary_ops"](p)
        T=[0,*S]
        HH=H(T)
        def simplex(d,k):
            if not k:return [()]
            return [(i,*s) for i in range(d+1) for s in simplex(d-i,k-1)]
        def cofactors(X,Y,R,size):
            return [sum(Y[x]*I(prod(x-y for y in U if y!=x))*prod(X[y] for y in U if y!=x)
                        for x in U)%p for U in combinations(R,size)]
        def grid(d,k,degrees):
            nodes=simplex(d,k)
            shifts={b:[[prod(pow(x,i,p) for x,i in zip(X,m))%p for X in nodes]
                      for m in simplex(d-b,k)] for b in degrees}
            return nodes,shifts
        def rank(forms,shifts,n):
            basis={};u=1
            for b,G in forms:
                for m in shifts[b]:
                    z=[x*y%p for x,y in zip(G,m)]
                    for j in range(n):
                        v=z[j]
                        if not v:continue
                        if j in basis:
                            z[j:]=[(x-v*y)%p for x,y in zip(z[j:],basis[j])]
                        else:
                            basis[j]=scale(z[j:],I(v))
                            u=u*v%p
                            if len(basis)==n:return n,u
                            break
            return len(basis),u
        def model(a,t,kind,l):
            P=[[0]*(i+1)+[-t,1] for i in range(5)]
            Q=H([x for x in T if x!=l]);Q0=H([x for x in T if x!=t])
            W=J(L(T,t),a);q=ev(Q0,t)
            assert W and q
            if kind.startswith('zero-diagonal'):
                rows=[[J(h,a) for h in P],
                      [(J([0]+h,a)-(J(HH,a) if i==4 else 0))%p for i,h in enumerate(P)]]
                if kind=='zero-diagonal-last-a':
                    rows.append([(J(h,t)-(J(Q,t) if i==4 else 0))%p for i,h in enumerate(P)])
            else:
                rows=[[(J([0]+h,a)-a*J(h,a)-(J(HH,a) if i==4 else 0))%p
                       for i,h in enumerate(P)]]
                if kind=='singleton':
                    rows.append([(J(h,t)-(J(Q,t) if i==4 else 0))%p for i,h in enumerate(P)])
            r=len(rows)
            for chosen in combinations(range(4),r):
                A=[[R[j] for j in chosen] for R in rows]
                d=det(A)
                if d:break
            else:raise AssertionError((kind,a,t,l,rows))
            free=[i for i in range(4) if i not in chosen]
            def data(args):
                c=[0]*5;c[4]=1
                for i,v in zip(free,args):c[i]=v
                y=[-sum(R[k]*c[k] for k in (*free,4))%p for R in rows]
                for k,j in enumerate(chosen):
                    c[j]=det([[r0[i] if i!=k else v for i in range(r)] for r0,v in zip(A,y)])*I(d)%p
                h=[0]*7;P0=[0,*c]
                for f,v in zip(P,c):h=add(h,scale(f,v))
                hc=add([0]+h,scale(HH,-1))
                assert h[-1]==1 and not hc[-1]
                hc=hc[:-1]
                M=[[ev(h,x)*x**i for i in range(3)]+[J(h,x),J(hc,x)] for x in S]
                E7=[det(M[:i]+M[i+1:]) for i in range(6)]
                if kind in ('singleton','zero-diagonal-last-a'):
                    F=add(Q,scale(h,-1));assert not F[-1] and not J(F,t)
                    D=[x for x in S if x not in (l,t)]
                    z={x:ev(F,x) for x in D};v={x:J(F,x) for x in D}
                    return cofactors(z,v,D,3),E7
                if kind=='earlier-unseeded':
                    F=add(Q0,scale(h,-1));assert not F[-1]
                    D=[x for x in S if x!=t];z={x:ev(F,x) for x in D};v={x:J(F,x) for x in D}
                    ha=ev(h,a);ja=J(h,a)
                    w=(ha*(J(F,t)-(a-t)*q)+q*ja-ja*ja*I(W))%p
                    return E7,cofactors(z,v,D,3),[w]
                if kind=='zero-diagonal-earlier-measurement':
                    C=-J(P0,a)*I(q*W)%p
                    f=add(P0,scale(Q0,C));F=add(f,scale(h,-C))
                    assert not F[-1]
                    z={x:ev(f,x) for x in S};v={x:J(F,x) for x in S}
                    return E7,cofactors(z,v,S,4)
                # Earlier spare, later measurement. Do not divide the affine coefficient u.
                u=(J(Q0,t)-(a-t)*q-J(h,t))%p
                v=((a-t)*ev(P0,t)-J(P0,t))%p
                f=add(scale(P0,u),scale(Q0,v));F=add(f,scale(h,-v))
                assert not F[-1]
                D=[x for x in S if x!=t]
                z={x:ev(f,x) for x in D}
                g={x:(J(F,x)-(a-t)*z[x])*I(x-t)%p for x in D}
                return E7,cofactors(z,g,D,3)
            return d,data
        def check(kind):
            if kind=='singleton':
                d,k,degrees=8,2,(3,5)
                roles=permutations(S,3)
            elif kind=='zero-diagonal-last-a':
                d,k,degrees=7,1,(3,5)
                roles=[(a,t,a) for a,t in permutations(S,2)]
            elif kind=='earlier-unseeded':
                d,k,degrees=8,3,(5,3,2)
                roles=[(a,t,t) for a,t in permutations(S,2)]
            elif kind=='zero-diagonal-earlier-measurement':
                d,k,degrees=9,2,(5,5)
                roles=[(a,t,t) for a,t in permutations(S,2)]
            else:
                d,k,degrees=8,2,(5,6)
                roles=[(a,t,t) for a,t in permutations(S,2)]
            nodes,shifts=grid(d,k,set(degrees));n=len(nodes)
            pivot=unit=1
            count=0
            for a,t,l in roles:
                f,datum=model(a,t,kind,l)
                data=[datum(x) for x in nodes]
                forms=[(b,F) for j,b in enumerate(degrees) for F in zip(*(r[j] for r in data))]
                r0,u=rank(forms,shifts,n)
                assert r0==n,(kind,a,t,l,r0,n)
                pivot=pivot*f%p
                unit=unit*u%p
                count+=1
            receipt=(count,n,pivot,unit)
            print(kind,receipt,flush=True)
            return receipt
        assert [check(kind) for kind in (
            'singleton','earlier-unseeded','zero-diagonal-earlier-measurement',
            'zero-diagonal-earlier-spare','zero-diagonal-last-a'
        )]==[(120,45,67535,91372),(30,165,44566,4370),
             (30,55,90143,13272),(30,45,90143,63298),(30,8,92721,48087)]

    check_physical_eleven_silent_two()


def _physical_eleven_binary_passive_primitive(prime, S, roles):
    from itertools import combinations

    shared = _dirk14_external_shared()
    inv, _, evaluate, _, J, determinant, *_ = shared["helpers"](prime, S)
    _, multiply, _, _ = shared["binary_ops"](prime)

    def integral(f):
        return [0] + [c * inv(i+1) % prime for i, c in enumerate(f)]

    pivots, minors = [], []
    for a, tau in roles:
        E = [x for x in S if x not in (a, tau)]
        basis = [[0]*(i+1) + [-tau, 1] for i in range(4)]
        rows = [[J(f, tau) for f in basis], [J(integral(f), a) for f in basis]]
        for selected in combinations(range(4), 2):
            pivot = [[row[i] for i in selected] for row in rows]
            d = determinant(pivot)
            if d:
                break
        else:
            raise AssertionError((a, tau, rows))
        pivots.append(d)
        U = []
        for free in (i for i in range(4) if i not in selected):
            c = [0]*4
            c[free] = 1
            for j, i in enumerate(selected):
                c[i] = determinant([
                    [r[l] if l != j else -full[free] for l in range(2)]
                    for r, full in zip(pivot, rows)
                ]) * inv(d) % prime
            f = [sum(t * b[i] for t, b in zip(c, basis) if i < len(b)) % prime
                 for i in range(6)]
            assert f[0] == 0 and not evaluate(f, tau)
            assert not J(f, tau) and not J(integral(f), a)
            U.append(f)

        read = {x: [evaluate(f, x) for f in U] for x in E}
        primitive = {x: [J(f, x) for f in U] for x in E}
        cubics = []
        for T in combinations(E, 3):
            q = [0]*4
            for x in T:
                t = [inv(prod(x-y for y in T if y != x) % prime)]
                for f in [primitive[x], *(read[y] for y in T if y != x)]:
                    t = multiply(t, f)
                q = [(v+w) % prime for v, w in zip(q, t)]
            cubics.append(q)
        shifts = [q + [0] for q in cubics] + [[0] + q for q in cubics]
        for choice in combinations(range(len(shifts)), 5):
            d = determinant([shifts[i] for i in choice])
            if d:
                break
        else:
            raise AssertionError((a, tau, cubics))
        minors.append(d)
    return (len(pivots), prod(pivots) % prime, prod(minors) % prime)

if '--physical-eleven-last-old-a-binary' in __import__('sys').argv[1:]:
    S = [26138, 39768, 49844, 50436, 60512, 74142]
    receipt = _physical_eleven_binary_passive_primitive(100279, S, permutations(S, 2))
    assert receipt == (30, 18354, 27090)
    print("last old a, binary quartic", *receipt)


def _dirk14_four_passive_reads(p, proper):
    from itertools import combinations

    external = _dirk14_external_shared()
    inv, hull, _, cardinal, J, det, *_ = external["helpers"](p, proper)
    add, mul, scale, _ = external["binary_ops"](p)
    sylvester = external["binary_resultant"]
    late, early = [], []

    def weight(T, x):
        return inv(prod(x-y for y in T if y != x) % p)

    for R in combinations(proper, 4):
        JL = {(x,y): J(cardinal([0,*R], y), x) for x in R for y in R}
        K4 = hull([0,*R])
        b = {x: J(K4, x) * weight(R, x) % p for x in R}
        assert all(b.values())
        for last in R:
            T = [x for x in R if x != last]
            u, v, w = T
            K3 = hull([0,*T])
            c = {x: J(K3, x) * weight(T, x) % p for x in T}
            assert all(c.values())

            r = {u: [1,0], v: [0,1], w: scale([c[u],c[v]], -inv(c[w]))}
            r[last] = scale(
                add(add(scale(r[u], b[u]), scale(r[v], b[v])), scale(r[w], b[w])),
                -inv(b[last]))
            quartics = [[0]*5 for _ in range(2)]
            for y in R:
                rest = [1]
                for z in R:
                    if z != y:
                        rest = mul(rest, r[z])
                integral = [0,0]
                for x in R:
                    integral = add(integral, scale(r[x], JL[x,y] * weight(R,x)))
                term = mul(rest, integral)
                for j in range(2):
                    quartics[j] = add(quartics[j], scale(term, y**j))
            d = sylvester(*quartics, det)
            assert d, (p, R, last)
            late.append((prod(c.values()), prod(b.values()), c[w]*b[last], d))

            for tau in (x for x in proper if x not in R):
                C = {x: (x-tau)*c[x] % p for x in T}
                M = [[b[x] for x in R], [x*b[x] for x in R],
                     [C.get(x,0) for x in R]]
                rv = [(-1)**i * det([row[:i]+row[i+1:] for row in M]) % p
                      for i in range(4)]
                assert all(rv) and all(not sum(a*z for a,z in zip(row,rv)) % p
                                       for row in M)
                h = {x: inv(a) for x,a in zip(R,rv)}
                IP = {x: sum(h[y] * JL[x,y] for y in R) % p for x in R}
                f = [sum(x**j * IP[x] * a * weight(R,x) for x,a in zip(R,rv)) % p
                     for j in range(2)]
                assert all(f), (p, tau, R, last)
                early.append((prod(b.values()), prod(C.values()), prod(rv), *f))

    return [(len(rows), [prod(v) % p for v in zip(*rows)]) for rows in (late,early)]


if '--four-passive-reads' in __import__('sys').argv[1:]:
    for p, proper, want in (
        (1237, [184,435,507,731,803,1054], [[421,1077,288,651],[860,1169,53,335,988]]),
        (100279, [26138,39768,49844,50436,60512,74142],
                 [[46488,51856,86282,39043],[63351,42771,85000,89088,22900]]),
    ):
        result = _dirk14_four_passive_reads(p, proper)
        assert result == list(zip([60,120],want))
        for name, data in zip(("late spare", "early spare"), result):
            print("four passive reads,", name + ":", p, *data)


def _one_active_simplex_rank(p, inv, degree, degrees, wanted):
    pts = [(i,j,1) for i in range(degree+1) for j in range(degree+1-i)]
    shifts = {
        h: [[x**i * y**j % p for x,y,_ in pts]
            for i in range(degree+1-h) for j in range(degree+1-h-i)]
        for h in degrees
    }

    def rank(forms):
        pivots, factor = [], 1
        for f,h in forms:
            for monomial in shifts[h]:
                v = [x*y % p for x,y in zip(f,monomial)]
                for j,b in pivots:
                    q = v[j]
                    if q:
                        v = [(x-q*y) % p for x,y in zip(v,b)]
                j = next((i for i,x in enumerate(v) if x),None)
                if j is not None:
                    z = v[j]
                    factor = factor*z % p
                    iz = inv(z)
                    pivots.append((j,[x*iz % p for x in v]))
        assert len(pivots) == wanted
        return factor

    return pts, rank


def _one_active_fifth_refunds(p, S, field, binary, syl):
    from itertools import combinations

    inv, hull, _, card, J, det, *_ = field
    add, mul, scale, _ = binary

    def weight(V,x):
        return inv(prod(x-y for y in V if y != x) % p)

    def rank(forms):
        basis,product = [],1
        for f,h in forms:
            for m in shifts[h]:
                v = [a*b % p for a,b in zip(f,m)]
                for j,q in basis:
                    if v[j]:
                        v = [(x-v[j]*y) % p for x,y in zip(v,q)]
                k = next((i for i,x in enumerate(v) if x),None)
                if k is not None:
                    z = v[k]
                    basis.append((k,scale(v,inv(z))))
                    product = product*z % p
        assert len(basis) == 33
        return product

    pts, rank = _one_active_simplex_rank(p, inv, 7, (3, 4), 33)
    late, middle, early = [], [], []
    for R in combinations(S,4):
        W = {x: weight(R,x) for x in R}
        K = hull([0,*R])
        b = {x: J(K,x)*W[x] % p for x in R}
        assert all(b.values())
        JL = {(x,y): J(card([0,*R],y),x) for x in R for y in R}

        def equations(r, kind):
            F = [[0]*5 for _ in (0,1)]
            for y in R:
                rest = [1]
                for z in R:
                    if z != y:
                        rest = mul(rest,r[z])
                for j in (0,1):
                    t = [0,0]
                    for x in R:
                        v = x**j if kind == "affine" else y**j
                        t = add(t,scale(r[x],v*JL[x,y]*W[x]))
                    F[j] = add(F[j],mul(rest,t))
            return F

        u,v,w,x = R
        M = [[b[w],b[x]],[w*b[w],x*b[x]]]
        d = det(M)
        r = {u:[1,0],v:[0,1]}
        for j,y in enumerate((w,x)):
            r[y] = [det([[A[k] if k != j else -rhs for k in range(2)]
                         for A,rhs in zip(M,(b[t],t*b[t]))])*inv(d) % p for t in (u,v)]
        q = syl(*equations(r,"affine"),det)
        assert q
        late.append((prod(b.values()),d,q))

        for u,v in combinations(R,2):
            w,x = [y for y in R if y not in (u,v)]
            Q = hull([0,u,v])
            a,c = J(Q,u),J(Q,v)
            h = a*inv(c) % p
            r = {u:[1,0],v:[h,0],w:[0,1],x:scale([b[u]+h*b[v],b[w]],-inv(b[x]))}
            F = equations(r,"quadratic")
            assert all(f[4]==0 for f in F)  # exact common factor r_u, already nonzero
            q = syl(F[0][:4],F[1][:4],det)
            assert q
            middle.append((prod(b.values()),a*c,q))

        if p != 100279:
            continue
        for last in R:
            T = [i for i in R if i != last]
            r = {i:[a[j] for a in pts] for j,i in enumerate(T)}
            r[last] = [-sum(b[i]*v for i,v in zip(T,a))*inv(b[last]) % p for a in pts]
            WT = {i:weight(T,i) for i in T}
            F = [[0]*len(pts) for _ in (0,1)]
            for j in R:
                rest = [prod(r[k][n] for k in R if k != j) % p for n in range(len(pts))]
                for i in R:
                    t = JL[i,j]*W[i] % p
                    for h in (0,1):
                        F[h] = [(u+w*v*t*j**h) % p
                                for u,w,v in zip(F[h],r[i],rest)]
            for x in T:
                for t in (j for j in S if j not in T):
                    Q = hull([0,x,t])
                    a,b0 = J(Q,x),J(Q,t)
                    assert a and b0
                    chi = b0*inv(a) % p
                    L0 = {y:card([0,*T,t],y) for y in [*T,t]}
                    C = [0]*len(pts)
                    for j in T:
                        rest = [prod(r[k][n] for k in T if k != j) % p
                                for n in range(len(pts))]
                        for i in T:
                            t0 = (J(L0[j],i)+(chi*J(L0[t],i) if j==x else 0))*WT[i] % p
                            C = [(u+w*v*t0) % p for u,w,v in zip(C,r[i],rest)]
                    early.append((rank([(C,3),(F[0],4),(F[1],4)]),a*b0,prod(b.values())))

    return [(len(rows),[prod(v)%p for v in zip(*rows)]) for rows in (late,middle,early)]


def _one_active_chronology(p, S, field, binary):
    from itertools import combinations

    inv, hull, ev, _, J, det, *_ = field
    add, mul, scale, _ = binary

    def antiderivative(f):
        return [0] + [v*inv(i+1) % p for i,v in enumerate(f)]

    def kernel(B, rows):
        for selected in combinations(range(len(B)),2):
            M = [[z[k] for k in selected] for z in rows]
            pivot = det(M)
            if pivot:
                break
        else:
            raise AssertionError(rows)
        profiles = []
        for k in (j for j in range(len(B)) if j not in selected):
            c = [0]*len(B)
            c[k] = 1
            for i,j in enumerate(selected):
                c[j] = det([[m[x] if x != i else -z[k] for x in range(2)]
                            for m,z in zip(M,rows)]) * inv(pivot) % p
            f = [0]*6
            for b,v in zip(B,c):
                f = add(f,scale(b,v))
            assert all(not sum(x*y for x,y in zip(row,c)) % p for row in rows)
            profiles.append(f)
        return pivot, profiles

    def affine(E, profiles):
        F = {x: [ev(f,x) for f in profiles] for x in E}
        G = {x: [J(f,x) for f in profiles] for x in E}
        out = []
        for T in combinations(E,3):
            z = [0]*(3*len(profiles)-2)
            for x in T:
                u = [inv(prod(x-y for y in T if y != x) % p)]
                for f in [G[x],*(F[y] for y in T if y != x)]:
                    u = mul(u,f)
                z = add(z,u)
            out.append(z)
        return out

    both, one, last = [], [], []
    for l in S:
        R = [x for x in S if x != l]
        K = hull([0,*R])
        h = ev(K,l)
        for t,g in combinations(R,2):
            q = hull([0,t,g])
            B = [[0]*i+q for i in range(3)]
            pivot,P = kernel(B, [[J(f,t) for f in B], [J(f,g) for f in B]])
            u = affine([x for x in R if x not in (t,g)], P)[0][0]
            assert u, (p,R,t,g)
            both.append((pivot,u))
        for t in R:
            for a in (x for x in R if x != t):
                q = hull([0,t])
                B = [[0]*i+q for i in range(4)]
                m = (l-a)*J(K,a)*inv(h) % p
                pivot,P = kernel(B, [[J(f,t) for f in B],
                    [(J([0]+f,a)-a*J(f,a)-m*ev(f,l)) % p for f in B]])
                F = affine([x for x in R if x != t],P)
                V = [f+[0] for f in F] + [[0]+f for f in F]
                for choice in combinations(range(len(V)),5):
                    u = det([V[i] for i in choice])
                    if u:
                        break
                else:
                    raise AssertionError((p,R,t,a,F))
                one.append((pivot,u))
    for a,s in permutations(S,2):
        q = hull([0,a,s])
        B = [[0]*i+q for i in range(3)]
        pivot,P = kernel(B, [[J(f,a) for f in B],
                            [J(antiderivative(f),a) for f in B]])
        u = next((v[0] for v in affine([x for x in S if x not in (a,s)],P)
                  if v[0]), 0)
        assert u, (p,a,s)
        last.append((pivot,u))
    return [(len(x),[prod(v)%p for v in zip(*x)]) for x in (both,one,last)]


def _one_active_saturated_pools(p, S, field, binary):
    from itertools import combinations

    inv, hull, ev, card, J, det, *_ = field
    add, mul, scale, _ = binary
    T = [0,*S]
    H = hull(T)
    L = {x: card(T,x) for x in S}
    Pprime = {x: prod(x-y for y in S if y != x) % p for x in S}
    pts, rank_ternary = _one_active_simplex_rank(p, inv, 8, (2,6), 43)

    def divide(f, t):
        g = [0]*(len(f)-1)
        for j in range(len(g)-1,-1,-1):
            g[j] = (f[j+1] + (t*g[j+1] if j+1 < len(g) else 0)) % p
        assert not (f[0]+t*g[0]) % p
        return g

    def dot(f, x):
        return sum(a*b for a,b in zip(f,x)) % p

    def rank_binary(forms, degree):
        pivots, factor = {}, 1
        for f,n in forms:
            assert len(f) == n+1
            for t in range(degree-n+1):
                v = [0]*t + f + [0]*(degree-n-t)
                for j in range(degree+1):
                    q = v[j]
                    if q:
                        if j in pivots:
                            v[j:] = [(a-q*b) % p for a,b in zip(v[j:],pivots[j])]
                        else:
                            pivots[j] = scale(v[j:],inv(q))
                            factor = factor*q % p
                            break
        assert len(pivots) == degree+1
        return factor

    def rank_rows(R, size):
        return [[(x, inv(prod(x-y for y in U if y != x) % p),
                  [y for y in U if y != x]) for x in U]
                for U in combinations(R,size)]

    zero, count, units = [[] for _ in range(5)], 0, [1,1,1]
    for a in S:
        w = {x: J(L[x],a) for x in S}
        G = {x: inv(w[x]*Pprime[x]) for x in S}
        D = [x for x in S if x != a]
        for tau,rho in permutations(D,2):
            Q = hull([x for x in T if x != tau])
            Qv = {x: ev(Q,x) for x in S}
            JQ = {x: J(Q,x) for x in S}
            R = [x for x in S if x not in (tau,rho)]
            cofs4 = rank_rows([x for x in S if x != rho],4)

            def profile(Z):
                bp = [[sum(G[x]*(x-tau)*(x-rho)*x**j*L[x][k] for x in Z) % p
                       for k in range(7)] for j in (0,1)]
                if len(Z) != len(S):
                    bp.append(L[a])
                ap = [f[-1] for f in bp]
                over = [divide(f,tau) for f in bp]
                jp = {x: [J(f,x) for f in bp] for x in S}
                jover = {x: [J(f,x) for f in over] for x in S}
                overval = {x: [ev(f,x) for f in over] for x in S}
                k = {x: [(u*JQ[x]-v) % p for u,v in zip(ap,jp[x])] for x in S}
                return bp, ap, jp, jover, overval, k, k[rho], jover[rho]

            def primitive(val, ap, e, b, Pv, JPover, K, add0, mul0, scale0):
                ac = mul0(val(ap),b)
                F = {x: add0(mul0(e,Pv[x]),scale0(ac,-Qv[x])) for x in S}
                JU = {x: add0(mul0(e,val(JPover[x])),scale0(mul0(b,val(K[x])),-1))
                      for x in S}
                return F, JU

            def four_cofactors(E, Ft, pp, ju, add0, mul0, scale0, empty):
                forms = []
                for cof in cofs4:
                    f = empty
                    for x,wgt,rest in cof:
                        t = scale0(ju[x],wgt)
                        for y in rest:
                            if y != tau:
                                t = mul0(t,pp[y])
                        f = add0(f,mul0(t,Ft if tau in rest else E))
                    forms.append(f)
                return forms

            bp, ap, JP, JPover, Pv, K, E, B = profile(S)
            if tau < rho:
                for l in (x for x in S if x not in (tau,rho)):
                    Ql = hull([x for x in T if x != l])
                    zero[0].append(det([[(u*J(Ql,x)-v) % p for u,v in zip(ap,JP[x])]
                                        for x in (tau,rho)]))
            zero[1].append(det([[(u*(JQ[x]-(a-tau)*Qv[tau]*int(x==tau))-v) % p
                                  for u,v in zip(ap,JP[x])] for x in (rho,tau)]))
            zero[2].append(det([E,B]))
            F, JU = primitive(lambda x:x, ap,E,B,Pv,JPover,K,add,mul,scale)
            assert JU[rho] == [0,0,0]
            Y = {x: scale(add(JU[x],scale(F[x],-(a-tau))),inv(x-tau)) for x in R}
            forms = []
            for cof in rank_rows(R,3):
                f = [0]*5
                for x,wgt,rest in cof:
                    t = scale(Y[x],wgt)
                    for y in rest:
                        t = mul(t,Pv[y])
                    f = add(f,t)
                forms.append((f,4))
            zero[3].append(rank_binary(forms,6))
            forms = [(f,6) for f in four_cofactors(E,F[tau],Pv,JU,add,mul,scale,[0]*7)]
            beta = add(mul(E,JPover[a]),scale(mul(ap,B),-JQ[a]))
            zero[4].append(rank_binary(forms+[(beta,2)],8))

            bp, ap, JP, JPover, Pv, K, E, B = profile(D)
            bp1 = [[((f[i-1] if i else 0)-f[-1]*H[i]) % p for i in range(7)]
                   for f in bp]
            JP1 = {x: [J(f,x) for f in bp1] for x in (tau,rho)}
            M = [(tau-rho)*G[tau], (tau-rho)*G[tau]*tau, 0]
            LT = [-sum((x-a)*(x-rho)*G[x]*x**j*inv(x*Pprime[x]) for x in D) *
                  inv((tau-a)*(tau-rho)) % p for j in (0,1)] + [0]

            def projected_seventh(x):
                return (dot(JP[tau],x)*dot(JP1[rho],x)-dot(JP[rho],x)*dot(JP1[tau],x)) % p

            e = [(E[(i+1)%3]*B[(i+2)%3]-E[(i+2)%3]*B[(i+1)%3]) % p
                 for i in range(3)]
            cross = projected_seventh(e)
            derivative = (projected_seventh([1,0,1])-projected_seventh([1,0,0])
                          -projected_seventh([0,0,1])) % p
            assert cross and derivative and not projected_seventh([0,0,1])
            rows = [[] for _ in range(7)]
            plus, times = lambda u,v:(u+v)%p, lambda u,v:u*v%p
            for x in pts:
                val = lambda f:dot(f,x)
                alpha, z, ja = val(ap), x[2], val(JP[a])
                E0, B0 = val(E), val(B)
                P0 = {y: val(Pv[y]) for y in S}
                F, JU = primitive(val,ap,E0,B0,P0,JPover,K,plus,times,times)
                assert not JU[rho]
                rows[0].append(projected_seventh(x))
                forms = four_cofactors(E0,F[tau],P0,JU,plus,times,times,0)
                for out,f in zip(rows[1:6],forms):
                    out.append(f)
                Ft, ja2 = F[tau], ja*ja % p
                diff = (Ft-E0*val(M)) % p
                bracket = (ja2*inv(Qv[tau])*Ft -
                           w[tau]*(alpha*z*JU[tau]+alpha*(ja-(a-tau)*z)*Ft)) % p
                raw = (bracket*diff - ja2*(tau-rho)*val(LT)*E0*Ft) % p
                rows[6].append(raw)
            r = rank_ternary([(f,2 if i == 0 else 6) for i,f in enumerate(rows)])
            units = [u*v % p for u,v in zip(units,(r,cross,derivative))]
            count += 1

    return ([len(z) for z in zero], [prod(z)%p for z in zero]), (count,43,units)


if '--physical-eleven-one-active' in __import__('sys').argv[1:]:
    shared = _dirk14_external_shared()
    for p,S,refunds,chronology in (
        (1237,[184,435,507,731,803,1054],
         [(15,[838,769,1124]),(90,[144,867,290]),(0,[])],
         [[1090,1220],[1096,337],[1003,606]]),
        (100279,[26138,39768,49844,50436,60512,74142],
         [(15,[71720,511,5022]),(90,[91481,84201,17156]),(540,[39925,92682,50134])],
         [[39478,1186],[51946,90823],[34239,81471]]),
    ):
        field, binary = shared["helpers"](p,S), shared["binary_ops"](p)
        got = _one_active_fifth_refunds(p,S,field,binary,shared["binary_resultant"])
        assert got == refunds
        print("one-active hidden fifth refunds:",p,*got)
        got = _one_active_chronology(p,S,field,binary)
        assert got == list(zip([60,120,30],chronology))
        print("saturated two-spare chronology:",p,got)
        if p == 100279:
            zero, nonzero = _one_active_saturated_pools(p,S,field,binary)
            assert zero == ([240,120,120,120,120],[40206,85072,15799,87926,33826])
            print("saturated one-active zero adjoint pools:",p,*zero)
            assert nonzero == (120,43,[74009,8613,1521])
            print("saturated one-active last measured nonzero adjoint:",p,*nonzero)


if '--physical-eleven-global-missing-singleton-retap' in __import__('sys').argv[1:]:
    for p, S, expect in (
        (1237, [184,435,507,731,803,1054], [939,33,226]),
        (100279, [26138,39768,49844,50436,60512,74142], [10991,21935,90037]),
    ):
        _,_,ev,_,_,_,_,_,_,G,W,_ = _physical_thirteen_clock_bank(p, S)
        D=[1,-27,225,-825,1485,-1287,429]
        assert len(set(S))==6 and 0 not in S and 1 not in S
        assert all(ev(D,x)==0 for x in S)
        vals=[(G[a]*W[y,x]-G[y]*W[a,x])%p for a,y,x in permutations(S,3)]
        assert len(vals)==120 and all(vals)
        result=[prod(G.values())%p,prod(W.values())%p,prod(vals)%p]
        assert result==expect
        print("globally missing cubic, pinned singleton retap:",p,120,result)


def _dirk14_rank_one_three_reads(p, S, provider):
    from itertools import combinations

    inv, hull, _, card, J, _, *_ = provider["helpers"](p,S)
    products, count = [1,1], 0
    for R in combinations(S,3):
        K = hull([0,*R])
        A = [J(K,x) for x in R]
        B = [J([0]+K,x) for x in R]
        ell = [(A[(i+1)%3]*B[(i+2)%3]-B[(i+1)%3]*A[(i+2)%3]) % p
               for i in range(3)]
        assert all(ell), (p,R)
        z = {x: inv(e*prod(x-y for y in R if y != x)) for x,e in zip(R,ell)}
        L = {x: card([0,*R],x) for x in R}
        test = sum(e*z[y]*J(L[y],x) for x,e in zip(R,ell) for y in R) % p
        assert test, (p,R)
        products = [u*v % p for u,v in zip(products, (prod(ell),test))]
        count += 1
    return count, products


if '--rank-one-three-passive-reads' in __import__('sys').argv[1:]:
    provider = _dirk14_external_shared()
    for p,S,expect in (
        (1237,[184,435,507,731,803,1054],[1068,172]),
        (100279,[26138,39768,49844,50436,60512,74142],[56369,18292]),
    ):
        result = _dirk14_rank_one_three_reads(p,S,provider)
        assert result == (20,expect)
        print("rank-one three passive reads:",p,*result)


if '--physical-eleven-seedless-a-last' in __import__('sys').argv[1:]:
    def seedless_a_last():
        from itertools import combinations
        shared = _dirk14_external_shared()
        for p, S, expected in (
            (1237, [184,435,507,731,803,1054], [157,567]),
            (100279, [26138,39768,49844,50436,60512,74142], [76850,34469]),
        ):
            inv, _, _, card, J, det, *_ = shared["helpers"](p,S)
            n, guards, result = 0, 1, 1
            for a in S:
                D = [x for x in S if x != a]
                den = {x:J(card([0,*S],x),a)*prod(x-y for y in S if y != x)%p for x in D}
                assert all(den.values())
                guards = guards*prod(den.values())%p
                for t,r in combinations(D,2):
                    A = [[sum(J(card([0,*D],x),v)*(x-t)*(x-r)*x**j*inv(den[x])
                              for x in D)%p for j in (0,1)] for v in (t,r)]
                    d = det(A)
                    assert d, (p,a,t,r)
                    result = result*d%p
                    n += 1
            assert (n,[guards,result]) == (60,expected)
            print("physical eleven, seedless old a last:",p,n,[guards,result])
    seedless_a_last()


if '--physical-eleven-fifth-only-two-raws' in __import__('sys').argv[1:]:
    from itertools import combinations
    p = 100279
    S = [26138, 39768, 49844, 50436, 60512, 74142]
    inv, hull, _, card, J, det, *_ = helpers(p, S)
    tests = [[], []]
    guard = 1
    for R in combinations(S, 4):
        a0, a1 = [x for x in S if x not in R]
        K = hull([0, *R])
        z = {x: J(K, x) * inv((x-a0)*(x-a1) % p) % p for x in R}
        assert all(z.values())
        guard = guard * prod(J(K, x) for x in R) % p
        for a in (a0, a1):
            for T in combinations(R, 3):
                L = {x: card([0, a, *T], x) for x in [a, *T]}
                for x, y in combinations(T, 2):
                    Q = hull([0, x, y])
                    qx, qy = J(Q, x), J(Q, y)
                    cross = (qx*z[y]-qy*z[x]) % p
                    assert qx*qy and cross
                    tests[0].append((cross, qx*qy))
                for x in T:
                    Q = hull([0, a, x])
                    qa, qx = J(Q, a), J(Q, x)
                    assert qa*qx
                    m = {a:qa*inv(qx)*z[x] % p, **{t:z[t] for t in T}}
                    jfit = {t:sum(J(L[y], t)*m[y] for y in [a, *T]) % p for t in T}
                    cross = det([[z[t], t*z[t] % p, jfit[t]] for t in T]) % p
                    assert cross
                    tests[1].append((cross, qa*qx))

    out = [len(v) for v in tests], [[prod(t) % p for t in zip(*v)] for v in tests]
    assert out == ([360, 360], [[86886, 62866], [72881, 62866]])
    assert guard == 22445
    print("one-active fifth-only, two early raw clocks:", p, guard, *out)


def _seedless_twelve_checks(p, S):
    from itertools import combinations, permutations

    inv, hull, _, card, J, det, *_ = helpers(p, S)
    ans = [[], [], [], []]
    degree = 6
    pts = [(x, y, 1) for x in range(degree+1) for y in range(degree+1-x)]
    shifts = {k: [[x**i*y**j % p for x,y,_ in pts]
                 for i in range(degree-k+1) for j in range(degree-k-i+1)]
              for k in (3,4)}
    quads = list(combinations(range(5),4))

    def rank25(forms):
        pivots, product = [], 1
        for j,F in enumerate(forms):
            for shift in shifts[3 if j == 10 else 4]:
                V = [x*y % p for x,y in zip(F,shift)]
                for k,W in pivots:
                    if V[k]:
                        r = V[k]
                        V = [(x-r*y) % p for x,y in zip(V,W)]
                i = next((i for i,x in enumerate(V) if x),None)
                if i is not None:
                    t = V[i]
                    product = product*t % p
                    it = inv(t)
                    pivots.append((i,[x*it % p for x in V]))
        assert len(pivots) == 25
        return product

    for a in S:
        D = [x for x in S if x != a]
        KD = hull([0,*D])
        phi = [J(KD,x) for x in D]
        assert all(phi)
        L = [card([0,*D],x) for x in D]
        M = [[J(f,x) for f in L] for x in D]
        den = [J(card([0,*S],x),a)*prod(x-y for y in S if y!=x) % p for x in D]
        assert all(den)
        Pden = prod(den) % p

        def j(f,x):
            return sum(i*y for i,y in zip(M[x],f)) % p

        def aff_cols(T,mask):
            return [[mask(x)*x**k*inv(den[i]) % p if i not in T else 0
                     for i,x in enumerate(D)] for k in (0,1)]

        def times(f,m):
            return [x*y % p for x,y in zip(f,m)]

        for T in combinations(range(5),3):
            A,B = aff_cols(T,lambda x:prod(x-D[i] for i in T))
            d = det([[phi[x],j(A,x),j(B,x)] for x in T]) % p
            assert d
            ans[0].append((d,Pden,prod(phi[i] for i in T)))

        for u,v in combinations(range(5),2):
            for t in (i for i in range(5) if i not in (u,v)):
                F = [*aff_cols((u,v,t),lambda x:(x-D[u])*(x-D[v])),
                     [int(x==t) for x in range(5)]]
                H = [times(f,[x-a for x in D]) for f in F]
                d = det([[j(f,u) for f in F],[j(f,v) for f in F],
                         [phi[v]*j(h,u)-phi[u]*j(h,v) for h in H]]) % p
                assert d
                ans[1].append((d,Pden,phi[u]*phi[v]))

        for u,v,t in permutations(range(5),3):
            F = [*aff_cols((v,t),lambda x:x-D[u]),
                 [int(x==v) for x in range(5)],[int(x==t) for x in range(5)]]
            H = [times(f,[(x-a)*(x-D[v]) for x in D]) for f in F]
            R = [[j(f,u) for f in F],[j(times(f,D),u) for f in F],
                 [(phi[v]*j(h,u)-phi[u]*j(h,v)) % p for h in H]]
            cof = [(-1)**i*det([row[:i]+row[i+1:] for row in R]) % p
                   for i in range(4)]
            r = next((x for x in cof if x),0)
            assert r
            Q = [sum(c*h[i] for c,h in zip(cof,H)) % p for i in range(5)]
            d = det([[Q[x],D[x]*Q[x] % p,(phi[u]*j(Q,x)-j(Q,u)*phi[x]) % p]
                     for x in range(5) if x not in (u,v)]) % p
            assert d
            ans[2].append((d,r,Pden,phi[u]*phi[v]))

        for u,v in permutations(range(5),2):
            q1 = [(x-D[u]) % p for x in D]
            q2 = [(x-D[u])*(x-D[v]) % p for x in D]
            R = [[M[u][i]*q1[i] % p for i in range(5)],
                 [(phi[v]*M[u][i]-phi[u]*M[v][i])*q2[i] % p for i in range(5)]]
            assert all(row[u] == 0 for row in R)
            E = next((E for E in combinations(range(5),2)
                      if det([[row[i] for i in E] for row in R]) % p),None)
            assert E
            I = [i for i in range(5) if i not in E]
            pivot = det([[row[x] for x in E] for row in R]) % p
            B = [[int(j==i) for j in range(5)] for i in I]
            for bidx,c in enumerate(I):
                for k,e in enumerate(E):
                    B[bidx][e] = det([[-row[c] if i==k else row[x]
                                   for i,x in enumerate(E)] for row in R])*inv(pivot) % p
                assert all(not sum(x*y for x,y in zip(row,B[bidx])) % p for row in R)
                if c == u:
                    assert B[bidx] == [int(i==u) for i in range(5)]
            Q = [i for i in range(5) if i not in (u,v)]
            forms = [[0]*len(pts) for _ in range(11)]
            for n,xyz in enumerate(pts):
                f = [sum(x*b[i] for x,b in zip(xyz,B)) % p for i in range(5)]
                for k,m in enumerate((f,times(f,D))):
                    for i,T in enumerate(quads):
                        forms[5*k+i][n] = det([[f[x],f[x]*D[x] % p,
                                              f[x]*D[x]**2 % p,j(m,x)]
                                             for x in T]) % p
                h = times(f,q2)
                forms[10][n] = det([[h[x],D[x]*h[x] % p,
                                      (phi[u]*j(h,x)-j(h,u)*phi[x]) % p]
                                     for x in Q]) % p
            ans[3].append((rank25(forms),pivot,phi[u]*phi[v]))

    return [len(v) for v in ans],[[prod(row) % p for row in zip(*v)] for v in ans]


if '--physical-twelve-saturated-seedless-old-current' in __import__('sys').argv[1:]:
    for p,S,want in (
        (1237,[184,435,507,731,803,1054],
         [[68,900,878],[873,27,233],[207,613,729,1098],[793,928,1103]]),
        (100279,[26138,39768,49844,50436,60512,74142],
         [[4202,71980,14100],[20285,35149,57022],[33817,69351,14921,62188],
          [16029,92874,44264]]),
    ):
        receipt = _seedless_twelve_checks(p,S)
        assert receipt == ([60,180,360,120],want)
        print("physical twelve, saturated seedless old current:",p,*receipt)


def _fifth_only_fourth_seed(p,S):
    from itertools import combinations

    inv, hull, _, card, J, det, *_ = helpers(p,S)
    tests, guard = [], 1
    for R in combinations(S,4):
        r,s = [x for x in S if x not in R]
        K = hull([0,*R])
        z = {x:J(K,x)*inv((x-r)*(x-s) % p) % p for x in R}
        assert all(z.values())
        guard = guard*prod(J(K,x) for x in R) % p
        for T in combinations(R,3):
            t = next(x for x in R if x not in T)
            L = {x:card([0,t,*T],x) for x in [t,*T]}
            for x in T:
                Q = hull([0,t,x])
                qt,qx = J(Q,t),J(Q,x)
                assert qt*qx
                f = {t:qt*inv(qx)*z[x] % p, **{y:z[y] for y in T}}
                Jf = {y:sum(J(L[w],y)*f[w] for w in [t,*T]) % p for y in T}
                d = det([[z[y],y*z[y] % p,Jf[y]] for y in T]) % p
                assert d
                tests.append((d,qt*qx))
    return len(tests),guard,[prod(x) % p for x in zip(*tests)]


if '--fifth-only-fourth-seed' in __import__('sys').argv[1:]:
    for p,S in (
        (1237,[184,435,507,731,803,1054]),
        (100279,[26138,39768,49844,50436,60512,74142]),
    ):
        got = _fifth_only_fourth_seed(p,S)
        assert got == ((180,330,[680,830]) if p==1237 else (180,22445,[28802,83101]))
        print("four-read fifth-only refund, additional t in R:",p,*got)


if '--physical-twelve-one-active-crossed-primitives' in __import__('sys').argv[1:]:
    p,clock_guards,profile_guards,inverse_guards,counts,norms = _physical_twelve_crossed_receipt
    print("physical twelve one active, crossed-clock and profile guards:",
          p,clock_guards,profile_guards,inverse_guards)
    print("physical twelve one active, crossed primitives:",p,counts,norms)


def _late_one_active_seedless(p,S,one_late):
    shared=_dirk14_external_shared()
    inv,hull,ev,card,J,*_=shared["helpers"](p,S)
    bw={t:J(card([0,*S,1],t),1) for t in S}
    count=0; products=[1,1]
    roles=permutations(S,2) if one_late else ((a,None) for a in S)
    for a,x in roles:
        D=[t for t in S if t!=a]
        K=hull([0,*D]); I=[1-t for t in D]
        den={t:bw[t]*prod(t-u for u in D if u!=t)*J(K,t)%p for t in D if t!=x}
        guard=prod(den.values())%p
        assert guard
        target=sum((1 if x is None else x-t)*ev(card([0,*I],1-t),1-a)*inv(v)
                   for t,v in den.items())%p
        assert target,(p,a,x)
        products=[products[0]*guard%p,products[1]*target%p]
        count+=1
    return count,products


if '--physical-thirteen-fourteen-one-active' in __import__('sys').argv[1:]:
    splits = ((1237,[184,435,507,731,803,1054]),(100279,[26138,39768,49844,50436,60512,74142]))
    for (p,S),want in zip(splits,([1032,1225],[69510,73150])):
        count,products=_late_one_active_seedless(p,S,True)
        assert count==30 and products==want
        print("four pairs seedless, omitted seed cofactor:",p,count,products)
    p,counts,products=_late_one_active_receipts[13]
    print("four pairs seeded, full projected norms:",p,counts,products)
    for (p,S),want in zip(splits,([737,205],[84923,45362])):
        count,products=_late_one_active_seedless(p,S,False)
        assert count==6 and products==want
        print("no-late one active, seedless cofactor:",p,count,products)
    p,profile,inverses,deflation,count,products=_late_one_active_receipts[14]
    print("no-late one active, shared profile and deflation guards:",p,profile,inverses,deflation)
    print("no-late one active, two padded seeded cuts:",p,count,products)
