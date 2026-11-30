"""Exact ingress for the rank-preserving endpoint-corrected size-six mode."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'erk12-beta-no-literal-e-quadratic-starter'))
from quad_early import *


def early():
    x,y,d,e=map(Q,['19/20','3/5','3/20','9/10'])
    R=nod([Q(0),Q(0),Q(1)])
    U=xy(mul(R,[21,-59,36]),Q(1,180)); V=xy(mul(R,[0,-2,3]),Q(1,90))
    L=add(xy(U,ev(deriv(V),x)),xy(V,-ev(deriv(U),x)))
    assert ev(L,x) and ev(L,y)
    rho=ev(L,y)/ev(L,x)
    S=[([0]*i+R+[0]*(3-i))for i in range(4)]
    dr=lambda pols,c:[ev(deriv(a),c)for a in pols]
    wx,wy=dr(S,x),dr(S,y)
    M=[wx[:2],wy[:2]]
    a,piv=exact_solve(M,[-wx[2],-wy[2]],2); assert all(piv)
    P0=add(lin(S[:2],a),S[2]);a,_=exact_solve(M,[-wx[3],-wy[3]],2)
    P1=add(lin(S[:2],a),S[3]);a,_=exact_solve(M,[1,rho],2)
    P2=lin(S[:2],a)
    Ps=[P0,P1,P2];D=dr(Ps,d)
    if not D[0]:Ps[0],Ps[1]=Ps[1],Ps[0];D=dr(Ps,d)
    assert D[0] and dr(Ps,x)==[0,0,1] and dr(Ps,y)==[0,0,rho]
    assert all(ev(p,0)==ev(p,1)==ev(deriv(p),0)==0 for p in Ps)
    j=list(map(Q,['-1/132','5/33','-10/11','25/11','-5/2','1']))
    k=[Q(0)]+j;h=mul(k,[-1,1]);
    assert all(sum(v/Q(i+s+1)for s,v in enumerate(h))==0 for i in range(5))
    Comp=lambda p:[v*e**i for i,v in enumerate(p)]
    kn=Comp(k)
    pts=[x,y,d];N=nod([Q(0),*pts]);L=[]
    for i,a in enumerate(pts):
        lp=nod([b for j,b in enumerate(pts)if j!=i]);L.append(xy(lp,1/ev(lp,a)))
    F1=add(xy(L[0],ev(h,e*x)),xy(L[1],ev(h,e*y)/rho));F0=xy(L[2],ev(h,e*d));
    assert all(ev(h,e*t)for t in pts)
    A1=[add(xy(L[0],(e*x-1)*ev(p,x)),xy(L[1],(e*y-1)*ev(p,y)/rho))for p in Ps]
    A0=[xy(L[2],(e*d-1)*ev(p,d))for p in Ps]
    def solve_quot(F,A,PP):
        out=[]
        for a,p in zip(A,PP,strict=True):
            q,r=pdiv(add(mul(F,p),xy(mul(kn,a),-1)),N);assert not any(r)
            out.append(q)
        return out
    S0=solve_quot(F0,A0,Ps);S1=solve_quot(F1,A1,Ps)
    dif=lambda a,b:add(a,xy(b,-1))
    g0=dif(xy(S0[1],D[0]),xy(S0[0],D[1]));g1=dif(xy(S1[1],D[0]),xy(S1[0],D[1]))
    t0=dif(xy(S0[2],D[0]),xy(S0[0],D[2]))
    t1=add(dif(xy(S1[2],D[0]),xy(S1[0],D[2])),S0[0]);t2=S1[0]
    J=add(dif(mul(t0,mul(g1,g1)),mul(t1,mul(g0,g1))),mul(t2,mul(g0,g0)))
    u=ibro(J,Q('26378/100000'),Q('26380/100000'),239)
    assert ev(deriv(J),u).sign()and ev(g1,u).sign()
    sig=-ev(g0,u)/ev(g1,u);assert sig.sign()
    fn=add(F1,xy(F0,1/sig));F=[a/e**i for i,a in enumerate(fn)]
    H=lambda x:ev(h,x)/ev(F,x)
    assert F[-1].sign()and (F[1]*F[1]-4*F[0]*F[2]).sign()==-1
    assert all(contains0(H(I(e*t))-r)for t,r in zip(pts,[1,rho,sig],strict=True))
    assert all(contains0(ev(p,u))for p in (add(g0,xy(g1,sig)),add(add(t0,xy(t1,sig)),xy(t2,sig*sig))))
    Wd=[*D[:2],D[2]-sig];H_u=H(e*u);assert H_u.sign()
    Wu=dr(Ps,u);Wu[2]-=H_u
    w=cross(Wd,Wu);assert any(t.sign()for t in w)
    PP=lin([add(a,xy(b,sig))for a,b in zip(S0,S1,strict=True)],w)
    T,rm=pdiv(PP,[-u,I(1)]);assert all(contains0(t)for t in rm)
    v=ibro(T,Q('71595/100000'),Q('71599/100000'),201)
    assert ev(deriv(T),v).sign()
    Wv=dr(Ps,v);Wv[2]-=H(e*v);assert dot(Wv,w).sign()
    assert ev(j,Q(1,2))==0
    refs=[ibro(j,Q(a,10000),Q(b,10000),210)for a,b in [(848,850),(2655,2657),(7344,7345),(9150,9152)]]
    refs.insert(2,I(Q(1,2)))
    assert all(ev(deriv(j),r).sign()for r in refs)
    site=[I(0),*[I(e*t)for t in pts],e*u,e*v,I(1)]
    guard=site+[I(e)]+refs
    assert all((a-b).sign()for i,a in enumerate(guard)for b in guard[:i])
    assert all(H(a).sign()for a in site[1:-1])
    print('Exact terminal-mode real u, v, sigma, s_u:',u.show(),v.show(),sig.show(),H_u.show(),flush=True)
    print('Strict complex-conjugate quadratic poles:',[a.show()for a in F],flush=True)
    return dict(x=x,y=y,d=d,u=u,v=v,e=e,rho=rho,clk=site,h=h,k=k,F=F,H=H,L=L,J=j,refs=refs)


def physical(P):
    A,dec,eta,BB=old(P);A=[list(map(I,a))for a in A];z=I(0)
    e=P['e'];x,y,d,u,v=P['clk'][1:6];H=P['H'];L=P['L']
    K=lambda c:ev(P['k'],c)/ev(P['F'],c)
    def base(t):
        return [sum(a*t**(j+1)for j,a in enumerate(w[:5]))+w[5]*H(t)for w in zip(*dec,strict=True)]
    assert all(contains0(a-b)for a,b in zip(base(x),A[7]+[z,z],strict=True))
    assert all(contains0(a-b)for a,b in zip(base(y),A[8]+[z],strict=True))
    A.append(base(d));G=shape(A,T6)
    def ap_for(t):
        n=size(t)
        lapse=[(w**n/n-dot(A[j],G[t][:j]))/K(w)for j,w in enumerate((x,y,d),7)]
        return [sum(w*a[k]for w,a in zip(lapse,L,strict=True))/e**k for k in range(3)]
    gauges={t:ap_for(t)for t in G}
    assert any(ev(g,I(1)).sign()for g in gauges.values())
    want=lambda t,c:c**size(t)/size(t)-K(c)*ev(gauges[t],c)
    def row(q,A):
        G=shape(A,T6);w=[want(t,q)for t in G];v,ps=solve_rect(list(G.values()),w,len(A))
        assert all(I.box(h).sign()for h in ps) and all(contains0(dot(v,a)-u)for a,u in zip(G.values(),w,strict=True))
        return list(map(I.box,v))
    A.append(row(u,A));A.append(row(v,A));G=shape(A,T6)
    _,ps=solve_rect(list(G.values()),[z]*37,12)
    assert all(I.box(v).sign()for v in ps)
    for c in P['refs']:
        ar=row(c,A)
        assert all(contains0(dot(ar,w)-c**size(t)/size(t))for t,w in G.items())
    print('True prefix V6 ranks 10,11,12; 185 physical virtual B6 reference inputs; nonzero size-six pole coefficient.',flush=True)
    return A,row,gauges

if __name__=='__main__':
    P=early();physical(P)
