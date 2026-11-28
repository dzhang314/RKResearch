#!/usr/bin/env python3
from flint_rational import *
from itertools import combinations
from star_core import strip,deg
h,d,u=map(Rat,C.gens());m=1+h;a=-h;b=h
L3=[Z,-3*m*m/5,Z,Rat(1)]
L4=[3*m**4/35,Z,-6*m*m/7,Z,Rat(1)]
l4=lambda x:ev(L4,x)
kap=lambda w:1+2*w-w*w
dp=lambda w:-2+w+4*w*w-w**3
q=lambda w:-kap(w)*(4*w**3-12*w*w+3*w+2)/dp(w)
def interp(xs,ys):
    res=[]
    for i,x in enumerate(xs):
        P=[ys[i]]
        for j,y in enumerate(xs):
            if i!=j:P=scal(mul(P,[-y,Rat(1)]),1/(x-y))
        res=add(res,P)
    return res
def tr(D,A):
    return ((10-5*m/3)*top(D,3)+(10-10*m/9)*top(D,1)/m**2
           -35*((6-m)*top(A,0)+m*m*(6-5*m/3)*top(A,2))/(12*m**4))
def det(A,B,C):
    a,b,c=A;d,e,f=B;g,h,i=C
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def setup(lr,want_separated=False,constant=False,want_pure=False):
    v=b-d
    if lr=='A2':y,rd,ry,extra=2*d-h,kap(v)/2,q(v)/2,(3*v-2,dp(v))
    elif lr=='A3':y,rd,ry,extra=(h+d)/2,q(v/2)/2,kap(v/2)/2,(3*v/2-2,dp(v/2))
    else:y,rd,ry,extra=2*h-d-2,kap(v)/2,kap(v)/2,(v-1,v-2)
    x,z=a+u,a+2*u; gx,gz=kap(u)/2,q(u)/2
    fa,fd=ev(L3,a)/l4(a),ev(L3,d)/l4(d);f=[fa] if constant else interp((a,d),(fa,fd))
    D=mul([-a,Rat(1)],[-d,Rat(1)]);N,R=divide(add(L3,scal(mul(f,L4),-1)),D)
    if constant:
        assert not ev(R,a) and not (ev(R,d)-(fd-fa)*l4(d))
    else:assert not R
    M=interp((b,y),(2*ev(N,b),ev(N,y)/ry))
    Ln,Ld=gx*ev(M,x),ev(N,x)
    F=interp((a,x,z),(2*l4(a),l4(x)/gx,l4(z)/gz))
    T=interp((a,x,z),(Rat(1)/2,gx,gz))
    G=gz*ev(M,z)*Ld-Ln*ev(N,z)
    # A row is (intercept, true J coefficient, independent mu coefficient, independent J coefficient).
    rows=[(Ln*ev(F,s)-Ld*l4(s)/r,Ln*r-Ld*ev(T,s),Ld*r,-Ld*ev(T,s)) for s,r in ((b,Rat(1)/2),(y,ry),(d,rd))]
    Tr0=Ld*tr(mul(D,M),[])+Ln*tr(mul(f,F),F);TrJ=-Ld*tr(mul(f,T),T)
    rows.append((Tr0,TrJ,Z,TrJ))
    S=(x,z,b,y)
    raw=(h,m,d-a,b-d,l4(a),l4(d),u,3*u-2,dp(u),gx,gz,rd,ry,*extra,Ln,
         *(x-y for x,y in combinations(S,2)),*(s-e for s in S for e in (a,d)),*(ev(N,s) for s in S))
    gu=tuple(v.n for v in (raw+(ev(L3,a),) if constant else raw));assert all(gu)
    def req(P):
        assert strip(P.d,gu).is_constant(),P.d
        return strip(P.n,gu)
    E=[('G',req(G))]
    for (i,R),(j,S) in combinations(enumerate(rows),2):
        a0,a1,*_=R;b0,b1,*_=S
        if P:=a0*b1-a1*b0:E.append((str(i)+str(j),req(P)))
    if want_separated:
        for (i,R),(j,S),(k,T1) in combinations(enumerate(rows),3):
            P=det(*[(a,c,d) for a,b,c,d in (R,S,T1)])
            if P:E.append((str(i)+str(j)+str(k),req(P)))
    if want_pure:
        pure=[(ev(F,s),-ev(T,s),r,l4(s)/r) for s,r in ((b,Rat(1)/2),(y,ry),(d,rd))]
        base=det(*[p[:3] for p in pure])
        adj=[det(*[p[:i]+(p[3],)+p[i+1:3] for p in pure]) for i in range(3)]
        Wr=base*adj[2]-adj[0]*adj[1]
        Bz=adj[0]*ev(N,z)-base*gz*ev(M,z)
        Cx=adj[0]*ev(N,x)-base*gx*ev(M,x)
        E.extend((k,req(P)) for k,P in [('P',Wr),('Z',Bz),('X',Cx)] if P)
    return E,gu,req(fa-fd)
if __name__=='__main__':
    import sys
    for ph in sys.argv[1:] or ('S','A3','A2'):
        E,gu,F=setup(ph,True)
        print(ph,[(k,deg(A),len(A.to_dict())) for k,A in E],'constant F',deg(F),flush=True)
