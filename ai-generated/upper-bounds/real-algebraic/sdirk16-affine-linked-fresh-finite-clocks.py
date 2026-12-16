#!/usr/bin/env python3
"""Pilot uniform y-projection nonidentity in the regular fresh-terminal chart."""
assert __debug__
from pathlib import Path
from runpy import run_path
provider=Path(__file__).resolve().with_name("sdirk16-affine-linked-terminal-one-old-a-exclusion.py")
model_provider=run_path(str(provider))
u,_,Ball,link=model_provider["setup"](3584)
one,zero,sep,margin,peval,hull,M,mu,add,mul,sub,scale,quo,cover,tighten=(
 u[k]for k in("one","zero","sep","margin","peval","hull","M","mu","add","mul","sub","scale","quo","cover","tighten"))
def syl(A,B):
 n,m=len(A)-1,len(B)-1
 return link["numeric_det"]([[zero]*i+P[::-1]+[zero]*(k-i-1)
                             for P,k in ((A,m),(B,n))for i in range(k)])
def itp(n,fn,grid=None):
 t,h=(-127*one/64,one/4) if grid is None else grid
 D=[fn(t+j*h)for j in range(n+1)]
 out=[zero];F=[one]
 for j in range(n+1):
    out=add(out,scale(F,D[0]))
    if j<n:
      D=[(b-a)/(j+1)for a,b in zip(D,D[1:])]
      F=mul(F,[-(t+j*h)/h,one/h])
 return out

def rows_fixed(a):
 b=2*a-one
 old=[one,a,b];Q=hull(old)
 K,C=u["ap"]["old_data"](a)
 f=mu(K);gamma=sep(K[2]*(C[1]+one/3))
 q0,q1,q2,q3=[M([zero]*i+Q)for i in range(4)]
 bb=[q2,-q1];l=[-q1,q0];cc=[q3,-q2]
 OM=add(mul(bb,bb),mul(l,cc))
 seed=[]
 for i,xx in enumerate(old):
    P=hull(old[:i]+old[i+1:])
    seed.append(scale(P,one/sep(peval(K,xx)*peval(P,xx))))
 def model(R):
    F=add(*(scale(P,peval(R,x))for P,x in zip(seed,old)))
    U=scale(quo(sub(mul(K,F),R),Q),one/gamma)
    return sub(mul(C,U),F),U
 B,U=model([zero,zero]+[v/(i+2)for i,v in enumerate(K)])
 BX=add(B,[zero,one])
 BR,UR=map(list,zip(*(model(u[i])for i in ("R0","R1","R2"))))
 BR,UR=list(map(list,zip(*BR))),list(map(list,zip(*UR)))
 def mh(P,xv):
    return add(*(scale(Q,xv**i)for i,Q in enumerate(P)))
 def once(y,j):
    b_y=add(bb,scale(l,y))
    z_n=sub(cc,scale(bb,y))
    sh=add(scale(b_y,y),z_n)
    nh=sub(z_n,scale(b_y,y+2))
    B2=mul(b_y,b_y);Z2=mul(z_n,z_n);BZ=mul(b_y,z_n)
    fy=peval(f,y);cy=peval(C,y)
    N=add(scale(add(scale(B2,K[0]),scale(BZ,K[1]),scale(Z2,K[2])),cy),scale(OM,fy))
    W=sub(scale(add(scale(B2,f[1]+y*f[2]+y*y*f[3]),
                    scale(BZ,f[2]+y*f[3]),scale(Z2,f[3])),cy),
          scale(add(scale(mul(l,b_y),cy),scale(OM,C[1])),fy))
    LX=add(scale(b_y,BX[1]),scale(sh,BX[2]))
    HX=add(scale(b_y,y+U[0]),scale(z_n,U[1]),scale(nh,peval(BX,y)))
    LR=add(mul(BR[1],b_y),mul(BR[2],sh))
    HR=add(mul(UR[0],b_y),mul(UR[1],z_n),mul(nh,mh(BR,y)))
    X=add(mul(LX,N),mul(HX,W))
    G=sub(mul(LX,HR),mul(HX,LR))
    tau=old[j];Qt=hull(old[:j]+old[j+1:])
    nt=cy*(K[1]+K[2]*(y+tau))-gamma*peval(Qt,y)
    def endpoint(T):
      b0=q2-T*q1;l0=T*q0-q1;c0=q3-T*q2
      B=[b0,l0];F=add([-c0,b0],scale(B,tau))
      P=add(scale(mul(Q,F),nt),scale(mul(Qt,add(F,mul([y,-one],B))),peval(K,tau)*cy))
      return M(mul([-T,one],mu(P)))
    e0,e1,e2=[endpoint(i*one)for i in range(3)]
    r=(e2-2*e1+e0)/2
    assert len(X)==4 and len(G)==5
    return [e0,e1-e0-r,r],X,G

 return once


def terminal_minors(A,j):
    old=[one,A,2*A-one];tau=old[j]
    Qt=hull(old[:j]+old[j+1:]);Q=mul(Qt,[-tau,one])
    q0,q1,q2,q3=[M([zero]*k+Q)for k in range(4)]
    l=[-q1,q0];b=[q2,-q1];c=[q3,-q2]
    J=[]
    for k in range(3):
        F=mu([zero]*k+Qt)
        J.append([M([zero]+F),-M(F)])
    A0,A1,A2=J
    return add(mul(l,A1),mul(b,A0)),add(mul(l,A2),mul(c,A0)),sub(mul(b,A2),mul(c,A1))
def root(P):
    sep(P[-1])
    return [tighten(P,A) or A for A in cover(P,140)]
quo=u["quo"]
def cross(a,b):
 return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
def dot(a,b):
 return sum(x*y for x,y in zip(a,b))
def col(A,j):
 return list(zip(*terminal_minors(A,j)))
def proj(A,j):
 X,Y,Z=col(A,j)
 return dot(cross(X,Y),Z)
def check(A,j):
 F,G,H=col(A,j)
 lists=[cross(F,G),cross(F,H),cross(G,H)]
 r=max(lists,key=lambda x:max(margin(v)for v in x))
 assert max(margin(v)for v in r)
 m,v,w=r
 old=[one,A,2*A-one];tau=old[j]
 d=tau*w-v;yh=m+tau*v
 k,c=u["ap"]["old_data"](A)
 g=sep(k[2]*(c[1]+one/3))
 ch=c[0]*d+c[1]*yh
 P=ch*((k[1]+tau*k[2])*d+k[2]*yh)
 i,jj=old[:j]+old[j+1:]
 P-=g*(yh-i*d)*(yh-jj*d)
 P-=peval(k,tau)*w*ch
 return P,d,yh


def leading_bank():
    from sympy import Poly, symbols, cancel, expand, integrate, interpolate
    a,x,T=symbols("a X T")
    b=2*a-1
    old=(1,a,b)
    D=a**3-7*a*a+10*a-2
    S=a*a-4*a+2
    e=4*a**3-24*a*a+39*a-17
    h=3*a-5
    H=(a-3)*(a-2)**2*(a-1)**3
    K=expand(-1+2*x-x*x/2-h*(x-1)*(x-a)/D)
    J=lambda P:integrate(P,x)
    Kp=Poly(K,x)
    t=2*Kp.nth(2)/3-1
    C=1+Kp.nth(1)+t+t*(x-1)/(2*K.subs(x,a))+2*Kp.nth(2)*x/3
    gamma=H/(3*S*D**2)
    Kn=cancel(2*D*K)
    Cn=cancel(3*S*D*C)
    fn=expand(J(Kn)-Kn)
    Q=(x-1)*(x-a)*(x-b)
    PX=Poly(h*(x*x-2*(a+1)*x)+4*a**3-18*a*a+26*a-12,x)
    ell0,bb0=symbols("ell bb")
    coeff=[]
    for i in range(5):
        R=x**i
        F=interpolate([(z,cancel(R.subs(x,z)/K.subs(x,z))) for z in old],x)
        U=cancel((K*F-R)/Q)
        B=Poly(cancel((2*H*e/D)*(C*U/gamma-F)),x)
        expr=(ell0*(PX.nth(2)*B.nth(0)-B.nth(2)*PX.nth(0)+4*e*B.nth(2))
              +bb0*(PX.nth(1)*B.nth(2)-B.nth(1)*PX.nth(2)))
        L=Poly(cancel(expr/e),ell0,bb0,a)
        assert L.degree(a)<=6
        coeff.append([L.as_expr().coeff(v) for v in (ell0,bb0)])
    m=symbols("m0:9")
    def fm(P,j=0):
        return sum(c*m[i+j] for (i,),c in Poly(P,x).terms())
    def dt(P):
        F=J(P)-P
        return fm(F,1)-T*fm(F)
    q0,q1,q2,q3=[fm(Q,j) for j in range(4)]
    ell=T*q0-q1
    bt=q2-T*q1
    c0=q3-T*q2
    nr=[];kr=[]
    for j,tau in enumerate(old):
        Qt=cancel(Q/(x-tau))
        b0=bt+tau*ell
        scale0=(D,D*S,S)[j]
        kt=cancel(Kn.subs(x,tau)/scale0)
        n2=cancel(-3*S*D*Poly(fn,x).nth(3)/scale0)
        E2=Poly(expand(n2*(b0*dt(x*Q)+(-c0+tau*bt)*dt(Q))+
                       kt*Poly(Cn,x).nth(1)*(ell*dt(Q)+b0*dt(Qt))),T,a)
        assert E2.degree(T)==2 and E2.degree(a)==(9,7,10)[j]
        nr.append(n2);kr.append(kt)
    def enc(P):
        return [int(c.p)*one/int(c.q) for c in reversed(Poly(P,a,domain="QQ").all_coeffs())]
    return [[enc(v) for v in B] for B in coeff],[enc(z) for z in nr],[enc(z) for z in kr],enc(Poly(Cn,x).nth(1))


def guard_old():
    fixed=rows_fixed(zero)
    for j in range(3):
        def fn(y,k):
            P,X,G=fixed(y,j)
            return syl(P,X if k==1 else G)
        A=itp(18,lambda y:fn(y,1));B=itp(16,lambda y:fn(y,2))
        sep(A[-1]);sep(B[-1])
        assert margin(syl(A,B))>Ball.unit
    print("Sealed a=0 has coprime (18,16) projections for all three literal old penultimates.",flush=True)


def guard_terminal():
    counts=[]
    for j in range(3):
        P=itp((12,9,9)[j],lambda A:proj(A,j),(-127*one/32,one/2))
        roots=root(P)
        for A in roots:
            F,_,_=check(A,j)
            assert margin(F)>Ball.unit//(1<<21)
        counts.append(len(roots))
    assert counts==[6,5,5]
    print("Endpoint T-polynomial: 6+5+5 old-root boxes all cut by the homogeneous kernel read (>2^-21).",flush=True)


def guard_y():
    bank,nr,kr,cn1=leading_bank()
    def leading(alpha,j):
     old=[one,alpha,2*alpha-one];Qt=hull(old[:j]+old[j+1:]);Q=mul(Qt,[-old[j],one])
     q0,q1,q2,q3=[M([zero]*i+Q)for i in range(4)]
     el=[-q1,q0];bt=[q2,-q1];ct=[q3,-q2]
     b0=add(bt,scale(el,old[j]));cc=sub(scale(bt,old[j]),ct)
     def dv(P):
      F=mu(P)
      return [M([zero]+F),-M(F)]
     V=dv(Q);W=dv([zero]+Q);U=dv(Qt)
     O=add(scale(add(mul(b0,W),mul(cc,V)),peval(nr[j],alpha)),
           scale(add(mul(el,V),mul(b0,U)),peval(kr[j],alpha)*peval(cn1,alpha)))
     d0=[peval(hh[0],alpha)for hh in bank]
     d1=[peval(hh[1],alpha)for hh in bank]
     G=add(mul(el,[sum(t*x for t,x in zip(R,d0))for R in (u["R0"],u["R1"],u["R2"])]),
           mul(bt,[sum(t*x for t,x in zip(R,d1))for R in (u["R0"],u["R1"],u["R2"])]))
     return O,el,G
    counts=[]
    for j in range(3):
        row=[]
        for i in (1,2):
            def pp(A):
                E,ell,F=leading(A,j)
                return syl(E,(ell,F)[i-1])
            P=itp(((13,11,14),(43,37,46))[i-1][j],pp)
            sep(P[-1])
            az=root(P)
            row.append(len(az))
            for A in az:
                fixed=rows_fixed(A)
                margin_best=0
                for y0 in (zero,one,-one,2*one):
                    E,X,G=fixed(y0,j)
                    try:
                        d=syl(E,G)
                    except AssertionError:
                        continue
                    margin_best=max(margin_best,margin(d))
                    if margin_best>Ball.unit//(1<<22):
                        break
                assert margin_best>Ball.unit//(1<<22)
        counts.append(row)
    assert counts==[[7,15],[3,9],[6,20]]
    print("Fixed-a y-projection: 16+44 leading-coefficient root boxes all cut by rational probes (>2^-22).",flush=True)



# The small supports need padded resultants even when both rows vanish at an
# exact lifted clock. Unlike the large nonidentity probe, do not pivot here.
def prefix_syl(A,B):
    from functools import lru_cache
    n,m=len(A)-1,len(B)-1
    F=[[zero]*i+P[::-1]+[zero]*(k-i-1) for P,k in ((A,m),(B,n)) for i in range(k)]
    @lru_cache(None)
    def det(cols):
        if not cols:
            return one
        j=n+m-len(cols)
        return sum((-1)**k*F[j][i]*det(cols[:k]+cols[k+1:]) for k,i in enumerate(cols))
    return det(tuple(range(n+m)))

def prefix_dd(P,i,d):
 return sum(c*sum(i**k*d**(j-1-k) for k in range(j)) for j,c in enumerate(P[1:],1))
def prefix_rows(a,j,k):
 old=[one,a,2*a-one]
 i,ta,d=(old[l]for l in (j,k,3-j-k))
 Q=hull(old)
 Qi=hull([old[l]for l in range(3)if l!=j])
 U=[
  [2*a+2,4*a-12,3-a],
  [-16*a**3+47*a*a-50*a+16,18*a**3-54*a*a+60*a-18,-a**3],
  [-2*one,4*one,-one],
 ][j]
 def psi(F):
   P=mul(Q,F)
   return [M([zero]+P),-M(P)]
 def xi(F):
   P=mul([-ta,one],mu(mul([-i,one],F)))
   return [M([zero]+P),-M(P)]
 def lam(F):
   P=mu(mul([-i,one],F))
   hp=peval(P,d)
   hd=prefix_dd(P,i,d)
   return [peval(R,d)*hd-hp*prefix_dd(R,i,d)for R in (u[n] for n in ('R0','R1','R2'))]
 def wedge(X,Y):
   return sub(mul(X[0],Y[1]),mul(X[1],Y[0]))
 p,x,l=([f(U),f(Qi)]for f in (psi,xi,lam))
 return wedge(p,x),wedge(p,l),wedge(x,l),p,x,l

def prefix_endpoint(a,T,j,k,p,x,l):
 old=[one,a,2*a-one];i,ta,d=(old[t]for t in (j,k,3-j-k))
 Q=hull(old);Qt=hull([old[t]for t in range(3)if t!=k])
 D=a**3-7*a*a+10*a-2; S=a*a-4*a+2; H=(a-3)*(a-2)**2*(a-1)**3
 Kn=sub(scale([-2*one,4*one,-one],D),scale(hull(old[:2]),2*(3*a-5)))
 h0=Kn[2]-3*D;cs=3*S*D
 Cn=[cs+3*S*Kn[1]/2+S*h0+h0,S*Kn[2]-h0]
 rho=[S,one,D][j]
 row=max(([peval(P,T)for P in R]for R in (p,x,l)),key=lambda R:margin(R[1]))
 u,v=row
 eh=(Kn[2]+rho*[a-3,a**3,one][j])*v+rho*u
 yd=2*H*v-Cn[1]*eh
 yh=2*H*i*v+Cn[0]*eh
 cyh=Cn[0]*yd+Cn[1]*yh
 nt=cyh*((Kn[1]+ta*Kn[2])*yd+Kn[2]*yh)
 nt-=2*H*(Qt[0]*yd**2+Qt[1]*yd*yh+yh**2)
 q0,q1,q2,q3=[M([zero]*t+Q)for t in range(4)]
 b0=q2-T*q1;ell=T*q0-q1;c=q3-T*q2
 B=[b0,ell];F=add([-c,b0],scale(B,ta))
 P=add(scale(mul(Q,F),nt),scale(mul(Qt,add(scale(F,yd),mul([yh,-yd],B))),peval(Kn,ta)*cyh))
 assert margin(v)
 return M(mul([-T,one],mu(P)))


def prefix_symbolic_caps():
    from sympy import Poly, symbols, expand, integrate
    a,x,T=symbols("a X T")
    old=(1,a,2*a-1)
    D=a**3-7*a*a+10*a-2
    S=a*a-4*a+2
    Q=(x-1)*(x-a)*(x-old[2])
    Kn=D*(-2+4*x-x*x)-2*(3*a-5)*(x-1)*(x-a)
    basis=(2*a+2+(4*a-12)*x+(3-a)*x*x,
           -16*a**3+47*a*a-50*a+16+(18*a**3-54*a*a+60*a-18)*x-a**3*x*x,
           -2+4*x-x*x)
    shifts=(a-3,a**3,1)
    m=symbols("m0:7");r=symbols("r0:5")
    R=sum(c*x**i for i,c in enumerate(r))
    def dt(P):
        v=Poly(P,x)
        return ([sum(c*m[k+1] for (k,),c in v.terms()),-sum(c*m[k]for (k,),c in v.terms())])
    def mU(P):return integrate(P,x)-P
    def ddivs(P,i,d):
        return sum(c*sum(i**k*d**(s-1-k) for k in range(s))for (s,),c in Poly(P,x).terms())
    def rows(F,i,tau,d):
        Fm=mU((x-i)*F)
        Trow=expand(R.subs(x,d)*ddivs(Fm,i,d)-Fm.subs(x,d)*ddivs(R,i,d))
        return dt(Q*F),dt((x-tau)*Fm),Trow
    def expr(pair):
        return pair[0]+T*pair[1]
    out={}
    for j,i in enumerate(old):
        Qi=Poly(Q,x).exquo(Poly(x-i,x)).as_expr()
        assert expand(Kn-(S,1,D)[j]*basis[j]-(Poly(Kn,x).nth(2)+(S,1,D)[j]*shifts[j])*Qi)==0
        for k,tau in enumerate(old):
            if j==k:continue
            d=old[3-j-k]
            p0,x0,l0=rows(basis[j],i,tau,d)
            p1,x1,l1=rows(Qi,i,tau,d)
            A=Poly(expand(expr(p0)*expr(x1)-expr(p1)*expr(x0)),T)
            # One independent quartic coefficient vector at each T power.
            B0=Poly(expand(expr(p0)*l1-expr(p1)*l0),T)
            adeg=[Poly(A.nth(i),a).degree()for i in range(3)]
            bdeg=[max(Poly(B0.nth(i),a).degree()for i in range(max(0,jj-2),min(1,jj)+1))for jj in range(4)]
            ucap,vcap=max(adeg),max(bdeg)
            assert (ucap,vcap)=={
                (0,1):(6,8),(0,2):(6,8),(1,0):(7,13),(1,2):(8,10),(2,0):(4,10),(2,1):(5,7)
            }[j,k]
            out[j,k]=3*ucap+2*vcap
    return out

def guard_singular_prefix():
    caps=prefix_symbolic_caps()
    assert list(caps.values())==[34,34,47,44,32,29]
    counts=[]
    for (j,k),degree in caps.items():
        def project(a):
            E,G,*_=prefix_rows(a,j,k)
            return prefix_syl(E,G)
        P=itp(degree,project,(-127*one/32,one/2))
        boxes=root(P)
        skipped,lifts,cuts=0,0,0
        for a in boxes:
            E,G,H,p,x,l=prefix_rows(a,j,k)
            if margin(prefix_syl(E,H)) or margin(prefix_syl(G,H)):
                skipped+=1
                continue
            F=max((F for F in (E,G,H) if margin(F[-1])),key=lambda F:margin(F[-1]))
            for T in root(F):
                lifts+=1
                if any(margin(peval(V,T)) for V in (E,G,H)):
                    continue
                assert margin(prefix_endpoint(a,T,j,k,p,x,l))>Ball.unit//(1<<16)
                cuts+=1
        counts.append((len(boxes),skipped,lifts,cuts))
    print("Singular prefix: old degrees",tuple(caps.values()),"and old/skip/terminal/joint counts",counts,flush=True)
    assert counts==[(14,5,27,9),(14,5,27,9),(19,6,37,13),(18,6,36,12),(16,5,31,11),(11,5,16,6)]
    print("All 60 joint terminal boxes fail the homogeneous paid endpoint (>2^-16).",flush=True)


def c_zero_factors():
    from sympy import Poly, expand, symbols
    a,X=symbols("a X")
    D=a**3-7*a*a+10*a-2
    S=a*a-4*a+2
    old=(1,a,2*a-1)
    Kn=Poly(D*(-2+4*X-X*X)-2*(3*a-5)*(X-1)*(X-a),X)
    h0=Kn.nth(2)-3*D
    C=3*S*D+3*S*Kn.nth(1)/2+S*h0+h0+(S*Kn.nth(2)-h0)*X
    G=(4*a*a-7*a+1,
       a**5-14*a**4+60*a**3-90*a*a+45*a-6,
       2*a**3-14*a*a+23*a-9)
    for i,p,q in zip(old,((a-3)*S,2-a,-D),G):
        assert expand(C.subs(X,i)-p*q)==0
    return [[int(c)*one for c in reversed(Poly(g,a).all_coeffs())]for g in G]

def c_zero_rows(a,i,tau):
    from functools import lru_cache
    old=[one,a,2*a-one]
    once=rows_fixed(a)
    @lru_cache(None)
    def trial(y_units):
        return once(Ball(y_units),tau)
    def sample(y,j,k):
        assert y.lo==y.hi
        return trial(y.lo)[j][k]
    e,x,g=[
        [itp(yd,lambda y:sample(y,j,k))for k in range(td+1)]
        for j,(yd,td) in enumerate(((2,2),(6,3),(4,4)))
    ]
    if i!=tau:
        # Monic first-clock quotient on the exact C(i)=0 old fibre.
        e=[[P[1]+old[i]*P[2],P[2]]for P in e]
    return e,x,g

def guard_old_C_zeros():
    summary=[];cuts=[]
    for i,P in enumerate(c_zero_factors()):
        az=[tighten(P,A) or A for A in cover(P,168)]
        same=other=0
        for a in az:
            for tau in range(3):
                e,x,g=c_zero_rows(a,i,tau)
                def eval_T(P,T):
                    return [peval(list(row),T)for row in zip(*P)]
                def projected(row,T):
                    return prefix_syl(eval_T(e,T),eval_T(row,T))
                k=len(e[0])-1
                F=itp(8+4*k,lambda T:projected(g,T))
                G=itp(12+3*k,lambda T:projected(x,T))
                sep(G[-1])
                Ts=root(F)
                if i==tau:
                    same+=len(Ts)
                else:
                    other+=len(Ts)
                for T in Ts:
                    cuts.append(margin(peval(G,T)))
        summary.append((len(az),same,other))
    assert summary==[(2,14,14),(5,40,56),(3,12,28)]
    assert len(cuts)==164 and min(cuts)>Ball.unit//(1<<86)
    print("C(i)=0: old / same-penultimate / other-penultimate terminal boxes",summary,flush=True)
    print("All 164 terminal boxes separate the second projection (>2^-86).",flush=True)


def x_reflect_seed():
    from sympy import Poly, symbols, cancel, expand, integrate, interpolate
    a,Y,X=symbols('a Y X')
    old=(1,a,2*a-1)
    D=a**3-7*a*a+10*a-2
    S=a*a-4*a+2
    H=(a-3)*(a-2)**2*(a-1)**3
    Q=(X-1)*(X-a)*(X-old[2])
    Kn=Poly(D*(-2+4*X-X*X)-2*(3*a-5)*(X-1)*(X-a),X)
    h0=Kn.nth(2)-3*D
    C0=3*S*D+3*S*Kn.nth(1)/2+S*h0+h0
    C1=S*Kn.nth(2)-h0
    C=C0+C1*(a+1+Y)
    e=4*a**3-24*a*a+39*a-17
    h=3*a-5
    pc=4*a**3-18*a*a+26*a-12
    K=Kn.as_expr()/(2*D)
    R=integrate(X*K,X)
    F=interpolate([(i,cancel(R.subs(X,i)/K.subs(X,i)))for i in old],X)
    U=cancel((K*F-R)/Q/(H/(3*S*D**2)))
    PX=cancel(X+(C0+C1*X)*U/(3*S*D)-F)
    assert cancel(4*e*U-(pc-3*(e+h)*X))==0
    assert cancel(4*e*PX-(h*(X*X-2*(a+1)*X)+pc))==0

    HC=[(a-2)*a*(a-1)*(2*a-3),(a-2)*(13*a*a-39*a+30),-h,-h]
    y,z=a+1+Y,a+1-Y
    assert expand(4*e*y+pc-3*(e+h)*z+(z-y-2)*(pc-h*y*z)-2*sum(c*Y**i for i,c in enumerate(HC)))==0
    n=-C0-(a+1)*C1
    assert Poly(sum(c*n**j*C1**(3-j)for j,c in enumerate(HC)),a).rem(Poly(H,a)).is_zero
    assert all(all(F.subs(a,i)!=0 for F in (C1,D,S))for i in (1,2,3))
    assert Poly(C,a,Y).total_degree()==6
    Ku=Kn.nth(1)+Kn.nth(2)*(a+1+Y)
    def enc(P):
        return [(vv,int(c.p)*one/int(c.q))for vv,c in P.terms()]
    ans=[]
    for j,tau in enumerate(old):
        Qt=Poly(Q,X).exquo(Poly(X-tau,X)).as_expr()
        beta=(D,D*S,S)[j]
        Qy=Qt.subs(X,a+1+Y)
        np=Poly(cancel((C*(Ku+tau*Kn.nth(2))-2*H*Qy)/beta),Y,a,domain='QQ')
        kt=Poly(cancel(Kn.as_expr().subs(X,tau)/beta),a,domain='QQ')
        assert np.total_degree()==(7,5,8)[j] and kt.total_degree()==(0,0,3)[j]
        if j:
            def top(P):
                d=P.total_degree()
                return sum(c*Y**iy*a**ia for (iy,ia),c in P.terms() if iy+ia==d)
            lead_tau=j*a
            assert expand(lead_tau**2*top(np)-top(Poly(kt.as_expr(),Y,a))*top(Poly(C,Y,a))*(a+Y+lead_tau))==0
        ans.append((enc(np),enc(kt)))
    return enc(Poly(C0,a,domain='QQ')),enc(Poly(C1,a,domain='QQ')),ans

def x_reflect_rows(a,j,seeds):
    old=[one,a,2*a-one];tau=old[j]
    Qt=hull([old[i]for i in range(3)if i!=j]);Q=mul(Qt,[-tau,one])
    q0,q1,q2,q3=[M([zero]*i+Q)for i in range(4)]
    h=3*a-5;s=2*(a+1)
    HX=[(a-2)*a*(a-1)*(2*a-3),(a-2)*(13*a*a-39*a+30),-h,-h]
    C0,C1,b=seeds
    cs=[sum(c*a**k for (k,),c in P) for P in (C0,C1)]
    ny,kt=b[j];k0=sum(c*a**k for (k,),c in kt)
    ns=[sum(c*a**k for (iy,k),c in ny if iy==d)for d in range(3)]
    def eval_T(Y):
        p=(a+1)**2-Y**2
        return q3-s*q2+p*q1,q2-s*q1+p*q0
    def eval_E(Y):
        N,D=eval_T(Y)
        b0=D*q2-N*q1;ell=N*q0-D*q1;c=D*q3-N*q2
        B=[b0,ell]; F=add([-c,b0],scale(B,tau))
        y=a+1+Y
        CY=cs[0]+cs[1]*y
        P=add(scale(mul(Q,F),peval(ns,Y)),scale(mul(Qt,add(F,mul([y,-one],B))),k0*CY))
        return M(mul([-N,D],mu(P)))
    E=itp(6,eval_E)
    return HX,E,eval_T

def x_reflect_third(a,Y,T,j):
    old=[one,a,2*a-one];Q=hull(old)
    y,z=a+1+Y,a+1-Y
    k,c=u['ap']['old_data'](a)
    gamma=sep(k[2]*(c[1]+one/3));f=mu(k)
    q0,q1,q2,q3=[M([zero]*i+Q)for i in range(4)]
    B=[q2-T*q1,T*q0-q1]
    C=peval(c,y)*peval(B,y);uy=-peval(f,y)
    vz=C*peval(k,z)-uy*peval(B,z)
    delta=C*peval(f,z)+uy*peval(c,z)*peval(B,z)
    pre=[]
    for i,xi in enumerate(old):
        P=hull([old[b]for b in range(3)if b!=i])
        pre.append(scale(P,one/sep(peval(k,xi)*peval(P,xi))))
    def mod(R):
        F=add(*(scale(P,peval(R,xi))for P,xi in zip(pre,old)))
        U=scale(quo(sub(mul(k,F),R),Q),one/gamma)
        return sub(mul(c,U),F),U
    R=u['RT'](T)
    Br,_=mod(R)
    V=(z-y)*vz
    F=sub(scale(mul([-y,one],k),delta),scale(f,V))
    W=mu(F)
    Bw,_=mod(W)
    third=[peval(Br,y)*peval(W,i)-peval(Bw,y)*peval(R,i)for b,i in enumerate(old)if b!=j]
    return third


def guard_reflected_X_zero():
    seeds=x_reflect_seed()
    old_poles=hull([one,one,one,2*one,2*one,3*one])
    counts=[]
    for j,cap in enumerate((63,57,66)):
        def outer(a):
            H,E,_=x_reflect_rows(a,j,seeds)
            return syl(H,E)
        P=itp(cap,outer)
        sep(P[-1])
        P=quo(P,old_poles)
        assert len(P)==cap-5 and all(margin(peval(P,i))for i in (1,2,3))
        roots=root(P)
        visits=matches=0
        for a in roots:
            H,E,T=x_reflect_rows(a,j,seeds)
            Ys=root(H)
            visits+=len(Ys)
            for Y in Ys:
                if margin(peval(E,Y)):
                    continue
                matches+=1
                nt,dt=T(Y)
                cuts=x_reflect_third(a,Y,nt/sep(dt),j)
                assert len(cuts)==2 and min(map(margin,cuts))>Ball.unit//(1<<19)
        counts.append((len(roots),visits,matches))
    print("Reflected zero X row: old/center/joint boxes",counts,flush=True)
    assert counts==[(29,87,29),(19,57,19),(30,90,30)]
    print("All 156 literal old third comparisons separate (>2^-19).",flush=True)


def hx_graph(a):
    e=4*a**3-24*a*a+39*a-17;h=3*a-5;p0=4*a**3-18*a*a+26*a-12
    P=[p0,-2*h*(a+1),h]
    A=sub(P,[3*(e+h)])
    Z=sub(mul([2*one,one],P),[p0,4*e])
    Q=hull([one,a,2*a-one])
    q0,q1,q2,q3=[M([zero]*i+Q)for i in range(4)]
    d,ell,c=[q2,-q1],[-q1,q0],[q3,-q2]
    D=add(mul(d,A),mul(ell,Z));N=sub(mul(c,A),mul(d,Z))
    Om=add(mul(d,d),mul(ell,c))
    Lam=q1*q1-q0*q2
    return A,Z,Q,d,ell,c,D,N,Om,Lam

def hx_E_infty(a,j):
    old,Q,Kn,Cn,_,H,_=za_model(a)
    tau=old[j]
    A,Z,_,d,ell,c,D,N,Om,Lam=hx_graph(a)
    Qt=hull(old[:j]+old[j+1:])
    q0,q1,q2,q3=[M([zero]*i+Q)for i in range(4)]
    def oneE(y):
        Dt,Nt=peval(ell,y),-peval(d,y)
        bb=Dt*q2-Nt*q1;ll=Nt*q0-Dt*q1;cc=Dt*q3-Nt*q2
        B=[bb,ll];F=add([-cc,bb],scale(B,tau))
        C_y=peval(Cn,y); n=C_y*(Kn[1]+(y+tau)*Kn[2])-2*H*peval(Qt,y)
        P=add(scale(mul(Q,F),n),scale(mul(Qt,add(F,mul([y,-one],B))),peval(Kn,tau)*C_y))
        return M(mul([-Nt,Dt],mu(P)))
    return prefix_syl(itp(4,oneE),A)


def za_model(a):
    data=model_provider["old_polys"](a,u)
    return [one,a,data[0]],data[11],data[13],data[15],mu(data[13]),data[4],data[14]

def za_polynomials(a,j,kb):
    A,Z,Q,d,l,c,D,N,Om,Lam=hx_graph(a)
    old,_,Kn,Cn,fn,H,cs=za_model(a)
    tau=old[j];Qt=hull(old[:j]+old[j+1:])
    _,_,data=kb
    nt_s,kt_s=data[j]
    nt=[sum(q*a**r for (iy,r),q in nt_s if iy==I)for I in range(3)]
    kt=sum(q*a**r for (r,),q in kt_s)
    q0,q1,q2,q3=[M([zero]*i+Q)for i in range(4)]
    cache={}
    def pair(y):
        assert y.lo==y.hi
        n=y.lo
        if n in cache:return cache[n]
        a0,z0=peval(A,y),peval(Z,y)
        dh,nh=peval(D,y),peval(N,y)
        cy=peval(Cn,y);fy=peval(fn,y)
        VV=cy*peval(Om,y)*(Kn[0]*a0*a0+Kn[1]*a0*z0+Kn[2]*z0*z0)+cs*fy*(Om[0]*a0*a0+Om[1]*a0*z0+Om[2]*z0*z0)
        Bh=[dh*q2-nh*q1,nh*q0-dh*q1]
        F=add([nh*q2-dh*q3,Bh[0]],scale(Bh,tau))
        G=add(scale(mul(Q,F),peval(nt,y-a-1)),scale(mul(Qt,add(F,mul([y,-one],Bh))),kt*cy))
        EE=M(mul([-nh,dh],mu(G)))
        cache[n]=EE,VV
        return cache[n]
    return itp(10,lambda x:pair(x)[0]),itp(9,lambda x:pair(x)[1]),(A,Z,D,N,Om)
def za_denom(a):
    h=3*a-5
    c3=a**3-3*a*a-6*a+14
    q5=32*a**5-352*a**4+1456*a**3-2960*a*a+3015*a-1239
    R1=-4*h*h*(a-1)*c3*q5
    _,_,_,_,_,_,D,_,Om,Lam=hx_graph(a)
    K=prefix_syl(Om,D)/sep(Lam)
    return sep(R1)**4*sep(K)**2

def za_third(a,y,j,Ydata):
    A,Z,D,N,_=Ydata
    dh,nh=peval(D,y),peval(N,y)
    R=add(scale(u["R0"],dh**2),scale(u["R1"],dh*nh),scale(u["R2"],nh**2))
    data=model_provider["old_polys"](a,u)
    b,D_o,S,e,H=data[:5];h=3*a-5;k=data[13]
    P=h*(y*y-2*(a+1)*y)+4*a**3-18*a*a+26*a-12
    B,_,_=model_provider["old_model"](a,u,R,data)
    W=mu(mul([-y,one],k))
    sc=D_o*H*(a-1)**2*S*P
    return [peval(B,y)*peval(W,x)-sc*peval(R,x)for n,x in enumerate((one,a,b))if n!=j]
def za_poles(a,j):
    m2=2 if j==1 else 3
    m3=1 if j==0 else 2
    G=(4*a*a-7*a+1,
       a**5-14*a**4+60*a**3-90*a*a+45*a-6,
       2*a**3-14*a*a+23*a-9)
    S=a*a-4*a+2
    D=a**3-7*a*a+10*a-2
    e=4*a**3-24*a*a+39*a-17
    cal=G[(j+1)%3]*G[(j+2)%3]
    more=(S*S,one,(D*e)**2)[j]
    return (3*a-5)**4*(a-1)**4*(a-2)**m2*(a-3)**m3*cal*more
def za_cover(P):
    return [tighten(P,B)or B for B in cover(P,100)]
def za_project(j,kb):
    def sample(a):
        E,V,_=za_polynomials(a,j,kb)
        F=za_denom(a)*sep(za_poles(a,j))
        return syl(E,V)/F
    cap=(215,204,216)[j]
    P=itp(cap,sample)
    lp=margin(P[-1])
    assert lp>Ball.unit//(1<<34)
    b=za_cover(P)
    cuts=[]; ycount=0; matches=0
    for a in b:
        E,V,data=za_polynomials(a,j,kb)
        H=next((P for P in (E,V) if margin(P[-1])),None)
        if not H:
            raise AssertionError(('no leading',a.bounds()))
        ys=za_cover(H);ycount+=len(ys)
        for y in ys:
            if margin(peval(E,y)) or margin(peval(V,y)):continue
            matches+=1
            L=za_third(a,y,j,data)
            assert len(L)==2
            cuts.extend(map(margin,L))
    counts=(len(b),ycount,matches,len(cuts))
    assert counts==[(73,418,73,146),(74,424,74,148),(86,532,86,172)][j]
    assert min(cuts)>Ball.unit//(1<<29)
    print("V_z=0:",("tau=1","tau=a","tau=b")[j],"degree",cap,
          "old/first/joint/cuts",counts,"min bound exponent",min(cuts).bit_length()-1-Ball.bits,flush=True)

def za_symbolic_units():
    from sympy import Poly, expand, rem, resultant, symbols
    a,y=symbols("a y")
    tau=(1,a,2*a-1)
    S=a*a-4*a+2;D=a**3-7*a*a+10*a-2
    e=4*a**3-24*a*a+39*a-17;h=3*a-5
    H=(a-3)*(a-2)**2*(a-1)**3; P=h*(y*y-2*(a+1)*y)+4*a**3-18*a*a+26*a-12
    A=P-3*(e+h); Z=expand((y+2)*P-4*e*y-(e+h*(2*a-1)))
    Kn=Poly(D*(-2+4*y-y*y)-2*h*(y-1)*(y-a),y)
    fn=expand(sum(c*y**(i+1)/(i+1) for (i,),c in Kn.terms())-Kn.as_expr())
    h0=Kn.nth(2)-3*D
    cs=3*S*D
    Cn=cs+3*S*Kn.nth(1)/2+S*h0+h0+(S*Kn.nth(2)-h0)*y
    Q=(y-1)*(y-a)*(y-(2*a-1))
    assert expand(Cn*Kn.as_expr()+cs*fn-2*H*Q)==0
    assert [expand(Kn.as_expr().subs(y,x)) for x in tau]==[expand(D),expand(-D*S),expand(-e*S)]
    G=(4*a*a-7*a+1,a**5-14*a**4+60*a**3-90*a*a+45*a-6,2*a**3-14*a*a+23*a-9)
    for i,x,g,t in zip(range(3),tau,G,((a-3)*S,2-a,-D)):
        assert expand(Cn.subs(y,x)-t*g)==0
    c3=a**3-3*a*a-6*a+14;q5=32*a**5-352*a**4+1456*a**3-2960*a*a+3015*a-1239
    R1=-4*h*h*(a-1)*c3*q5
    assert expand(resultant(Z,A,y)-R1)==0
    forbidden=(G[0],G[1],G[2],S,D,e)
    prev=h*R1*H
    for F in forbidden:
        f=Poly(F,a)
        assert f.gcd(f.diff()).degree()==0 and f.gcd(Poly(prev,a)).degree()==0
        prev*=F
    b=tau[2]
    assert rem(Kn.as_expr().subs(y,b/3),e,a)==0
    Qf=Poly(fn-fn.subs(y,b),y).exquo(Poly(y-b,y)).as_expr()
    assert rem(fn.subs(y,b),e,a)==0
    assert rem(h*Qf-Kn.nth(2)*P/3,e,a)==0
    assert Poly(resultant(P,Poly(P,y).diff().as_expr(),y),a).gcd(Poly(e,a)).degree()==0
    assert Poly(Kn.nth(2)*h,a).gcd(Poly(e,a)).degree()==0
    return [[int(c)*one for c in reversed(Poly(f,a).all_coeffs())]for f in forbidden]

def za_shared_guards(kb):
    G1,Ga,Gb,S,D,e=za_symbolic_units()
    def q(a,j):
        return M([zero]*j+hx_graph(a)[2])
    q0,q1=(itp(2,lambda a:q(a,j))for j in range(2))
    # Include degree-two padding, so this also separates simultaneous infinity.
    sep(syl(q0,q1))
    lam=itp(4,lambda a:hx_graph(a)[9])
    sep(lam[-1])
    K=itp(22,lambda a:prefix_syl(hx_graph(a)[8],hx_graph(a)[6])/sep(hx_graph(a)[9]))
    sep(K[-1])
    for a in (one,2*one,3*one,5*one/3):
        sep(peval(K,a))
    for F in (G1,Ga,Gb,S,D,e):
        sep(syl(F,K))
    kmargins=[]
    for j in range(3):
        R=itp(46,lambda a:hx_E_infty(a,j))
        q=margin(syl(K,R))
        assert q
        kmargins.append(q.bit_length()-1-Ball.bits)
    for F,j,k in ((S,0,2),(D,2,3)):
        B=root(F)
        assert len(B)==k
        for a in B:
            *_,Om,_=hx_graph(a)
            sep(Om[-1])
            sep(Om[1]*Om[1]-4*Om[0]*Om[2])
            sep(peval(Om,(one,a,2*a-one)[j]))
    hmargins=[]
    for o,Y in ((1,3),(2,2),(3,1)):
        a,y=o*one,Y*one
        old,Q,Kn,Cn,f,H,cs=za_model(a)
        assert peval(Cn,y).lo==peval(Cn,y).hi==0
        hmargins.append(margin(Cn[1]))
        q0,q1,q2,q3=[M([zero]*i+Q)for i in range(4)]
        for j in range(3):
            E,V,(A,Z,D,N,Om)=za_polynomials(a,j,kb)
            da,na=peval(D,y),peval(N,y)
            Jm=M(mul([-na,da],mu(mul(Q,add([na*q2-da*q3,da*q2-na*q1],
                   scale([da*q2-na*q1,na*q0-da*q1],old[j]))))))
            dE=peval([k*c for k,c in enumerate(E)if k],y)
            hmargins.extend(map(margin,(peval(A,y),da,Jm,dE)))
    assert len(hmargins)==39 and min(hmargins)
    assert min(kmargins)>=-237
    print("Graph units: K degree 22, six pole norms, three E-infinity norms >2^-238,"
          " five Omega degree/simple/site guards, nine simple H0 centres.",flush=True)

def exact_old_director():
    from sympy import Poly, gcd, resultant, symbols
    a,y=symbols("a y")
    e=4*a**3-24*a*a+39*a-17;h=3*a-5;p=4*a**3-18*a*a+26*a-12
    A=h*(y*y-2*(a+1)*y)+p-3*(e+h)
    b1=e-3*h;b0=p-6*(e+h)
    x=a**3-3*a*a-6*a+14
    z=32*a**5-352*a**4+1456*a**3-2960*a*a+3015*a-1239
    assert Poly(gcd(b1,b0),a).degree()==0
    assert Poly(resultant(A,b1*y+b0,y)+4*(a-1)*x*z,a).is_zero
    return [[int(w)*one for w in reversed(Poly(q,a).all_coeffs())]for q in (x,z)]

def guard_singular_HX_director():
    history=[];cuts=[]
    for P in exact_old_director():
        az=root(P)
        boxes=0
        for a in az:
            e=4*a**3-24*a*a+39*a-17;h=3*a-5;p=4*a**3-18*a*a+26*a-12
            y=-(p-6*(e+h))/sep(e-3*h)
            once=rows_fixed(a)
            Q=hull([one,a,2*a-one])
            q0,q1,q2,q3=[M([zero]*j+Q)for j in range(4)]
            k,c=u["ap"]["old_data"](a);f=mu(k)
            cy=peval(c,y);fy=peval(f,y)
            def num(T):
                b0=q2-T*q1;ell=T*q0-q1;cc=q3-T*q2
                D=b0+ell*y;Z=cc-y*b0
                return cy*(k[0]*D*D+k[1]*D*Z+k[2]*Z*Z)+fy*(b0*b0+ell*cc)
            N=itp(2,num)
            for tau in range(3):
                E,_,_=once(y,tau)
                F=E if margin(E[-1])else N
                vals=root(F)
                boxes+=len(vals)
                for T in vals:
                    cuts.append(max(margin(peval(F,T))for F in (E,N)))
        history.append((len(az),boxes))
    assert history==[(3,4),(3,4)] and len(cuts)==8 and min(cuts)>Ball.unit//(1<<15)
    print("Singular H_X director in V_z=0: six old boxes, all eight terminal cuts >2^-15.",flush=True)

ZERO_SECOND_RESPONSE_MODES=("--zero-second-response","--zero-second-response-guards",
                            "--zero-second-response-1","--zero-second-response-a",
                            "--zero-second-response-b")

def guard_zero_second_response(mode):
    kb=x_reflect_seed()
    if mode in ZERO_SECOND_RESPONSE_MODES[:2]:
        guard_singular_HX_director()
        za_shared_guards(kb)
    roles=(range(3) if mode==ZERO_SECOND_RESPONSE_MODES[0] else ()
           if mode==ZERO_SECOND_RESPONSE_MODES[1] else (ZERO_SECOND_RESPONSE_MODES.index(mode)-2,))
    for j in roles:
        za_project(j,kb)


OLD_U_ROLES=((0,1),(0,2),(1,0),(1,2),(2,0),(2,1))
# Retained early / true-third old degrees, with the expected early-box counts.
OLD_U_CAPS=((59,78,11),(86,102,20),(54,65,12),(64,83,14),(81,89,15),(64,83,18))

def old_u_rows(a,t,i,project=True):
    b,Do,S,e,H,Gb,h,x1,xa,xb,Qb,Q,K0,Kn,cs,Cn=data=model_provider["old_polys"](a,u)
    xyz=[one,a,b];tau=xyz[t];x=xyz[i];d=xyz[3-t-i]
    U0,U1,U2=terminal_minors(a,t)
    J=add(U2,scale(U1,tau),scale(U0,-tau*tau))
    W1=add(scale(add(U2,scale(U1,tau)),Kn[2]),scale(U0,Kn[0]+tau*Kn[1]))
    W0=sub(scale(U2,Kn[1]+tau*Kn[2]),scale(sub(U1,scale(U0,tau)),Kn[0]))
    V=add(W0,scale(W1,x))
    D=add(scale(W1,Cn[1]),scale(J,-2*H))
    Y=add(scale(W1,-Cn[0]),scale(J,-2*H*d))
    div={(0,1):Do,(0,2):one,(1,2):S}[tuple(sorted((t,i)))]
    vinv=one/sep(div)
    V=scale(V,vinv)
    q0,q1,q2,q3=[M([zero]*j+Q)for j in range(4)]
    if project:
        l=[-q1,q0];bb=[q2,-q1];cc=[q3,-q2]
        d0=add(cc,scale(bb,-(x+tau)),scale(l,-x*tau))
        psi=add(scale(cc,Kn[2]),scale(bb,Kn[1]),scale(l,-Kn[0]))
        D=scale(add(scale(psi,Cn[1]),scale(d0,-2*H)),vinv)
        Y=scale(add(scale(psi,-Cn[0]),scale(d0,-2*H*d)),vinv)
        w=scale(psi,cs/sep(div))
    else:
        D=scale(D,vinv)
        Y=scale(Y,vinv)
        w=scale(W1,cs/sep(div))
    B=add(mul([q2,-q1],D),mul([-q1,q0],Y))
    Z=sub(mul([q3,-q2],D),mul([q2,-q1],Y))
    px0=4*a**3-18*a*a+26*a-12;px1=-2*h*(a+1);px2=h
    p=[px0,px1,px2]
    Ph=add(scale(mul(D,D),px0),scale(mul(D,Y),px1),scale(mul(Y,Y),px2))
    f=mu(Kn)
    def row(T,third=True,normalize=True):
        y,th,v,c,d=(peval(F,T)for F in (Y,D,w,B,Z))
        pp=peval(Ph,T)
        # c = (b0+l*y_true)*H, d = (c0-b0*y_true)*H.
        if not third:
            l=px1*th*c+px2*(y*c+th*d)
            hh=4*e*y*c+th*px0*c-3*(e+h)*th*d
            return th*v*l-th*th*hh-(th*d-(y+2*th)*c)*pp
        Rt=u["RT"](T);R_i=peval(Rt,x)
        BR,_,Fs=model_provider["old_model"](a,u,Rt,data)
        if normalize:
            BR=scale(BR,one/sep((a-1)**2*S*Do))
        bt=BR[0]*th*th+BR[1]*th*y+BR[2]*y*y
        gg=peval(mu(add(mul([-y,th],Kn),scale(f,v))),x)
        cf=H if normalize else Do*H*(a-1)**2*S
        return bt*gg-cf*((th-v)*pp+4*e*v*th*th)*R_i
    return V,row,(D,Y,B,Z,w)

def old_u_pair(a,t,i):
    d=model_provider["old_polys"](a,u)
    old,Q,Kn=(one,a,d[0]),d[11],d[13]
    tau,x=old[t],old[i]
    q0,q1,q2,q3=[M([zero]*j+Q)for j in range(4)]
    l=[-q1,q0];B=[q2,-q1];c=[q3,-q2]
    D=add(c,scale(B,-(x+tau)),scale(l,-x*tau))
    psi=add(scale(c,Kn[2]),scale(B,Kn[1]),scale(l,-Kn[0]))
    return D,psi
def old_u_pair_norm(a,t,i):
    D,P=old_u_pair(a,t,i)
    idx=tuple(sorted((t,i)))
    div={(0,1):a**3-7*a*a+10*a-2,(0,2):one,(1,2):a*a-4*a+2}[idx]
    return (D[0]*P[1]-D[1]*P[0])/sep(div)
def old_u_pair_guards(t,i):
    idx=tuple(sorted((t,i)));n={(0,1):5,(0,2):8,(1,2):7}[idx]
    k=itp(n,lambda a:old_u_pair_norm(a,t,i));sep(k[-1])
    qdeg=3 if 0 in idx else 4
    c=itp(qdeg,lambda a:old_u_pair(a,t,i)[0][-1])
    def pvt(a):
        t0=(one,a,2*a-one)[t]
        d,_=old_u_pair(a,t,i)
        Q=model_provider["old_polys"](a,u)[11]
        q0,q1,q2=[M([zero]*j+Q)for j in range(3)]
        B=[q2-t0*q1,t0*q0-q1]
        return d[0]*B[1]-d[1]*B[0]
    g=itp(qdeg+(2 if t==0 else 3),pvt)
    cuts=[margin(syl(k,F))for F in (c,g)]
    den={(0,1):[-2*one,10*one,-7*one,one],(0,2):[one],(1,2):[2*one,-4*one,one]}[idx]
    cuts.append(margin(syl(k,den)))
    assert min(cuts)>Ball.unit//(1<<58)
    for j in (1,2,3):
        sep(peval(k,j*one))
    return k

def old_u_structural_units():
    from sympy import Poly, QQ, cancel, expand, rem, symbols
    a,X,z=symbols("a X z")
    b=2*a-1;Do=a**3-7*a*a+10*a-2;S=a*a-4*a+2
    e=4*a**3-24*a*a+39*a-17;H=(a-3)*(a-2)**2*(a-1)**3
    h=3*a-5;cs=3*S*Do;p0=4*a**3-18*a*a+26*a-12
    x1,xa,xb=X-1,X-a,X-b
    Q=x1*xa*xb;Fs=(a-1)**2*S*e
    gr=QQ.poly_ring(a)
    p=lambda s:Poly(s,X,domain=gr)
    Kn=p(Do*(-2+4*X-X*X)-2*h*x1*xa)
    h0=Kn.nth(2)-3*Do
    C1=S*Kn.nth(2)-h0
    C0=cs+3*S*Kn.nth(1)/2+S*h0+h0
    Cn=C0+C1*X
    for F,k,P,R in ((Do,-2*h,x1*xa,xb),(S,Kn.nth(2),xa*xb,x1)):
        assert rem(Kn.as_expr()-k*P,F,a)==0
        assert rem(k*Cn-2*H*R,F,a)==0
    den=Poly((a-1)**2*S*Do,a)
    for j in range(5):
        FR=p(S*e*xa*xb+2*e*a**j*x1*xb-Do*b**j*x1*xa)
        UR=(Kn*FR-p(2*Do*Fs*X**j)).exquo(p(Q))
        BR=p(Cn)*UR-p(2*H)*FR
        assert all(Poly(BR.nth(k),a).exquo(den).degree()<=6 for k in range(3))
    P=h*(X*X-2*(a+1)*X)+p0
    HX=4*e*X+p0-3*(e+h)*z+(z-X-2)*P
    cp=cs*h*(X+z-2*(a+1))-C1*HX
    n,d=cancel(cp.subs(X,-C0/C1)).as_numer_denom()
    assert rem(n,H,a)==0 and Poly(d,a).gcd(Poly(H,a)).degree()==0
    for j in (1,2,3):
        assert all(v.subs(a,j)!=0 for v in (Do,S,e,C1))

def guard_old_u_restored(t,i,k):
    cuts=[]
    for a in za_cover(k):
        candidates=old_u_pair(a,t,i)
        L=max(candidates,key=lambda P:margin(P[-1]))
        T=-L[0]/sep(L[1])
        _,R,_=old_u_rows(a,t,i,project=False)
        cuts.append(max(margin(R(T,True,False)),margin(R(T,False))))
    assert len(cuts)=={(0,1):5,(0,2):6,(1,2):5}[tuple(sorted((t,i)))]
    assert min(cuts)>Ball.unit//(1<<41)
    return len(cuts),min(cuts).bit_length()-1-Ball.bits

def guard_old_u_ordinary(t,i,ecap,rcap,nboxes):
    def norm(a,third):
        U,R,_=old_u_rows(a,t,i)
        F=sep(old_u_pair_norm(a,t,i))**(3 if third else 4)
        if not third:
            F*=sep((a-3)*(a-2)**2*(a-1)**3)**2
        return syl(U,itp(5,lambda T:R(T,third=third)))/F
    E=itp(ecap,lambda a:norm(a,False))
    R=itp(rcap,lambda a:norm(a,True))
    sep(E[-1]);sep(R[-1])
    old=za_cover(E)
    assert len(old)==nboxes
    cut=min(margin(peval(R,a))for a in old)
    assert cut>Ball.unit//(1<<53)
    return len(old),cut.bit_length()-1-Ball.bits

OLD_U_MODES=("--old-U-zero","--old-U-zero-guards","--old-U-zero-1-a","--old-U-zero-1-b",
             "--old-U-zero-a-1","--old-U-zero-a-b","--old-U-zero-b-1","--old-U-zero-b-a")

def guard_old_u_zero(mode):
    old_u_structural_units()
    roles=range(6) if mode in OLD_U_MODES[:2] else (OLD_U_MODES.index(mode)-2,)
    for j in roles:
        t,i=OLD_U_ROLES[j]
        k=old_u_pair_guards(t,i)
        res=guard_old_u_restored(t,i,k)
        if mode!=OLD_U_MODES[1]:
            E,R,count=OLD_U_CAPS[j]
            n,bound=guard_old_u_ordinary(t,i,E,R,count)
            print("tau/i",t,i,"degrees",E,R,"old boxes",n,"margin floor",bound,
                  "restored count/margin floor",res,flush=True)
        else:
            print("tau/i",t,i,"restored count/margin floor",res,flush=True)

if __name__=="__main__":
    from sys import argv
    mode=argv[1:]
    assert mode in ([],["--singular-prefix"],["--c-zero-fibres"],["--zero-X-row"],
                    *([v]for v in ZERO_SECOND_RESPONSE_MODES),*([v]for v in OLD_U_MODES))
    if mode and mode[0] in OLD_U_MODES:
        guard_old_u_zero(mode[0])
    elif mode and mode[0] in ZERO_SECOND_RESPONSE_MODES:
        guard_zero_second_response(mode[0])
    elif mode==["--zero-X-row"]:
        guard_reflected_X_zero()
    elif argv[1:]==["--c-zero-fibres"]:
        guard_old_C_zeros()
    elif argv[1:]:
        guard_singular_prefix()
    else:
        guard_old()
        guard_terminal()
        guard_y()
