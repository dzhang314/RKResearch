#!/usr/bin/env python3
"""Shared direct projections for the regular fresh-terminal affine ingress."""
assert __debug__
from pathlib import Path
from runpy import run_path
r=run_path(str(Path(__file__).resolve().with_name("sdirk16-affine-linked-fresh-finite-clocks.py")))
globals().update((n,r[n])for n in ("u","one","zero","Ball","margin","sep","M","mu","peval","hull",
                                  "mul","add","sub","scale","itp","syl","prefix_syl","root",
                                  "terminal_minors","model_provider","link"))
ROLES=((0,1),(0,2),(1,0),(1,2),(2,0),(2,1))
CAPS=((90,97,40),(90,97,40),(98,99,38),(98,107,38),(104,102,52),(104,110,52))

def qdata(a,t):
    d=model_provider["old_polys"](a,u);old=[one,a,d[0]];tau=old[t]
    Q,Kn,Cn=(d[j]for j in (11,13,15))
    q0,q1,q2,q3=[M([zero]*j+Q)for j in range(4)]
    return old,(q0,q1,q2,q3),(tau*q1-q2,tau*q0-q1)
def e_data(a,T,t):
    d=model_provider["old_polys"](a,u);old=[one,a,d[0]];tau=old[t]
    Do,S,e,H,h=(d[j]for j in (1,2,3,4,6))
    Kn,Cn,cs=(d[j]for j in (13,15,14))
    Q=d[11];Qt=hull(old[:t]+old[t+1:])
    beta=sep((Do,Do*S,S)[t])
    m,v,w=(peval(F,T)for F in terminal_minors(a,t))
    J=w+tau*v-tau*tau*m
    U=[(Kn[1]+tau*Kn[2])*w-Kn[0]*(v-tau*m),
       Kn[2]*(w+tau*v)+(Kn[0]+tau*Kn[1])*m]
    E=scale(sub(mul(Cn,U),scale(Qt,2*H*J)),one/beta)
    return d,old,J,U,E
def direct(a,T,t,i):
    d,old,J,U,E=e_data(a,T,t)
    b,Do,S,e,H,Gb,h=d[:7];tau,x=old[t],old[i]
    Q,Kn,cs,Cn=(d[j]for j in (11,13,14,15))
    q0,q1,q2,q3=[M([zero]*j+Q)for j in range(4)]
    B=[q2-T*q1,T*q0-q1];c=q3-T*q2
    Z=[c,-B[0]]
    beta=sep((Do,Do*S,S)[t])
    m,vm,w=(peval(P,T)for P in terminal_minors(a,t))
    f=mu(Kn)
    def marked(P):
        return -B[1]*P[0]+B[0]*P[1]+c*(P[2]if len(P)==3 else zero)
    fd=[f[1]+tau*f[2]+tau*tau*f[3],f[2]+tau*f[3],f[3]]
    Bflat=-J*marked(fd)+peval(f,tau)*marked([vm-tau*m,-m])
    Uh=add(scale(B,U[0]),scale(Z,U[1]))
    # Cross-check the exact polynomial normalization at every sampled point.
    assert (Bflat*cs/beta-(c*E[2]+B[0]*E[1]-B[1]*E[0])).contains0()
    p0=4*a**3-18*a*a+26*a-12
    P=[p0,-2*h*(a+1),h]
    L=add(scale(B,P[1]),scale(add([zero]+B,Z),h))
    Hx=add(mul(B,[p0,4*e]),scale(Z,-3*(e+h)),mul(sub(Z,mul([2*one,one],B)),P))
    X=sub(mul(L,Uh),scale(Hx,Bflat))
    R=u["RT"](T);Ri=peval(R,x)
    Br,_,_=model_provider["old_model"](a,u,R,d)
    Br=scale(Br,one/sep((a-1)**2*S*Do))
    A1=sub(mul(Br,[peval(mu([zero]+Kn),x),-peval(f,x)]),scale(P,H*Ri))
    A2=sub(scale(Br,peval(mu(f),x)),scale(sub([4*e],P),H*Ri))
    I=add(scale(A1,Bflat),mul(A2,Uh))
    assert list(map(len,(E,X,I)))==[3,5,4]
    return E,X,I
def project(a,t,i,which):
    old,qs,(t0,t1)=qdata(a,t)
    T=t0/sep(t1)
    E,X,I=direct(a,T,t,i)
    H0=sep((a-3)*(a-2)**2*(a-1)**3)
    e=4*a**3-24*a*a+39*a-17
    return syl(E,(X,I)[which])*t1**16/(H0*(sep(e)**2 if t==2 else one))
def direct_structural_guards():
    # Reuse the exact old C, e and endpoint normalizations and the degree-six old model bank.
    r["za_symbolic_units"]()
    r["x_reflect_seed"]()
    r["old_u_structural_units"]()
    from sympy import Poly, QQ, expand, rem, symbols
    a,X=symbols("a X");b=2*a-1
    D=a**3-7*a*a+10*a-2;S=a*a-4*a+2;e=4*a**3-24*a*a+39*a-17
    H=(a-3)*(a-2)**2*(a-1)**3;h=3*a-5;Fs=(a-1)**2*S*e
    x1,xa,xb=X-1,X-a,X-b;Q=x1*xa*xb
    G=QQ.poly_ring(a);p=lambda f:Poly(f,X,domain=G)
    K=p(D*(-2+4*X-X*X)-2*h*x1*xa)
    h0=K.nth(2)-3*D
    C1=S*K.nth(2)-h0;C0=3*S*D+3*S*K.nth(1)/2+S*h0+h0
    assert expand(C1-(-a**5+11*a**4-42*a**3+62*a*a-34*a+6))==0
    assert Poly(e,a).gcd(Poly(b,a)).degree()==0
    assert rem(K.as_expr()-K.nth(2)*(X-b)*(X-b/3),e,a)==0
    den=Poly((a-1)**2*S*D,a)
    for j in range(5):
        FR=p(S*e*xa*xb+2*e*a**j*x1*xb-D*b**j*x1*xa)
        UR=(K*FR-p(2*D*Fs*X**j)).exquo(p(Q))
        BR=p(C0+C1*X)*UR-p(2*H)*FR
        B=[Poly(BR.nth(n),a).exquo(den).as_expr()for n in range(3)]
        assert rem(C1*C1*B[0]-C0*C1*B[1]+C0*C0*B[2],H,a)==0

def eval_center(F,a):
    m=(a.lo+a.hi)//2
    return peval(link["taylor"](F,Ball(m)),Ball(a.lo-m,a.hi-m))

def affine_btau_guards():
    for t,d in enumerate((2,3,3)):
        N,D=(itp(d,lambda a:qdata(a,t)[2][j])for j in (0,1))
        assert margin(syl(N,D))>Ball.unit//(1<<17)

def btau_role(t,i,p,q,n):
    X,I=[itp(deg,lambda a:project(a,t,i,j))for deg,j in ((p,0),(q,1))]
    sep(X[-1]);sep(I[-1])
    P,Q=(X,I) if p<=q else (I,X)
    old=root(P);assert len(old)==n
    cut=min(margin(eval_center(Q,a))for a in old)
    assert cut>Ball.unit//(1<<127)
    print("Old penultimate B=0: tau/third",t,i,"early/third degrees",p,q,
          "old cover/margin floor",(n,cut.bit_length()-1-Ball.bits),flush=True)

def constant_C():
    old=root([v*one for v in (6,-34,62,-42,11,-1)])
    assert len(old)==3
    counts=[];cuts=[]
    for a in old:
        row=[]
        for t,i in ROLES:
            def norm(T,j):
                E,X,I=direct(a,T,t,i)
                return prefix_syl(E,(X,I)[j])
            X,I=[itp(16,lambda T:norm(T,j))for j in range(2)]
            sep(X[-1])
            T0=root(X);row.append(len(T0))
            cuts.extend(margin(eval_center(I,T))for T in T0)
        counts.append(tuple(row))
    assert counts==[(4,4,4,4,6,6),(6,6,4,4,4,4),(4,4,4,4,4,4)]
    assert len(cuts)==80 and min(cuts)>Ball.unit//(1<<48)
    print("Constant C: complete terminal counts",counts,
          "total/margin floor",(len(cuts),min(cuts).bit_length()-1-Ball.bits),flush=True)

if __name__=="__main__":
    from sys import argv
    assert argv[1:] in ([],["--guards"],["--constant-C"],["--B-tau-zero"],
                        *([str(j)]for j in range(6)))
    direct_structural_guards()
    if argv[1:] in ([],["--constant-C"]):
        constant_C()
    if argv[1:] != ["--constant-C"]:
        affine_btau_guards()
        if argv[1:]==["--guards"]:
            print("Direct guards: universal old factors and three affine terminal-pair units.",flush=True)
        else:
            roles=range(6) if argv[1:] in ([],["--B-tau-zero"]) else (int(argv[1]),)
            for j in roles:
                btau_role(*ROLES[j],*CAPS[j])
