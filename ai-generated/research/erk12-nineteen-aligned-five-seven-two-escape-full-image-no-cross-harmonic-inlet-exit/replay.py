#!/usr/bin/env python3
import sympy as s

def check(condition,name):
    if not condition:
        raise RuntimeError(name)

X=s.symbols("X")
D5=132*X**5-330*X**4+300*X**3-120*X**2+20*X-1
m=491
roots=[i for i in range(m) if int(D5.subs(X,i))%m==0]
check(roots==[45,232,246,260,447],"complete split")
check(132%m!=0 and all(int(s.diff(D5,X).subs(X,i))%m!=0 for i in roots),
      "simple full-degree split")
Poly=lambda x:s.Poly(x,X,modulus=m)
Z=Poly(D5).monic()
E=lambda p,x:int(p.eval(x))%m
guard_product=1
def need(z,label):
    global guard_product
    z=int(z)%m
    check(z!=0,label)
    guard_product=guard_product*z%m
    return z
def div(a,b,label):
    return int(a)*pow(need(b,label),-1,m)%m
def monic(P,degree,label):
    check(P.degree()==degree,label+" degree")
    need(P.LC(),label+" leading coefficient")
    return P.monic()
def wp(x):
    return div(1,42*x*x*(1-x)**2*(E(Z.diff(),x)*132)**2,
               "Lobatto weight denominator")
f=Poly(X**2*(2-X))
def normalized_inlet(P,h,vsh,sgn):
    # Actual normalized clock is c/t or (1-c)/(1-r).
    raw=Poly(P.as_expr().subs(X,vsh+sgn*h*X))
    need(raw.LC(),"normalized cubic leader")
    H=raw.mul_ground(div(1,E(raw,1),"nonzero first cubic amplitude"))
    R=H-f
    need(R.nth(3),"harmonic difference leader")
    H2=need(E(H,2),"host complementary value")
    num=Poly((X-1)*(3*X-7))+R.mul_ground(div(1,H2,"ratio interpolation"))
    S,rem=s.div(num,Poly(3*(2-X)))
    check(rem.is_zero and S.degree()<=2,"exact ratio quotient")
    Qp=div(H2+4,E(S,2),"own host Q")
    need(Qp,"nonzero own Q")
    return H,S,Qp

residual_product=1
n=0
for p in roots:
    for q in roots:
        if p==q:continue
        n+=1
        t=need(div(p,2,"forward half clock"),"forward t")
        r=div(1+q,2,"reflected half clock")
        u=need(1-r,"reflected t")
        P=Poly(s.prod(X-i for i in roots if i not in (p,q)))
        H,S,Qp=normalized_inlet(P,t,0,1)
        HH,SS,QQ=normalized_inlet(P,u,1,-1)
        F=P-Poly(div(E(P,t),t**3,"forward harmonic cubic")*X**2*(p-X))
        G=P-Poly(div(E(P,r),u**3,"reflected harmonic cubic")*(1-X)**2*(X-q))
        H8=monic(F,3,"forward hull")*monic(G,3,"reflected hull")*monic(P.diff(),2,"critical hull")
        check(H8.degree()==8,"full exterior hull")
        for i in roots:
            need(E(H8,i),"fixed-node exterior hull")
        i=next(i for i in roots if i not in (p,q))
        nu=need(-wp(i)*E(Z.diff(),i)*E(H8,i),"nonzero Cauchy numerator")
        def data(x):
            delta=div(nu,E(Z.diff(),x)*E(H8,x),"host difference residue")
            need(delta,"host nonzero ordinary difference")
            mu1=need(E(P,x)*delta,"host nonzero cubic pool")
            return (wp(x)+delta)%m,mu1
        def third(x,a,b):
            px=E(P,x)
            need(a*b*(a-b)*(px-a)*(px-b),"first paired amplitudes")
            c0,c1=data(x)
            cc=div((px-a)*(px-b)*c1,a*b*c0+(px-a-b)*c1,
                   "third amplitude denominator")
            need(cc*(cc-a)*(cc-b)*(cc-px),"third amplitude guards")
            return cc
        Pt=E(P,t); Pr=E(P,r)
        ap=(-4*Pt)%m; bp=div(-Qp*Pt,3,"forward second host amplitude")
        aq=(-4*Pr)%m; bq=div(-QQ*Pr,3,"reflected second host amplitude")
        cp=third(p,ap,bp); cq=third(q,aq,bq)
        def otherQ(H,S,z,V):
            W=div(-((3*z*z+3*z-14)*V+3*z**5-15*z**4+20*z**3),
                  12,"actual eighth head")
            return need(div(V*(V-E(H,z)),W-V*E(S,z),
                            "adjusted eighth head"),"nonzero other Q")
        z=div(q,t,"other forward host clock")
        zz=div(1-p,u,"other reflected host clock")
        need((z-2)*(zz-2),"different host clocks")
        q2=otherQ(H,S,z,div(cq,Pt,"normalized third q amplitude"))
        qq2=otherQ(HH,SS,zz,div(cp,Pr,"normalized third p amplitude"))
        theta=t*div(z*Qp-2*q2,Qp-q2,"forward affine Q slope")%m
        theta_ref=u*div(zz*QQ-2*qq2,QQ-qq2,"reflected affine Q slope")%m
        res=(theta+theta_ref-1)%m
        check(res!=0,"incompatible actual quadratic clock")
        residual_product=residual_product*res%m
check(n==20,"complete ordered pair count")
print("split prime 491: 20 ordered pairs")
print("all denominator, leader, amplitude guards:",guard_product)
print("forward plus reflected quadratic-clock residual product:",residual_product)
print("no cross host in either first two harmonic slots: excluded")
