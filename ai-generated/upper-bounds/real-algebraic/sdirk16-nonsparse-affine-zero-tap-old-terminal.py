#!/usr/bin/env python3
"""Affine old terminal, no masks, two non-old starts, zero second tap."""
from pathlib import Path
from runpy import run_path
assert __debug__
base=Path(__file__).resolve().parent
u=run_path(str(base/"sdirk16-nonsparse-zero-mask-one-zero-tap.py"))
p,ap=u["p"],u["ap"]
Ball,one,zero,peval,sep,margin,cover,RT,add,mul,scale,sub,quo,omega_polynomial=(u[k]for k in (
    "Ball","one","zero","peval","sep","margin","cover","RT","add","mul","scale","sub","quo","omega_polynomial"))
M,hull,mu=(u[k]for k in ("M","hull","mu"))
R0,R1,R2=(u[k]for k in ("R0","R1","R2"))


CLEAR = (
    (63,-96,52,-12,1), (30,-55,36,-10,1), (24,-56,46,-16,2),
    (24,-72,78,-36,6), (24,-96,144,-96,24),
)
HCO = (-17,39,-24,4)
DCO = (-2,10,-7,1)

def formal():
    import sympy as S
    from sympy.polys.fields import field
    from sympy.polys.rings import ring
    Z,a=field("a",S.QQ)
    P,X=ring("X",Z)
    g=P.ground_new
    b=2*a-1
    D=sum(v*a**i for i,v in enumerate(DCO))
    H=sum(v*a**i for i,v in enumerate(HCO))
    S2=a*a-4*a+2
    K0=-X**2/2+2*X-1-(X-1)*(X-g(a))*g((3*a-5)/D)
    h=2*K0[(2,)]/3-1
    C0=g(1+K0[(1,)]+h)+(X-1)*g(-h/S2)+X*g(2*K0[(2,)]/3)
    gam=K0[(2,)]*(C0[(1,)]+Z.one/3)
    den=(a-3)*(a-2)**2*(a-1)**3
    assert gam == den/(3*S2*D**2)
    assert K0.evaluate(X,b) == -S2*H/(2*D)
    Q=(X-1)*(X-g(a))*(X-g(b))
    J=lambda F:P.from_dict({(i[0]+1,):v/(i[0]+1) for i,v in F.items()})
    assert J(K0)+(C0-1)*K0 == g(gam)*Q
    L=[]
    for t in (Z.one,a,b):
        q=Q.exquo(X-g(t))
        L.append(q/g(q.evaluate(X,t)*K0.evaluate(X,t)))
    def B(R):
        F=sum(g(R.evaluate(X,t))*l for t,l in zip((Z.one,a,b),L))
        U=(K0*F-R).exquo(Q)
        return C0*U/g(gam)-F
    for j,co in enumerate(CLEAR):
        Bm=B(X**j)
        d=Bm.get((1,),Z.zero)+2*(a+1)*Bm.get((2,),Z.zero)
        assert d*den/D == sum(v*a**i for i,v in enumerate(co))
    BS=B(J(J(K0))-2*J(K0)+K0)
    assert BS[(1,)] == (a+1)*(3*a-5)/(2*H)
    assert BS[(2,)] == -(3*a-5)/(4*H)

def pol(*aa):
    return [one*v for v in aa]

def terminal_projection(T):
    RR=[add([a],scale(T,b),scale(mul(T,T),c)) for a,b,c in zip(R0,R1,R2)]
    return add(*(mul(pol(*co),r) for co,r in zip(CLEAR,RR)))

def scalar_data(Q,C,K):
    O=[v[0] for v in omega_polynomial(tuple([M([zero]*j+Q)] for j in range(4)))]
    return O, mul(C,O), mu(K)

def pair_from_product(S0,P0):
    disc=S0*S0-4*P0
    if disc.hi<0:
        return None
    d=p["square_root"](disc)
    return (S0+d)/2,(S0-d)/2

def complete(old,Q,y,z):
    H=mul(Q,hull([y,z]))
    U=sep(M(H))
    w=M([zero]+H)/U
    xs=old+[y,z,w]
    for i,x in enumerate(xs):
        for j in xs[:i]:
            sep(x-j)
    return U,w

def old_data(a, regular):
    b=2*a-1
    for x in (a-1,a-2,a-3,peval(pol(*DCO),a),a*a-4*a+2):
        sep(x)
    if regular:
        sep(3*a-5)
        sep(peval(pol(*HCO),a))
    K,C=ap["old_data"](a)
    gamma=sep(K[2]*(C[1]+one/3))
    old=[one,a,b]
    return old,hull(old),K,C,gamma

def model(R,old,Q,C,K,gamma):
    F=[zero]*3
    for j,x in enumerate(old):
        Qx=hull(old[:j]+old[j+1:])
        v=peval(R,x)/(sep(peval(K,x))*sep(peval(Qx,x)))
        F=add(F,scale(Qx,v))
    U=quo(sub(mul(K,F),R),Q)
    B=sub(scale(mul(C,U),one/gamma),F)
    return F,B

def regular():
    for idx,site in enumerate(([one],[zero,one],[-one,2*one])):
        F=terminal_projection(site)
        case=cover(F,115)
        expected_a=(2,4,4)[idx]
        expected_p=(4,6,8)[idx]
        assert len(F)-1 == (4,6,6)[idx] and len(case) == expected_a
        np,negative=0,0
        cuts=[]
        for a in case:
            old,Q,K,C,gamma=old_data(a,True)
            O,g,f=scalar_data(Q,C,K)
            S0=2*(a+1)
            def wedge(i,j):
                return f[i]*g[j]-f[j]*g[i]
            E=[wedge(1,0)+S0*wedge(2,0)+S0*S0*wedge(3,0),
               -wedge(3,0)+wedge(2,1)+S0*wedge(3,1),wedge(3,2)]
            PP=cover(E,103)
            np+=len(PP)
            for P0 in PP:
                pair=pair_from_product(S0,P0)
                if pair is None:
                    negative+=1
                    continue
                Y,Z=pair
                U,w=complete(old,Q,Y,Z)
                Pstar=mu(mu(K))
                R=RT(old[idx])
                Fs,Bs=model(Pstar,old,Q,C,K,gamma)
                FR,BR=model(R,old,Q,C,K,gamma)
                BS,BT=(B[0]-P0*B[2] for B in (Bs,BR))
                L=add(scale(Pstar,BT),scale(R,-BS))
                NN=add(scale(Fs,BT),scale(FR,-BS))
                cuts.extend(peval(L,x) for j,x in enumerate(old) if j!=idx)
                for y,z in ((Y,Z),(Z,Y)):
                    Cy=sep(peval(C,y))
                    cuts.append(Cy*U*U*peval(L,w)+peval(f,y)*peval(O,z)*peval(NN,w))
        assert np==expected_p and negative==1 and len(cuts)==4*(expected_p-negative)
        assert min(map(margin,cuts))>Ball.unit//512
        print("Regular affine terminal", ("1","a","b")[idx],":",
              len(case),"old boxes,",np,"product boxes, 1 negative,",len(cuts),"third-live cuts.")

def zero_third_old():
    case=cover(pol(*HCO),120)
    assert len(case)==3
    negative=0
    cuts=[]
    for a in case:
        old,Q,K,C,gamma=old_data(a,False)
        _,b1,b=old
        Q2=hull(old[:2])
        O,g,f=scalar_data(Q,C,K)
        qf=quo(f,[-b,one])
        S0=-qf[1]/sep(qf[2])
        # Strip the common nonzero f2(y)=f2(z) from the scalar equation.
        E0=g[0]+b*(g[1]+S0*g[2]+S0*S0*g[3])
        E1=-g[2]-(b+S0)*g[3]
        P0=-E0/sep(E1)
        pair=pair_from_product(S0,P0)
        if pair is None:
            negative+=1
            continue
        Y,Z=pair
        complete(old,Q,Y,Z)
        Pstar=mu(mu(K))
        for T in old:
            R=RT(T)
            Rbar=add(scale(Pstar,peval(R,b)),scale(R,-peval(Pstar,b)))
            F=add(scale([-b1,one],peval(Rbar,one)/(sep(1-b1)*sep(peval(K,one)))),
                  scale([-one,one],peval(Rbar,b1)/(sep(b1-1)*sep(peval(K,b1)))))
            def row(x):
                fx=sep(peval(f,x))
                return fx*peval(F,x)+sep(peval(C,x))*peval(Rbar,x),fx*peval(Q2,x)
            nY,dY=row(Y)
            nZ,dZ=row(Z)
            cuts.append(nY*dZ-nZ*dY)
    assert negative==1 and len(cuts)==6
    assert min(map(margin,cuts))>16*Ball.unit
    print("Vanishing third old defect: 3 old fibers, 1 negative and 6 independent two-row cuts.")

if __name__=="__main__":
    u["omega_guard"]()
    formal()
    regular()
    zero_third_old()
