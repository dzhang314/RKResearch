#!/usr/bin/env python3
"""Hold the outer cubic fixed; compute reduced reciprocal pressure in tau."""
from argparse import ArgumentParser
from pathlib import Path
from itertools import permutations
from collections import Counter
import sympy as S
import sys

Y,c=S.symbols("Y c")
def I(p):return S.expand(sum(k/(i+1) for (i,),k in S.Poly(p,Y).terms()))
def coeffV(c):
    return [75*c**3-108*c**2+45*c-5,
            -3*(175*c**3-244*c**2+97*c-10),
            3*(350*c**3-476*c**2+183*c-18),
            -15*(42*c**3-56*c**2+21*c-2)]
def omega(c):return 210*c**3-336*c**2+168*c-28
def symbolic():
    V=sum(v*Y**j for j,v in enumerate(coeffV(c)))
    B=Y*(Y-1)*(Y-c)
    E=[I(B*(Y-1)*V*Y**j) for j in range(4)]
    print('symbolic E moments',list(map(S.factor,E)),flush=True)
    for q in [E[2]-c*E[1],c*(c-1)*E[0]+(c*(omega(c)-1)+2)*E[1]]:
        print('outer E line residual',S.factor(q),flush=True)
        assert S.expand(q)==0
    E1=S.factor(E[1])
    print('scaled phase',S.factor(-E1*(1+c*omega(c))/(c-1)),flush=True)
    return E

class Reject(Exception):pass
def require(h,why):
    if not h:raise Reject(why)
def spectrum(F,c,f,g,h,R,audit=False):
    # Elements of F[tau][y]; all output before root splitting is coefficientwise.
    tdom=F.poly_ring('t')
    t=tdom.gens[0]
    yd=tdom.poly_ring("X")
    X=yd.gens[0]
    C=yd.ring.ground_new
    T=lambda x:tdom.ring.ground_new(F.convert(x))
    use=lambda x:C(T(x))
    c,f,g,h,R=map(F.convert,(c,f,g,h,R))
    def prod(A):
        q=yd.one
        for a in A:q*=a
        return q
    def ev(p,a):
        return sum((v*(T(a)**i if i else tdom.one) for (i,),v in p.items()),tdom.zero)
    def J(p):return yd.ring.from_dict({(i+1,):v/T(F(i+1)) for (i,),v in p.items()})
    def I(p,k=0):return sum((v/T(F(i+k+1)) for (i,),v in p.items()),tdom.zero)
    M=X**2*(X-use(c))**2
    U=prod(X-use(v) for v in (g,h,R))
    B=X*(X-1)*(X-use(c))
    T3=prod(X-use(v) for v in (f,g,h))
    V=sum((use(v)*X**i for i,v in enumerate(coeffV(c))),yd.zero)
    Sp=(1-X)*U
    w=omega(c)
    L4=1+c*w
    z0=-I(Sp*(X-use(f))*X*(X-use(c))**2)
    outer3=I(Sp*(X-use(f))*X*(X-use(c))*(1+use(w)*X))+(1-2/c)*z0
    require(not I(Sp*J(M)) and not I(Sp*(X-use(f))*M) and not outer3,'outer_moments')
    require(ev(T3,0) and ev(V,R) and z0 and L4,'outer_guards')
    beta=ev(V,0)/ev(T3,0)
    Bv=[I(B*(X-1)*V,j) for j in range(4)]
    Bt=[I(B*(X-use(R))*T3,j) for j in range(4)]
    require(Bt[1],'outer_k')
    σ=-Bv[1]/Bt[1]
    assert all(Bv[i]+σ*Bt[i]==0 for i in range(3))
    assert z0==Bt[1]*T(L4/(c-1))
    A_de=X*X-use(c)*X+C(t)*(1+use(w)*X)
    W=B*T3*A_de
    E0,E1=I(W),I(W,1)
    k=t*z0
    l=-k
    u=E0*T(R*c*c)-2*k*T(c)
    v=E0*T(-R*c-c*c)+E1*T(c)+2*k-l*T(c)
    z=-E1*T(R*c*c)+k*T(c*c)
    phi=(X-1)*(X-use(c))*A_de*(V-C(beta)*T3)
    uu,vv,zz=-I(phi,1),I(phi),I(phi,2)
    D=u*vv-v*uu
    require(D,'head_det_zero_poly')
    a=v*zz-z*vv
    b=z*uu-u*zz
    H4=(C(D)*X*X-C(a)*X+C(b))*A_de
    assert I(B*H4*((V-C(beta)*T3)//X))==0
    G=D*(Bv[3]+σ*Bt[3])-I(B*(V+C(σ)*T3)*H4)
    assert not G or G.degree()<=3
    if audit:
        def divideddiff(Q,gw):
            n=int(Q.degree())
            return yd.ring.from_dict({(i,):sum((Q.get((j,),tdom.zero)*I(B*gw,j-1-i)
                                   for j in range(i+1,n+1)),tdom.zero) for i in range(n)})
        VN=divideddiff(H4,V)
        TN=divideddiff(H4,T3)
        E1=(X-1)*VN-I(B*V)*H4
        F1=(X-use(R))*TN-I(B*T3)*H4
        assert E1+C(σ)*F1==C(G)
        mu=divideddiff(H4*T3,yd.one)
        P=(V-C(beta)*T3)//X
        paired=((mu*V)%T3)
        # Invert X modulo T3 explicitly; its constant is nonzero.
        Xt0=ev(T3,0)
        invx=-(((T3-C(Xt0))//X)/C(Xt0))
        A0=(paired*invx)%T3
        assert not A0 or A0.degree()<=1
        Gcheck=((mu*V-X*A0)//T3)
        assert mu*V-X*A0==T3*Gcheck
        # Exact difference is a multiple of the quartic after clearing its leading coefficient.
        assert (Gcheck-VN).prem(H4)==0
        assert (mu-TN).prem(H4)==0
        # Audit actual head/vs cardinal ratios independently.
        N=C(b)-(C(D)*use(c)-C(a)+2*C(b)/use(c))*X
        # Head-only coefficient product: Delta*mu + k(1-y)(Delta Ns)/(y(y-c)(y-R)).
        hratio=(X*(X-use(c))*(X-use(R))*TN+C(k)*(1-X)*N)
        assert hratio.prem(H4)==0
    return G,D,a,b,σ
def scan(p,outer):
    F=S.GF(p)
    out=Counter(); ex={}
    for c in range(2,p):
        for f in range(2,p):
            if f==c:continue
            v=outer.evalco(c,1,f,1,p)
            if not v[3]:continue
            nod=[z for z in range(p) if sum(w*pow(z,i,p) for i,w in enumerate(v))%p==0]
            if len(nod)!=3 or any(x in (0,1,c,f) for x in nod):continue
            for R in nod:
                g,h=[z for z in nod if z!=R]
                try:G,D,a,b,σ=spectrum(F,c,f,g,h,R,audit=False)
                except Reject as e:
                    out[str(e)]+=1
                    continue
                fa=[] if not G else [(q.degree(),k)for q,k in G.factor_list()[1]]
                if G:
                    forb=D*a*b
                    t=G.ring.gens[0]
                    forb*=t
                    Q=G.gcd(forb)
                    core=G
                    while Q.degree()>0:core=core.exquo(Q);Q=core.gcd(forb)
                    k=str(G.degree())+"/"+str(core.degree())
                else:k='identically zero'
                out[k]+=1
                ex.setdefault(k,(c,f,g,h,R,G,D,σ,fa))
    print('prime',p,'raw gate degree / after known escape factors',dict(out),flush=True)
    for k,(c,f,g,h,R,G,D,σ,fa) in ex.items():
        print("shape",k,(c,f,g,h,R),'G',G,'D',D,'sigma',σ,'factors',fa,flush=True)
    return ex
if __name__=="__main__":
    a=ArgumentParser()
    a.add_argument("outer")
    a.add_argument("--scan",default="29,37,41")
    args=a.parse_args()
    sys.path.insert(0,str(Path(args.outer).resolve()))
    import replay as outer
    symbolic()
    G,D,a,b,σ=spectrum(S.GF(29),2,7,6,22,15,True)
    print("known 29-mesh pressure",G,"head determinant",D,"sigma",σ,flush=True)
    for p in map(int,args.scan.split(",")):scan(p,outer)
