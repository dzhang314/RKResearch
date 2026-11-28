from tail_slope_model import *
from flint import nmod_poly,nmod_mpoly_ctx,fq_default_ctx,fq_default_poly_ctx,fmpz_mod_poly_ctx
from functools import reduce
from itertools import product
from collections import Counter

p,T0,U0=1031,279,316

def mod(a,p):
    a=Q(a)
    return int(a.p)*pow(int(a.q),-1,p)%p
def mpx(A,p,T,U,C):
    D={}
    for (i,j,*e),v in A.to_dict().items():
        I=tuple(e)
        D[I]=(D.get(I,0)+mod(v,p)*pow(T,i,p)*pow(U,j,p))%p
    return C.from_dict(D)
def factors(Q):
    a,f=Q.factor()
    z=Q**0*a
    for v,k in f:z*=v**k
    assert z==Q
    return f
def univ(F,p):
    d=F.to_dict()
    assert F.degrees()[1:]==(0,0)
    return nmod_poly([int(d.get((i,0,0),0)) for i in range(F.degrees()[0]+1)],p)
def read(K,W,A,k,*x):
    v=[K(0)]*(A.degrees()[k]+1)
    for e,a in A.to_dict().items():
        z=K(int(a))
        for i,j in enumerate(e):
            if i!=k:z*=x[i]**j
        v[e[k]]+=z
    return W(v)
def extend(K,W,P):
    m=P.degree()
    if m==1:return K,W,lambda x:x,-P[0]/P[1]
    n=K.degree()
    B=fmpz_mod_poly_ctx(p).random_element(degree=n*m,monic=True,irreducible=True)
    Y=fq_default_ctx(modulus=B,var='s')
    V=fq_default_poly_ctx(Y)
    M=V([int(z) for z in K.modulus().coeffs()])
    rr=M.roots(multiplicities=False)
    assert len(rr)==n
    g=rr[0]
    def inj(a):return V([int(x) for x in a.to_list()])(g)
    U=V([inj(c) for c in P.coeffs()])
    ss=U.roots(multiplicities=False)
    assert len(ss)==m
    return Y,V,inj,ss[0]
def prod(L,one):return reduce(lambda x,y:x*y,L,one)
def Vand(L,one):return prod((L[j]-L[i] for j in range(len(L)) for i in range(j)),one)

def s_cut(K,W,g,r,a,b,ha,hb,D,H4,x,c,k,S0,J,Q0,Q1):
    Y=W.gen()
    q=g*Y
    X=Q1*S0(x)-Q0*J(x)
    chi=k*(c-r)/(2*(x-r))
    assert all(u!=0 for u in (g,D,chi))
    def P4(v):
        v=W(v)
        return (v-r)**2*W([mod(Q(t),K.characteristic()) for t in L4])(v)
    q_nodes=list(map(W,(a,b,c,x,q)))
    amp=list(map(W,(D*(a-r)*ha,D*(b-r)*hb,chi,K(1),D*(q-r)*H4)))
    out=W(0)
    for i in range(5):
        idx=[j for j in range(5) if j!=i]
        amp_i=prod((amp[j] for j in idx),W(1))
        coord=Vand([q_nodes[j] for j in idx],W(1))
        case=X if i in (0,1,4) else Q1
        out+=(-1)**(i+3)*P4(q_nodes[i])*amp_i*coord*case
    units=all(Q1(v/g)!=0 and X(v/g)!=0 for v in (a,b,c,x))
    Qv=prod((q-v for v in (a,b,c,x)),W(1))
    Y0,rr=divmod(out,Qv)
    return out,Qv,Y0,rr,X,units
