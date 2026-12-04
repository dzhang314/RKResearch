from itertools import combinations
from math import lcm
from flint import fmpz_mod_poly_ctx, fq_default_ctx, fq_default_poly_ctx
import time
p=4001
R=fmpz_mod_poly_ctx(p)
K7=R([v*pow(6435,-1,p)%p for v in [-1,63,-945,5775,-17325,27027,-21021,6435]])
K8=R([v*pow(24310,-1,p)%p for v in [1,-80,1540,-12320,50050,-112112,140140,-91520,24310]])
contexts={}
def roots(P):
    _,fac=P.factor()
    if any(e!=1 for _,e in fac):return None
    deg=lcm(*(f.degree() for f,e in fac))
    if deg not in contexts:
        fc=fq_default_ctx(p,deg)
        contexts[deg]=(fc,fq_default_poly_ctx(fc))
    F,FP=contexts[deg]
    xx=[a for a,m in FP([int(v) for v in P.coeffs()]).roots()]
    assert len(xx)==P.degree()
    return F,FP,xx
solvers={}
for k in (4,5):
    solvers[k]=[(T,list(combinations(T,2))) for T in combinations(range(8),k)]
def H_coeff(F,roots):
    coeff=[F.zero(),F.one()]
    for a in roots:
        out=[F.zero()]*(len(coeff)+1)
        for j,c in enumerate(coeff):
            out[j]-=c*a
            out[j+1]+=c
        coeff=out
    return coeff
def norms(P,ks,ss=(0,1)):
    ans=roots(P)
    if ans is None:return None
    F,FP,xx=ans
    VK=[FP([int(v) for v in K8.coeffs()])(a) for a in xx]
    INV=[[1/(xx[i]-xx[j]) if i!=j else F.zero() for j in range(8)] for i in range(8)]
    MOM=[]
    for a in xx:
        MOM.append([a**k*pow(k,-1,p) for k in range(1,10)])
    ret=[]
    for k in ks:
        prod=[F.one() for s in ss]
        for T,pairs in solvers[k]:
            H=H_coeff(F,[xx[i] for i in T])
            I=[F.zero()]*8; J=I[:]
            for i in T:
                I[i]=sum((c*m for c,m in zip(H,MOM[i])),F.zero())
                J[i]=sum((c*m for c,m in zip(H,MOM[i][1:])),F.zero())
            for i,j in pairs:
                A=VK[j]*I[i]-VK[i]*I[j]
                B=VK[j]*J[i]-VK[i]*J[j]
                for k_,s in enumerate(ss): prod[k_]*=(A+s*B)*INV[i][j]
        for g in prod:
            gl=[int(v) for v in g.to_list()]
            assert all(v==0 for v in gl[1:]);ret.append(gl[0] if gl else 0)
    return ret
k=6
TT=[(T,list(combinations(T,2)),list(combinations(T,3))) for T in combinations(range(8),k)]
def ttvalue(F,xx,T,VK,INV,MOM):
    H=H_coeff(F,[xx[i] for i in T])
    I={}
    for i in T:
        I[i]=sum((c*m for c,m in zip(H,MOM[i])),F.zero())
    AA={}
    for i,j in combinations(T,2):
        A=(VK[j]*I[i]-VK[i]*I[j])*INV[i][j]
        AA[i,j]=A*A
    return I,AA
def tri_norm(P):
    ans=roots(P)
    if ans is None:return None
    F,FP,xx=ans
    VK=[FP([int(v) for v in K8.coeffs()])(a) for a in xx]
    INV=[[1/(xx[i]-xx[j]) if i!=j else F.zero() for j in range(8)] for i in range(8)]
    MOM=[[a**k*pow(k,-1,p) for k in range(1,9)] for a in xx]
    prod=[F.one(),F.one()]
    for T,pa,tr in TT:
        I,AA=ttvalue(F,xx,T,VK,INV,MOM)
        for i,j,k in tr:
            a,b,c=AA[i,j],AA[i,k],AA[j,k]
            prod[0]*=a+b+c
            prod[1]*=(1+xx[k])*a+(1+xx[j])*b+(1+xx[i])*c
    vals=[]
    for a in prod:
        zz=[int(v) for v in a.to_list()]
        assert all(z==0 for z in zz[1:]);vals.append(zz[0] if zz else 0)
    return vals

def MOMS(F, xx):
    return [[a**k*pow(k,-1,p) for k in range(1,9)] for a in xx]
def trip_val(F, xx, I, VK, S):
    a,b,c=S
    e=VK[b]*VK[c]*(xx[c]-xx[b])*I[a]+VK[c]*VK[a]*(xx[a]-xx[c])*I[b]+VK[a]*VK[b]*(xx[b]-xx[a])*I[c]
    f=e/((xx[a]-xx[b])*(xx[a]-xx[c])*(xx[b]-xx[c]))
    return f*f
def quad_fact(F,xx,Q,AA):
    s=F.zero();t=F.zero()
    for omit in Q:
        a=AA[tuple(z for z in Q if z!=omit)]
        s+=a;t+=(1+xx[omit])*a
    return s,t
def quad_norm(P):
    ans=roots(P)
    if ans is None:return None
    F,FP,xx=ans
    ks=FP([int(v) for v in K8.coeffs()])
    VK=[ks(a) for a in xx]
    MOM=MOMS(F,xx)
    R0=F.one();R1=F.one()
    for y in range(8):
        S=[j for j in range(8) if j!=y]
        H=FP(list(P.coeffs()))//FP([-xx[y],F.one()])
        L=H.coeffs()
        I={a:sum((c*m for c,m in zip(L,MOM[a])),F.zero()) for a in S}
        AA={T:trip_val(F,xx,I,VK,T) for T in combinations(S,3)}
        for Q in combinations(S,4):
            s,t=quad_fact(F,xx,Q,AA)
            R0*=s;R1*=t
    ret=[]
    for a in (R0,R1):
        zz=[int(v) for v in a.to_list()]
        assert all(z==0 for z in zz[1:]);ret.append(zz[0] if zz else 0)
    return ret

from flint import fmpq, fmpq_poly, fmpz
def verify_rational_identities():
    x=fmpq_poly([0,1])
    K=[None]*9
    for j,L in [
        (5,[-1,35,-280,840,-1050,462]),
        (6,[1,-48,540,-2400,4950,-4752,1716]),
        (7,[-1,63,-945,5775,-17325,27027,-21021,6435]),
        (8,[1,-80,1540,-12320,50050,-112112,140140,-91520,24310])]:
        K[j]=fmpq_poly(L)/L[-1]
    for j in range(5,8):
        b={5:fmpq(7,78),6:fmpq(8,105),7:fmpq(9,136)}[j]
        assert K[j].integral() == (b-x/fmpq(j+1))*K[j]+2*K[j+1]/(j+1)
    assert K[8]==(x-fmpq(127,255))*K[7]-fmpq(14,225)*K[6]
    assert K[7]==(x-fmpq(97,195))*K[6]-fmpq(21,338)*K[5]
    t=-K[8](1)/K[7](1)
    Q=(K[8]+t*K[7])//(x-1)
    assert t==-fmpq(81,272) and Q*(x-1)==K[8]+t*K[7]
    td=-Q(1)/K[7](1)
    assert td==-fmpq(81,32)
    Q1=(Q+td*K[7])//(x-1)
    assert Q1*(x-1)==Q+td*K[7]
    assert Q.integral()==fmpq(9,128)*K[7]+(x-1)*Q/8
    assert (Q1.integral()-fmpq(9,32)*K[7])%Q==0

def interpolate(xs,ys):
    X=R.gen()
    h=R.zero(); b=R.one()
    for x,y in zip(xs,ys):
        a=(y-int(h(x)))*pow(int(b(x)),-1,p)%p
        h+=a*b
        b*=X-x
    return h

def certificates():
    assert fmpz(p).is_prime()
    verify_rational_identities()
    X=R.gen()
    data=[
        ('pair4',945,420,0,lambda h: norms(h,[4])),
        ('pair5',1330,560,0,lambda h: norms(h,[5])),
        ('triple6',3780,1120,0,tri_norm),
        ('quadruple-last',2310,1120,140,quad_norm),
    ]
    for name,degree,zero_pow,terminal_pow,ev in data:
        xs=[]; ys=[[],[]]
        for t in range(p):
            z=ev(K8+t*K7)
            if z is None:continue
            xs.append(t)
            for i,v in enumerate(z):ys[i].append(v)
            if len(xs)==degree+1:break
        assert len(xs)==degree+1
        A,B=[interpolate(xs,v) for v in ys]
        assert A.degree()==B.degree()==degree
        expected=X**zero_pow*(X+81*pow(272,-1,p)%p)**terminal_pow
        C=A.gcd(B)
        assert C==expected,(name,C.factor())
        print(name,degree,zero_pow,terminal_pow,'passed',flush=True)

if __name__=='__main__':
    certificates()
