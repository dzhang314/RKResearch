"""Exact unordered fresh-pair norm and shared-half Cramer gate."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-both-repeat-no-cross-exit"))
from gates import *
import itertools

def pair_norm():
    C=flint.fmpz_mpoly_ctx.get(['t','n0','n1','n2','n3']);t,n0,n1,n2,n3=C.gens()
    M=[[0,0,0,-n0],[1,0,0,-n1],[0,1,0,-n2],[0,0,1,-n3]]
    M=[[x if hasattr(x,'to_dict') else C.constant(x)for x in r]for r in M]
    pairs=list(itertools.combinations(range(4),2))
    S=[[C.constant(0)for j in pairs]for i in pairs]
    P=[[C.constant(0)for j in pairs]for i in pairs]
    for k,(i,j)in enumerate(pairs):
        for h in range(4):
            if h!=j:
                pair=tuple(sorted((h,j)));sgn=1 if h<j else -1
                S[pairs.index(pair)][k]+=sgn*M[h][i]
            if h!=i:
                pair=tuple(sorted((i,h)));sgn=1 if i<h else -1
                S[pairs.index(pair)][k]+=sgn*M[h][j]
        for h,(r,s)in enumerate(pairs):
            P[h][k]=M[r][i]*M[s][j]-M[r][j]*M[s][i]
    def mm(A,B):return [[sum((a*b for a,b in zip(r,col)),C.constant(0))for col in zip(*B)]for r in A]
    def ma(A,B):return [[a+b for a,b in zip(r,q)]for r,q in zip(A,B)]
    def ms(A,k):return [[a*k for a in r]for r in A]
    I=[[C.constant(int(i==j))for j in range(6)]for i in range(6)]
    Dder=660*(2*t)**4-1320*(2*t)**3+900*(2*t)**2-240*(2*t)+20
    K=ma(ms(mm(P,P),t*Dder),ms(mm(ma(ma(ms(I,4*t*t),ms(S,-2*t)),P),ma(ms(P,20*t-2),ms(S,-t))),-1))
    assert mm(S,P)==mm(P,S)
    det=C.constant(0)
    for perm in itertools.permutations(range(6)):
        term=C.constant((-1)**sum(perm[i]>perm[j]for i in range(6)for j in range(i+1,6)))
        for i,j in enumerate(perm):term*=K[i][j]
        det+=term
    d={k:int(v)for k,v in det.to_dict().items()}
    assert det.degrees()==(30,6,6,5,5) and len(d)==1925
    assert max(sum(k[1:])for k in d)==6
    return d

def substitute_norm(d,N,C):
    t=C.gen(0)
    NP=[[C.constant(1)]for _ in N]
    for i in range(5):
        for j in range(6):NP[i].append(NP[i][-1]*N[i])
    H=C.constant(0)
    for (e,*k),v in d.items():
        term=v*t**e*NP[4][6-sum(k)]
        for i,j in enumerate(k):term*=NP[i][j]
        H+=term
    return H

def primitive_mpoly(p,C):
    d=p.to_dict();g=math.gcd(*(int(x)for x in d.values()))
    p=C.from_dict({k:int(v)//g for k,v in d.items()})
    return p if p.leading_coefficient()>0 else -p

def no_cross_fresh_gate(d,Ns):
    TZ=flint.fmpz_mpoly_ctx.get(['t','u'])
    N=[TZ.from_dict({k[:2]:v for k,v in n.to_dict().items()})for n in Ns]
    F=substitute_norm(d,N,TZ)
    assert F.degrees()==(78,48) and len(F.to_dict())==3871
    return primitive_mpoly(F,TZ)

def shared_fresh_gate(d):
    C=flint.fmpq_mpoly_ctx.get(['t','w','X']);t,w,X=C.gens()
    CZ=flint.fmpz_mpoly_ctx.get(['t','w'])
    def det(A):
        n=len(A);ans=C.constant(0)
        for p in itertools.permutations(range(n)):
            q=C.constant((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n)))
            for i,j in enumerate(p):q*=A[i][j]
            ans+=q
        return ans
    def cx(p,j):return C.from_dict({(*k[:-1],0):v for k,v in p.to_dict().items()if k[-1]==j})
    def to_int_all(ps):
        den=math.lcm(*(int(v.q)for p in ps for v in p.to_dict().values()))
        ints=[{k[:-1]:int(v.p)*(den//int(v.q))for k,v in p.to_dict().items()}for p in ps]
        g=math.gcd(*(v for p in ints for v in p.values()))
        return [CZ.from_dict({k:v//g for k,v in p.items()})for p in ints]
    D=Df(X);K=(42*X**2*(1-X)**2*D.derivative('X'))%D
    J=(X-t)*(X-2*t)*(X-(2*t-1))*(X-(1-(1-t)*w))
    M=[[cx(J*X**j%D,i)for j in range(5)]for i in range(5)]
    kk=[cx(K,i)for i in range(5)]
    Ns=to_int_all([det([[kk[i] if k==j else M[i][k]for k in range(5)]for i in range(5)])for j in range(5)])
    assert all(p.degrees()==(16,4) for p in Ns)
    F=substitute_norm(d,Ns,CZ)
    assert F.degrees()==(126,24) and len(F.to_dict())==2875
    q,r=divmod(16*Df((1-t)*w)-w**3*(3*w*w-15*w+20)*Df(2*(1-t)),w-2);assert not r
    Rr=to_int_all([q])[0]
    return Ns,F,Rr

def dval(x,p):return (132*x**5-330*x**4+300*x**3-120*x**2+20*x-1)%p
def dder(x,p):return (660*x**4-1320*x**3+900*x**2-240*x+20)%p
def fresh_test(t,a,b,pmod):
    P=a*b%pmod;S=(a+b)%pmod
    return (t*dder(2*t,pmod)*P*P-(4*t*t-2*t*S+P)*((20*t-2)*P-t*S))%pmod
def lagrange_val(xs,ys,x,p):
    out=0
    for i,u in enumerate(xs):
        a=1;b=1
        for j,v in enumerate(xs):
            if i!=j:a=a*(x-v)%p;b=b*(u-v)%p
        out=(out+ys[i]*a*pow(b,-1,p))%p
    return out
def shared_square(pr,t0,a,b,c,e):
    u=1-t0;p=2*t0;q=2*t0-1
    xs=[t0,p%pr,a,b];ys=[t0**3%pr,-4*t0**3%pr,a*a*(p-a)%pr,b*b*(p-b)%pr]
    l=-ys[0]*(u**3%pr)*pow(dval(t0,pr)*(t0-e)%pr,-1,pr)%pr
    M=[dval(x,pr)*(x-e)*pow(v,-1,pr)%pr for x,v in zip(xs,ys)]
    R1=[-l*m%pr for m in M];AA=[];BB=[]
    for x,Lr in [(q%pr,-4*u**3%pr),(c,(1-c)**2*(c-q)%pr)]:
        Mr=dval(x,pr)*(x-e)*pow(Lr,-1,pr)%pr
        AA.append((lagrange_val(xs,ys,x,pr)+l*Mr)%pr)
        BB.append((lagrange_val(xs,R1,x,pr)-Lr)%pr)
    return (AA[0]*BB[1]-AA[1]*BB[0])%pr
