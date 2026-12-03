from flint import nmod_poly as P
from itertools import combinations
from math import prod
import sympy as S
prime=4253
Y=[3624,3134,2324,1930,1120,630]
assert S.isprime(prime) and len(set(Y))==6 and not set(Y)&{0,1}
T=P([0,1],prime)
value=lambda f,x:int(f(x))
def int0(f,x=1):
 return sum(int(a)*pow(x,i+1,prime)*pow(i+1,-1,prime)for i,a in enumerate(f.coeffs()))%prime
def hp(f,r):
 return sum(int(f[j])*sum(pow(r,k,prime)*pow(j-k,-1,prime)for k in range(j))for j in range(1,f.degree()+1))%prime
q0=T*(T-1)*(5*T*T-5*T+1)
q1=T*(T-1)*(14*T**3-21*T*T+9*T-1)
J=lambda f:P([0]+[int(f[i])*pow(i+1,-1,prime)%prime for i in range(f.degree()+1)],prime)
U=[J(q0),q1,J(q1),q0]
X=S.Symbol("X")
Jac=S.Poly(S.jacobi(6,1,1,2*X-1),X).monic()
assert all(int(c.q)%prime!=0 for c in Jac.all_coeffs())
assert P([int(c.p)*pow(int(c.q),-1,prime)%prime
          for c in reversed(Jac.all_coeffs())],prime)==prod(T-y for y in Y)

# Original divided-moment identities over Q, prior to finite reduction.
y=S.Symbol("y")
B=S.Poly(sum(S.Symbol(f"b{i}")*X**i for i in range(6)),X)
def hs(f):
    f=S.Poly(f,X)
    return (f-S.Poly(f.eval(y),X)).exquo(S.Poly(X-y,X)).integrate().eval(1)
def js(f):return S.Poly(f,X).integrate().eval(1)
assert S.expand(hs(X*B.as_expr())-y*hs(B)-js(B))==0
assert S.expand(hs(X*X*B.as_expr())-y*hs(X*B.as_expr())-js(X*B.as_expr()))==0
print("Exact divided moments force the linear Cauchy pole from the actual whole new hull.")
xall=[0,1]+Y
W={}
for x in xall:
 pp=prod(T-y for y in xall if y!=x)
 W[x]=int0(pp)*pow(value(pp,x),-1,prime)%prime
counts=[]
for m in (3,4,5):
    no_old_reflection,old_reflection=0,0
    for old4 in combinations([0]+Y,4):
        old=[1]+list(old4)
        offs=[x for x in xall if x not in old]
        assert len(offs)==3
        for a in old4:
            lam=pow(1-a,-1,prime)
            unscale=lambda x:(1-x)*lam%prime
            B=prod(T-unscale(x)for x in old)
            for sh in combinations(old,m-3):
                new=prod(T-x for x in [*sh,*offs])
                assert new.degree()==m
                ell=[sum(W[x]*int0(new,x)*value(B,unscale(x))*pow(unscale(x),j,prime)
                         for x in offs)%prime for j in range(3)]
                I0,I1=int0(B),int0(T*B)
                d=(I1*ell[0]-I0*ell[1])%prime
                n=(I1*ell[1]-I0*ell[2])%prime
                assert d!=0
                e=n*pow(d,-1,prime)%prime
                qs=[]
                for i,j in combinations(range(3),2):
                    f=B*(ell[j]*T**i-ell[i]*T**j)
                    av=value(f,e)
                    bv=hp(f,e)
                    star=[(bv*value(q,e)-av*hp(q,e))%prime for q in U]
                    qs.append((star[0]*star[1]-star[2]*star[3])%prime)
                assert sum(pow(z,prime-1,prime)for z in qs)%prime!=0
                if 0 in old:old_reflection+=1
                else:no_old_reflection+=1
    counts.append(no_old_reflection+old_reflection)
    assert (no_old_reflection,old_reflection)==(60*S.binomial(5,m-3),80*S.binomial(5,m-3))
    print(f"{m} numerical new labels: {no_old_reflection}+{old_reflection} configurations, all original pole/pilot guards live.")
assert counts==[140,700,1400] and sum(counts)==2240
print("All 2240 exact split factors have an invertible forced pole and a nonzero homogenized pilot combination.")
