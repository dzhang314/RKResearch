"""Exact real root brackets and actual original word audit for the two twins."""
import sympy as S
from flint import arb,ctx,fmpq
from itertools import combinations,product
from math import prod
from early import early,nodes

ctx.dps=230
Q=S.Rational
q=lambda v:arb(fmpq(int(v.p),int(v.q)))
z,o=arb(0),arb(1)

def AB(v):
    if isinstance(v,arb):
        return v
    return q(Q(v))

def ev(f,x):
    a=z
    for v in f[::-1]:
        a=a*x+AB(v)
    return a
def ip(f):
    return [z]+[AB(x)/(i+1)for i,x in enumerate(f)]
def J(f,m=0):
    return sum((v/(i+m+1)for i,v in enumerate(f)),z)
def nd(s):
    a=[o]
    for x in s:
        a=[-x*a[0]]+[v-x*w for v,w in zip(a,a[1:])]+[a[-1]]
    return a
def dot(x,y):
    return sum((a*b for a,b in zip(x,y)),z)
def eq(x,y):
    dx=x-y
    assert 0 in dx and abs(dx)<arb("1e-45"),dx
def out(a):
    return a.str(13,radius=False)
def bracket(f,N,d):
    a=q(Q(N,10**d));b=q(Q(N+1,10**d))
    fa,fb=f(a),f(b)
    assert fa*fb<0
    return arb(q(Q(2*N+1,2*10**d)),q(Q(1,2*10**d)))

s=a=Q(2,5)
t=Q(7,5)
gammaS=Q(-1,2)
E,F=Q(1,3),Q(1,7)
u,beta,more,_=early(s,a,Q(6,5),Q(1,10),Q(1,60),E,F,gammaS,Q(1,5))
gamma,G,M,c,nom,C0=more(t)
assert u==Q(387,355) and beta==Q(8231953,6140529)
print("original p/s quadratic contrasts and paid real u; literal feature ranks 6,7,8")
S0,W=nodes(s,u,t,gammaS,beta,gamma)
p=bracket(lambda x:ev(S0,x),
  4395468482739005469215040347331803008672814289493391968283598276158955663944768934162896157932564179767669117396477248281849821895410927769509598771221327984706,160)
assert 0 not in ev([i*w for i,w in enumerate(S0)if i],p)
W4=W(p,AB)
tail=[bracket(lambda x:ev(W4,x),N,100)for N in (
 855907427395834858631728431035996831767989345898744919134421015233137809273102696809827508135054343,
 3133021034242072270479401251499284655153688313624101382815499197577344392152605804245878777502700076,
 6942732660604564185942066275483389424186565599862382963603401864708280841438311743757095949866659358,
 9095961007005757407433944621753973551929616576674969505913962275131883513300412010432835698777682961)]
Y=[p,p*q(s),p*q(u),p*q(t),*tail,o,z]
g=[J(nd(Y[j] for j in range(10)if i!=j))for i in range(10)]
lam=[w/prod(v-x for j,x in enumerate(Y)if i!=j)for i,(v,w)in enumerate(zip(Y,g))]
gap=min(abs(v-w)for v,w in combinations(Y,2))
mass=min(map(abs,lam))
assert gap>arb(".039") and mass>arb(".024")
assert min(lam)<0<max(lam)
for d in range(12):
    eq(dot(lam,[x**d for x in Y]),o/(d+1))
for i,w in enumerate((gammaS,beta,gamma),1):
    eq(g[i]/g[0],q(w))
print("exact simple physical quintic and four independent W4 brackets; signed live ten-node degree-11 rule")
print("physical p",out(p),"tail",*[out(v)for v in tail],"min gap",out(gap),"min |mass|",out(mass))

M0=[[q(v)for v in row]for row in M.inv().tolist()]
p0,pS=list(map(q,c(Q(1)))),list(map(q,c(s)))
def target(y,rat):
    i=[y,y*y/2,y**3/3,z,y**4/4,z,z,z]
    e=[((y-q(s))*a+(o-y)*b)/(o-q(s))for a,b in zip(p0,pS)]
    return [a+b/rat for a,b in zip(i,e)]
G=[list(map(q,row))for row in G]
cl=list(map(q,C0))
for gi,x in zip(g[4:8],tail):
    y=x/p
    G.append([dot(row,target(y,gi/g[0]))for row in M0]+[z]*(len(G)-8))
    cl.append(y)
G.extend([[o/p]+[z]*(len(G)-1),[z]*(len(G)+1)])
cl.extend([o/p,z])
assert len(G)==len(cl)==14 and list(map(len,G))==list(range(14))
for c0,row in zip(cl,G):
    eq(sum(row,z),c0)

pool=lambda vv:[(vv[2]+vv[4])/2,(vv[3]+vv[5])/2,*vv[6:12]]
Wrd={"":([o]*14,o)}
for k in range(1,6):
    for letters in product("LY",repeat=k):
        name=''.join(letters)
        v,cf=Wrd[name[1:]]
        if name[0]=='L':
            v,cf=[dot(row,v)for row in G],cf/k
        else:
            v=[c*w for c,w in zip(cl,v)]
        Wrd[name]=v,cf
        if k<=4:
            errors=[a-cf*(yy/p)**k for a,yy in zip(pool(v),Y[:8])]
            if k<=2:
                for value in errors:
                    eq(value,z)
            if k==3:
                for i,value in enumerate(errors):
                    eq(g[i]*value,g[0]*errors[0])
            if k==4:
                for i,value in enumerate(errors):
                    y=Y[i]/p
                    eq(g[i]*value,((y-q(s))*g[0]*errors[0]+(1-y)*g[1]*errors[1])/(1-q(s)))
print("all 30 actual nonconstant L/Y words through four on eight pooled sites; both physical twins rough")
