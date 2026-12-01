"""Finite-place audit of the two conjugate eta=0 midpoint-first meshes."""
from itertools import permutations
from sympy import symbols, factor, integrate, Rational
X=symbols('X')
T=X*X-Rational(6,5)*X+Rational(3,10)
assert integrate(X*T,(X,0,1))==integrate(X*X*T,(X,0,1))==0
assert factor(integrate(X*(X-1)*T,X))==X**2*(X-1)**2*(4*X-3)/20
def mul(a,b,q):
    t=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):t[i+j]=(t[i+j]+x*y)%q
    return t
def nodal(xs,q):
    t=[1]
    for a in xs:t=mul(t,[-a,1],q)
    return t
def eval0(A,x,q):
    acc=0
    for f in A[::-1]:acc=(acc*x+f)%q
    return acc
def integr(A,q):
    return sum(v*pow(i+1,-1,q)for i,v in enumerate(A))%q
def solve(A,t,q):
    M=[r+[v]for r,v in zip(A,t)]
    for j in range(len(t)):
        i=next((i for i in range(j,len(t))if M[i][j]),None)
        if i is None:return
        M[j],M[i]=M[i],M[j]
        M[j]=[v*pow(M[j][j],-1,q)%q for v in M[j]]
        for i in range(len(t)):
            if i!=j:M[i]=[(v-M[i][j]*w)%q for v,w in zip(M[i],M[j])]
    return [r[-1]for r in M]
def instance(q,u):
    div=lambda a,b:(a*pow(b,-1,q))%q
    p=div(1,2);s=div(p,u);r=(div(6,5)-u)*s%q;t=div(3*s,4)
    seed=[p,s,t,r]
    if len(set(seed+[0,1]))!=6:return
    H=nodal(seed,q);J=[0,1,-1]
    V=mul(H,J,q)
    mu=[integr([0]*j+V,q) for j in range(6)]
    T=solve([[mu[i+j]for j in range(3)]for i in range(3)],[-mu[i+3]for i in range(3)],q)
    if T is None:return
    T.append(1)
    new=[x for x in range(q)if eval0(T,x,q)==0]
    if len(new)!=3 or len(set(seed+new+[0,1]))!=9:return
    out=[];J2=mul(J,J,q)
    for l,w in permutations([r]+new,2):
        Q=nodal([x for x in seed+new if x not in [p,l,w]],q)
        D=mul(J2,[l*(1-l)%q,-div(2,3),div(2,3)],q)
        out.append((l,w,integr([0]+mul(D,Q,q),q)))
    if not all(t[-1]for t in out):return
    return seed,T,new,out
if __name__=='__main__':
    expected=[
        (23,11,[12,22,5,19],[14,18,20,1],[2,6,18],[7,1,12,10,12,8,16,9,19,3,5,19]),
        (29,23,[15,12,9,11],[10,17,0,1],[18,19,21],[23,15,10,17,26,7,15,17,19,11,1,10])]
    for q,u,seed,C,new,out in expected:
        assert q in (23,29) and (10*u*u-12*u+3)%q==0 and (20*u-12)%q
        actual=instance(q,u)
        assert actual is not None
        assert actual[:3]==(seed,C,new)
        residues=[r[-1]for r in actual[-1]]
        assert residues==out and len(residues)==12 and all(residues)
        print('good simple place',q,u,'12 exact nonzero tail residues:',residues)
