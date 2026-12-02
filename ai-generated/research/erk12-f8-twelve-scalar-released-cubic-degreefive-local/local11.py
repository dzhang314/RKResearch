"""Exact local full original fifth word prefix, before actual cardinal attachment."""
from growth11 import *
from sympy import jacobi,gcd

K=QQ;S=K.zero;U=K.one
q=lambda v:K.convert(Q0(v))
ANCHOR=['31/20','1/2','7/5','-3/8','-1/2','-1/2','3/20','23/20']
P,B=base11(K,*map(q,ANCHOR))
w=B[0][-1]
assert not ev(P,w,K) and len(P)==3 and P[2]
F=exquo(P,[-w,U],K); assert len(F)==2 and F[1]
x=-F[0]/F[1]
B=add(K,B,x)
B=add(K,B,q('17/10'))
y,c,G,C,_=B
assert len(y)==8 and all(c) and not any(not t for t in y)
assert cho(V(y,c,True),K)==list(range(8))
p=[S,*y]; G0=[[]]+[[a-sum(g,S),*g]for a,g in zip(y,G)]
assert list(map(len,G0))==list(range(9))
assert all(sum(g,S)==a for g,a in zip(G0,p))
W={'':([U]*9,U,[S])}
for n in range(1,6):
    for t in product('LY',repeat=n):
        t=''.join(t);vv,a,pp=W[t[1:]]
        if t[0]=='Y': B0=([u*v for u,v in zip(vv,p)],a,[S,*pp])
        else:
            s=[dot(g,vv,K)for g in G0];n0=a/n
            ll=[S]
            for j,h in enumerate(trim(pp)):
                assert j<=3
                ll=padd(ll,sc(C[j+3 if j<3 else 7],h),K)
            if n>1:ll=padd(ll,sc(C[n-2 if n<5 else 6],a),K)
            B0=(s,n0,ll)
        W[t]=B0
        vv,a,pp=B0
        assert not vv[0]
        assert all(vv[i+1]==a*u**n+ev(pp,u,K)/d for i,(u,d) in enumerate(zip(y,c)))
        assert len(trim(pp))-1 <= (n-1 if n<5 else 5)
assert len(W)==63 and any(len(trim(p))>=6 for (v,a,p) in W.values())
print('literal eight effective local cells: 63 actual words, true P2 cubic/P3 quartic and new degree-five fifth')
print('strict noncollision x defined by exact desaturation; full actual 8×8 nonorigin frame')

E=[prod((a-b for b in y if a!=b),start=U)for a in y]
mu=[sum((g*x**j/d for g,x,d in zip(c,y,E)),S)for j in range(8)]
T=symbols('T')
P=[]
for j in range(3,8):
    f=Poly(jacobi(j,1,1,2*T-1),T,domain=QQ)
    P.append(Poly(sum(f.nth(k)*K.to_sympy(mu[k])*T**k for k in range(j+1)),T,domain=QQ))
h=P[0]
for a in P[1:]:h=gcd(h,a)
assert h.degree()==0
print('fixed local prefix has no actual W2 cardinal lift at any nonzero scale; five exact Jacobi polynomials coprime')
