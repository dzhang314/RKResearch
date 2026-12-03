"""Exact literal singleton contractions and Volterra polynomial commutator controls."""
from fractions import Fraction as Q
from math import factorial as fac
from random import Random
D=Random(338711)
def choose():return Q(D.randrange(-5,6),D.randrange(1,6))
def live():
    x=choose()
    while not x:x=choose()
    return x
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def act(M,x):return [dot(row,x)for row in M]
def mul(c,x):return [a*b for a,b in zip(c,x)]
def clocks(M,c,f,r):
    nf=act(M,f);nnf=act(M,nf);S=dot(r,nnf)
    return S,[dot(r,act(M,act(M,mul(c,f)))),dot(r,act(M,mul(c,nf))),dot(r,mul(c,nnf))]
t=0
for k in (3,4):
    for trial in range(32):
        M=[[choose()if i>j+1 else live()if i==j+1 else 0 for j in range(10)]for i in range(10)]
        c=[choose()for i in range(10)]
        if trial%3==0:c[k+1]=c[k]
        f=[0 if i<k else live()if i==k else choose()for i in range(10)]
        r=[0 if i>k+2 else live()if i==k+2 else choose()for i in range(10)]
        S,stamps=clocks(M,c,f,r);assert S==f[k]*r[k+2]*M[k+1][k]*M[k+2][k+1]and S
        assert stamps==[S*c[k+i]for i in range(3)]
        R=[list(reversed(row))for row in reversed(list(zip(*M)))]
        T,z=clocks(R,[1-a for a in reversed(c)],r[::-1],f[::-1])
        assert T==S and z==[S-q for q in reversed(stamps)];t+=1
print(t,'literal ten-row triangular configurations, both delay orientations, three individual clock insertions and reflected complements; unrelated zeros and collisions allowed.')

def add(p,q):return [(p[k]if k<len(p)else 0)+(q[k]if k<len(q)else 0)for k in range(max(len(p),len(q)))]
def times(a,p):return [a*z for z in p]
def N(g,p):return add([0]+[Q(z,i+1)for i,z in enumerate(p)],times(-g,p))
def C(p):return [0]+p
def head(g,t):
    h=N(g,[1]);return add(times(g**2*(3*t-2*g),add(C(h),times(-g-t,h))),
        times(-(4*t*g*g-(g*g+2*g*t-t*t)*(2*g-t)),N(g,h)))
def beta(p,q):return sum(z*w*Q(fac(i)*fac(j),fac(i+j+1))for i,z in enumerate(p)for j,w in enumerate(q))
n=0
for g in (0,2,-1,Q(3,7),Q(-5,9)):
    for k in range(8):
        f=[0]*k+[1];Nf=N(g,f);NNf=N(g,Nf)
        assert not any(add(add(C(NNf),times(-2,N(g,C(Nf)))),N(g,N(g,C(f)))));n+=1
    for x in (1,2):
        f=head(g,g*x);F=N(g,f);FF=N(g,F);FFF=N(g,FF)
        for v in (0,g,-1,2,Q(7,4)):
            r=head(g,v);S=beta(FF,r);M=beta(FFF,r);a=beta(N(g,N(g,C(f))),r)
            assert a==(3-x)*(M+g*S);n+=1
print(n,'literal Volterra polynomial identities, including full head normalization, uncentred anchor and zero-shift controls.')
print('Physical noncancellation comes from the true ordered taps, not from these test configurations.')
