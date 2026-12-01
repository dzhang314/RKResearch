"""Symbolic exact original local matrices; arbitrary skips and signed/zero coordinates included."""
from flint import fmpz_mpoly_ctx
ctx=fmpz_mpoly_ctx.get(('g','u','v','a','b','k','x','z','m','n','o','t','s'));g,u,v,a,b,k,x,z,m,n,o,t,s=ctx.gens()
def mul(A,b):return [sum((y*z for y,z in zip(row,b)),ctx.constant(0)) for row in A]
def mask(A,p):return [v*w for v,w in zip(A,p)]
def minus(a,b):return [u-v for u,v in zip(a,b)]
def commR(A,C,n):
 # [A,CA-AC-A²] n, computed as two actual compositions rather than using its simplified formula.
 def R(w):return minus(minus(mask(C,mul(A,w)),mul(A,mask(C,w))),mul(A,mul(A,w)))
 return minus(mul(A,R(n)),R(mul(A,n)))
N=[[0,0,0,0,0],[u,0,0,0,0],[v,0,0,0,0],[x-a-b,a,b,0,0],[z-m-n-k,m,n,k,0]]
h=mul(N,[1]*5);c=[g+w for w in h];A=[[y+(g if i==j else 0) for j,y in enumerate(row)] for i,row in enumerate(N)]
assert h==[0,u,v,x,z];Nh=mul(N,h);W=mul(N,mask(h,h));Y=a*u+b*v;Z=a*u**2+b*v**2
assert Nh[3]==Y and W[3]==Z and mul(N,Nh)[3]==0
assert Z-v*Y==a*u*(u-v) and Z-u*Y==b*v*(v-u)
E=commR(A,c,h);assert E[:4]==[0]*4 and E[4]==k*((2*x-z)*Y-Z)
assert 2*E[4]+k*(2*Z-x*Y)==k*(3*x-2*z)*Y
print('literal five-row [A,R]N1 and shifted row 2 verified with arbitrary chronological skips')
N=[[0,0,0],[t,0,0],[2*t-s,s,0]];A=[[y+(g if i==j else 0) for j,y in enumerate(row)] for i,row in enumerate(N)];h=mul(N,[1]*3);c=[g+y for y in h];d2=minus([2*y for y in mul(A,c)],mask(c,c));nd=mul(N,d2)
U=(4*t*g**2-(g**2+2*g*t-t**2)*(2*g-t));assert (g**2*h[2]*d2[2]-(g**2+2*g*t-t**2)*nd[2])==t*(s*U-2*g**2*t*(3*t-2*g))
G=3*u;T=2*u;assert 4*T*G**2-(G**2+2*G*T-T**2)*(2*G-T)==4*u**3
print('singleton physical feed and impossible simultaneous zero coefficient confirmed in the original integer polynomial ring')
