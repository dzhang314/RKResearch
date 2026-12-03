"""Exact five-site physical column and signed-defect reconstruction. No reverse tableau taps are reconstructed."""
from pathlib import Path
from flint import fmpq_poly as Q, fmpz_poly as Z
from fractions import Fraction
from math import factorial
import sys,hashlib
SROOT=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'
sys.path.insert(0,str(SROOT.parents[2]/'research/sdirk-eight-double-one-two-forced-donors-native'))
from seven_norm_data import polys
D,T,Y=polys(SROOT);P=Q(D);g=Q([0,1]);Z0=Q([]);one=Q([1])
def f(a):return Q(a)%P
def iv(a):
    h,u,_=f(a).xgcd(P);assert h==1 and f(u*a)==1
    return u
def solve(A,b):
    n=len(b);a=[list(w)+[r] for w,r in zip(A,b)]
    for i in range(n):
        j=next(k for k in range(i,n) if a[k][i]!=0);a[i],a[j]=a[j],a[i]
        u=iv(a[i][i]);a[i]=[f(v*u) for v in a[i]]
        for j in range(n):
            if j!=i:
                u=a[j][i];a[j]=[f(v-u*w) for v,w in zip(a[j],a[i])]
    ret=[w[-1] for w in a]
    assert all(dot(w,ret)==t for w,t in zip(A,b))
    return ret
def dot(v,w):return f(sum((a*b for a,b in zip(v,w)),Z0))
def padd(a,b):return [f((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)) for i in range(max(len(a),len(b)))]
def scale(a,r):return [f(v*r) for v in a]
def pmul(a,b):
    if not a or not b:return []
    c=[Z0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):c[i+j]+=u*v
    return list(map(f,c))
def pp(a):
    q=[one]
    for p in a:q=pmul(q,p)
    return q
def ev(a,x):
    v=Z0
    for t in reversed(a):v=f(x*v+t)
    return v
def inte(a,j):return f(sum((v*factorial(i)*factorial(j)/factorial(i+j+1) for i,v in enumerate(a)),Z0))
def degbits(v):return (v.degree(),max((abs(int(a)).bit_length() for a in v.numer()),default=0),int(v.denom()).bit_length())
def fld(x):return hashlib.sha256((';'.join(map(str,x))+';').encode()).hexdigest()
def sp(v,p=97,g0=35):
    y=0
    for a in reversed(v):y=(g0*y+int(a.p)*pow(int(a.q)%p,-1,p))%p
    return y
def run():
    y=[Q(i)/T for i in Y];x=[one-v for v in y]
    yk=[[f(v**k) for v in y] for k in range(5)]
    M=[Q(list(t)) for t in [(1680,-20160,60480,-40320),(336,-5040,20160,-20160),(112,-2016,10080,-13440),(48,-1008,6048,-10080),(24,-576,4032,-8064)]]
    nu=solve(yk,M)
    r=[g*g,f(2*(g*y[1]+(y[1]-g)*g)-y[1]**2)]
    lam=[f(a*b) for a,b in zip(nu,r)]
    rem=solve([row[2:] for row in yk[:3]],[-dot(lam,row[:2]) for row in yk[:3]])
    r+= [f(a*iv(b)) for a,b in zip(rem,nu[2:])]
    assert all(dot([f(a*b) for a,b in zip(nu,r)],row)==0 for row in yk[:3])
    C=yk[:4]+[r,[f(a*b) for a,b in zip(y,r)]]
    mu=solve(list(zip(*C[:5])),C[5]);u=[2*g*g,-4*g,one]
    q=[[Z0,Z0]+u,[Z0]+scale(u,-1),u]
    data=[solve(C[:5],[inte(pol,k) for k in range(4)]+[Z0]) for pol in q]
    e=[dot(C[5],a) for a in data];assert e[2]==0 and e[1]!=0
    a=f(-e[0]*iv(e[1]));assert fld(f(a*iv(g)-2))=='5f3e02f3939f46df68e0f1edb6090942effd5e3b5ae2df0a2e50ddd3b3a605e9'
    print('five true moment weights and signed defects',list(map(sp,nu)),list(map(sp,r)),'; actual pair sum',sp(a),flush=True)
    m=[ [f(c0+a*c1),c2] for c0,c1,c2 in zip(*data)]
    u0=padd(q[0],scale(q[1],a));un=[[ev(u0,z),ev(u,z)] for z in x]
    return y,x,nu,r,C,mu,q,data,e,a,m,un,None,None,None
