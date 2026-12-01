"""Actual dense-five F9 lift with a moving degree-five rank-two release."""
import json,sys
from fractions import Fraction as F
from functools import cache
from math import prod
from pathlib import Path
from os import environ
from hashlib import sha256
ROOT=Path(__file__).resolve().parent.parent
REPO=Path(environ.get('RK_RESEARCH_DIR',ROOT))
sys.path.insert(0,str(ROOT/'erk12-twenty-r5-moving-jacobi-depth-four'))
from verify import I,ev,ip,mul,deriv,nodal,boxes
P0=REPO/'erk11-fourteen-joint-positive-shifts'/'opening.json'
assert sha256(P0.read_bytes()).hexdigest()=='cecfcb9f06d3b9d59cee5b6a57a41e3116fdf649b01489feb5ffd148a3b533f8'
D0=json.loads(P0.read_text())

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sc(p,q):return [a*q for a in p]
def row_at(D,x):return [ev(c,x)for c in zip(*D)]
def int_at(D,x):return [ev(ip(c),x)for c in zip(*D)]
def L(th,p):
    N=12*th**2-45*th+40
    a=N/(15*(th-2)**2)
    b=2/th
    v=th*a
    w=v**3*(3*v*v-15*v+20)/16
    return ev(p,a)-w*ev(p,b)
def coefficients(e,th):
    P=nodal([0,0,1,1,e])
    J0=sc(deriv(P),1/(e*e*(e-1)**2))+[0]
    G=deriv(mul(P,[-e,1]))
    d=L(th,G)
    return [x-y*(L(th,J0)/d)for x,y in zip(J0,G,strict=True)],d
def lift(e,th):
    def read(q):
        n,d=q
        den=ev(list(map(F,d)),th)
        assert den.sign() if isinstance(th,I) else den
        return ev(list(map(F,n)),th)/den
    A=[[read(v)/th for v in row]for row in D0['A']]
    D=[[read(v)*th**j for v in row]for j,row in enumerate(D0['Pi'])]
    J,gate=coefficients(e,th)
    assert gate.sign() if isinstance(gate,I) else gate
    f=row_at(D,e);b=int_at(D,e)
    D=D+[[0]*len(f)]
    D=[[p-Jj*q for p,q in zip(row,f,strict=True)]+[Jj]for row,Jj in zip(D,J,strict=True)]
    return A+[b],D,J,gate

@cache
def graft(t):
    return {tuple(sorted((*t,())))}|{tuple(sorted((*t[:i],q,*t[i+1:])))for i,u in enumerate(t)for q in graft(u)}
@cache
def size(t):return 1+sum(map(size,t))
@cache
def fact(t):return size(t)*prod(map(fact,t))
def rank(p):
    R={}
    for r in p:
        r=list(r)
        for j in range(len(r)):
            if not r[j]:continue
            if j not in R:
                R[j]=sc(r,1/r[j]);break
            h=R[j];r=[t-r[j]*s for t,s in zip(r,h,strict=True)]
    return len(R)
def check_exact():
    e,t=F(9,20),F(3)
    A,D,J,M=lift(e,t)
    n=len(A)
    E=lambda j:[int(i==j)for i in range(n)]
    assert list(map(len,A))==list(range(n))
    assert not L(t,J)
    assert ev(J,e)==1 and not (ev(J,0) or ev(J,1) or ev(ip(J),e) or ev(ip(J),1))
    assert J[-1]
    assert [row_at(D,F(x))for x in (0,1,e)]==[E(0),E(7),E(8)]
    assert int_at(D,F(1))==A[7]+[0,0] and int_at(D,e)==A[8]+[0]
    @cache
    def phi(t):
        C=[dotc(u)for u in t]
        return [prod(v[i]for v in C)for i in range(n)]
    @cache
    def dotc(t):return [dot(r,phi(t))for r in A]
    layer={()};compiled=[];counts=[]
    for k in range(1,9):
        active=sorted(t for t in layer if all(size(q)<=5 for q in t))
        counts.append(len(active))
        for t in active:
            poly=[F(0)]*8;poly[k-1]=F(k,fact(t))
            h=[p-v for p,v in zip(poly,[dot(r,phi(t))for r in D]+[0]*2,strict=True)]
            if k<=5:assert not any(h)
            else:
                assert not (ev(h,0) or ev(h,1) or ev(h,e))
                if k==6:assert not L(F(3),h)
                compiled.append(h)
        if k>=6:assert rank(compiled)=={6:2,7:4,8:5}[k]
        layer={u for t in layer for u in graft(t)}
    print('literal rational forward projection and both folds verified (theta,e)=(3,9/20)')
    print('actual projected flat source cumulative ranks 2,4,5; counts',counts)

def check_box():
    q,ys,w=boxes()
    e=1-ys[4]
    th=I(F(3)-F(1,10**8),F(3)+F(1,10**8))
    A,D,J,g=lift(e,th)
    assert g.sign()
    v=th*(12*th**2-45*th+40)/(15*(th-2)**2)
    assert all(s.sign()for s in (e,e-1,th,th-2,v,v-2))
    # Derivative of the genuine contact restriction shows actual moving H_6.
    import sympy as S
    X,T,E=S.symbols('X T E')
    N=12*T*T-45*T+40
    aa=N/(15*(T-2)**2);bb=2/T;vv=T*aa
    ww=vv**3*(3*vv*vv-15*vv+20)/16
    P=X*(X-1)*(X-E)
    l=[P.subs(X,aa)*aa**i-ww*P.subs(X,bb)*bb**i for i in range(3)]
    base=[S.Poly(z.subs(T,3),E)for z in l]
    diff=[S.Poly(S.diff(z,T).subs(T,3),E)for z in l]
    pe=lambda z:ev([F(str(w))for w in reversed(z.all_coeffs())],e)
    m=[pe(base[i])*pe(diff[j])-pe(base[j])*pe(diff[i])for i in range(3)for j in range(i+1,3)]
    assert any(z.sign()for z in m)
    print('all three mesh coefficients and independent theta guard together')
    print('nonzero H(theta)-membership/pilot-normalization pivot:',g)
    print('actual rank-two source contact moves with theta; derivative minors:',m)
    return e,th
if __name__=='__main__':
    check_exact()
    check_box()
