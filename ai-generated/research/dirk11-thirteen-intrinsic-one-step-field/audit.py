"""Exact low symbolic identities and split-field audits of intrinsic field recovery."""
from fractions import Fraction
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import json, subprocess, sys
from flint import nmod_poly
from sympy import QQ, Poly, cancel, fraction, symbols

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'dirk11-thirteen-k3-clock-field'))
from isolate import f as D360

def pencil(p,z):
    X=nmod_poly([0,1],p)
    j4=1-14*X+56*X**2-84*X**3+42*X**4
    j5=(2*X-1)*(1-18*X+84*X**2-132*X**3+66*X**4)
    D=nmod_poly([int(a)%p for a in D360.coeffs()],p)
    assert D.degree()==360 and D(z)==0 and D.derivative()(z)!=0 and j4(z)!=0
    g=D.gcd(j5*j4(z)-j4*j5(z));assert g==X-z
    print(f"p={p}, z={z}, Jacobi-ratio residue {int(j5(z))*pow(int(j4(z)),-1,p)%p}; gcd={g}")
pencil(331,209);pencil(109,43)

# Earlier y and later x oriented by 10x²−12x+3; exact swap point.
X=symbols('x'); Y=QQ.to_sympy(QQ(6,5))-X; T0=QQ.to_sympy(QQ(2,5))
rq=Poly(10*X**2-12*X+3,X,domain=QQ)
c0=lambda x,y:(QQ.to_sympy(QQ(1,3))-y/2)/(x*(x-y))
d0=lambda y:y/2+y**2/(6*(T0-y))
l0=lambda y:-y**3/(6*T0*(T0-y))
def checks(x,y):
    rho=-c0(y,x)/c0(x,y)
    off=(x*x/2-(1-x)*x)/y+rho*y*y/(6*(T0-y))
    for v in (d0(y)-(1-y),l0(x)-rho*l0(y),off):
        a,b=fraction(cancel(v));aa=Poly(a,X,domain=QQ);bb=Poly(b,X,domain=QQ)
        assert bb.gcd(rq).degree()==0 and aa.rem(rq).is_zero
checks(X,Y);checks(Y,X)
print("Q[x]/(10x²−12x+3): equal geometric diagonals, vanishing cross tap, compatible dirty-column scales.")

p=331; inv=lambda v:pow(v,-1,p);t0=2*inv(5)%p
seed=json.loads((ROOT/'dirk11-thirteen-k3-algebraic-tower/scalars.json').read_text())[0]
seed={k:[q%p for q in v] if isinstance(v,list) else v%p for k,v in seed.items()}
seed.update(prime=p,modulus=p,exponent=1)
sw=[0,1,3,2,*range(4,13)]
def make(old,j,t,tmp):
    conf={**seed,'old':old,'eta':t}
    if j:conf['x'],conf['y']=seed['y'],seed['x']
    dat=tmp/'in.json';out=tmp/'out.json';dat.write_text(json.dumps(conf))
    log=subprocess.check_output([sys.executable,'-B',str(ROOT/'dirk11-thirteen-f331-k3/build.py'),
                                 '--ring-data',str(dat),'--output',str(out)],text=True)
    assert '3047 conditions' in log
    v=json.loads(out.read_text());return v['A'],v['b'],v['c']

def calc(table,t):
    A,b,c=table;gamma=c[4]; y=c[2]*inv(gamma)%p
    dot=lambda a,b:sum(u*v for u,v in zip(a,b))%p
    mv=lambda v:[dot(r,v) for r in A]
    def obs(v,k):
        for _ in range(k):v=mv(v)
        return dot(b,v)
    def H(k,d):return dot([w*pow(v,k,p) for w,v in zip(b,c)],mv([pow(v,d,p) for v in c]))
    c2=[v*v%p for v in c]; e3=[(3*a-v**3)%p for a,v in zip(mv(c2),c)]
    assert all(not a for j,a in enumerate(e3) if j!=1) and e3[1]
    assert obs(e3,8) and obs([v*a%p for v,a in zip(c,e3)],8)*inv(gamma*obs(e3,8))%p==t
    q=[A[i][1]*inv(A[2][1])%p if i in (2,3,5,6,7) else 0 for i in range(13)]
    M=-gamma**4*y**3*obs(q,7)*inv(6)%p
    B=obs([pow(v,3,p) for v in c],8);tall=obs([1]*13,11)
    # Isolating the pure fifth stage yields a genuine two-exponential sequence.
    assert b[4] and A[4][2]*A[4][3]%p and c[2]!=c[3] and not A[4][1] and not A[4][4]
    assert len(set(c[k] for k,w in enumerate(b) if w))==7
    for d in range(1,15):
        assert b[4]*mv([pow(v,d,p) for v in c])[4]%p==b[4]*(A[4][2]*pow(c[2],d,p)+A[4][3]*pow(c[3],d,p))%p
    return (H(2,8),H(3,7)),B,M,tall

allH=[];alls=[]
with TemporaryDirectory() as tmp:
    for old in permutations(seed['old']):
        spec=[];rows=[]
        for ja in range(2):
            t1=make(old,ja,1,Path(tmp));s=make(old,ja,t0,Path(tmp));spec.append(s)
            hh,b1,m,c1=calc(t1,1);hh0,b0,m0,c0x=calc(s,t0)
            assert hh==hh0 and b0==(b1+m*(t0-1))%p and m0==m
            rows.append((hh,b1,b0,m,c1))
        A,b,c=spec[0];A1,b1,c1=spec[1]
        assert all(A[i][j]==A1[sw[i]][sw[j]] for i in range(13) for j in range(13))
        assert b==[b1[j] for j in sw] and c==[c1[j] for j in sw]
        assert rows[0][0]==rows[1][0] and rows[0][2]==rows[1][2] and rows[0][3]!=rows[1][3]
        allH.append(rows[0][0]); alls.extend([row[4] for row in rows])
        print(f"{old}: H28,H37={rows[0][0]}, B(2/5)={rows[0][2]}, "
              f"slopes=({rows[0][3]},{rows[1][3]}), tied tall=({rows[0][4]},{rows[1][4]})")
assert len(set(allH))==6 and len(set(alls))==12
