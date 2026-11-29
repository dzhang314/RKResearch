"""Check variable-clock specializations with the original builder (not a resampler)."""
from math import factorial
from pathlib import Path
from tempfile import TemporaryDirectory
import json,sys,subprocess

root=Path(__file__).resolve().parent.parent
tower=root/'dirk11-thirteen-k3-algebraic-tower'
builder=root/'dirk11-thirteen-f331-k3/build.py'
def reduce_tableau(t,p):
    return ([[v%p for v in row] for row in t['A']],[v%p for v in t['b']],[v%p for v in t['c']])
def two(A,b,c,p):
    # Root with five leaf children and one 6-vertex bush child: gamma=12*6.
    return (72*sum(w*pow(x,5,p)*sum(v*pow(y,5,p) for v,y in zip(row,c))
                   for w,x,row in zip(b,c,A))-1)%p
def rank_two(A,c,p,y,eta):
    """The two outer products, directly in physical coordinates from the tied literal."""
    gamma=c[4]; dirty=1; first_y=2; origin=0; ghost=[2,3,5,6,7]
    inv=lambda z:pow(z,-1,p)
    q=[(A[i][dirty]*inv(A[first_y][dirty]) if i in ghost else 0)%p for i in range(13)]
    def dy(t):return (y*inv(2)+y*y*inv(6*(t-y)))%p
    def lam(t):return -y**3*inv(6*t*(t-y))%p
    return [[(A[i][j]+gamma*q[i]*((dy(eta)-dy(1))*(int(j==first_y)-int(j==origin))+
                                     (lam(eta)-lam(1))*(int(j==dirty)-int(j==origin)))+
              gamma*(eta-1)*inv(2)*int(i==dirty)*(int(j==dirty)+int(j==origin)))%p
             for j in range(13)] for i in range(13)]
def check(seed):
    p=seed['prime'];x=seed['x']%p;y=seed['y']%p
    name='p331-e256-tied.json' if p==331 else f'p{p}-e256.json'
    t=json.loads((tower/'literals'/name).read_text())
    A0,b0,c0=reduce_tableau(t,p)
    assert c0[4] and c0[1]==c0[4]
    assert all(not row[1] for row,w in zip(A0,b0) if w)
    ref=two(A0,b0,c0,p);assert ref
    def linear12(A,b):
        v=[1]*13
        for _ in range(11):v=[sum(m*z for m,z in zip(row,v))%p for row in A]
        return sum(w*z for w,z in zip(b,v))%p
    if p==331: assert linear12(A0,b0)==304
    if p==331:
        old=json.loads((tower/'literals'/'p331-e256.json').read_text())
        assert seed['eta']%p==1 and seed['eta']!=1
        assert (old['c'][1]-seed['eta']*old['c'][4])%old['characteristic']==0
        assert two(*reduce_tableau(old,p),p)==ref
    # Two unequal clock tests, one deliberately coincident with the
    # *other* Radau clock. There is no T-x denominator.
    cases=(2,x)
    assert len(set(cases))==2 and all(u not in (0,1,y) for u in cases)
    for u in cases:
        low={k:(v%p if isinstance(v,int) else [a%p for a in v]) for k,v in seed.items()}
        low.update(prime=p,exponent=1,modulus=p,eta=u)
        with TemporaryDirectory() as tmp:
            conf=Path(tmp)/'seed.json';lit=Path(tmp)/'tableau.json'
            conf.write_text(json.dumps(low))
            run=subprocess.run([sys.executable,'-B',str(builder),'--ring-data',str(conf),'--output',str(lit)],
                               check=True,stdout=subprocess.PIPE,text=True)
            assert '3047 conditions' in run.stdout
            A,b,c=reduce_tableau(json.loads(lit.read_text()),p)
        assert A==rank_two(A0,c0,p,y,u)
        assert b==b0 and c[:1]+c[2:]==c0[:1]+c0[2:] and c[1]==u*c0[4]%p
        assert all(ra==rb and ra[1]==0 for ra,rb,w in zip(A,A0,b) if w)
        assert two(A,b,c,p)==ref
        if p==331 and u==2:
            assert linear12(A,b)==45
            print("331: linear stability coefficient [z^12] is 304 for eta=1 and 45 for eta=2")
    return p,x,y,ref
for seed in json.loads((tower/'scalars.json').read_text()):
    p,x,y,ref=check(seed)
    print(f"{p}: eta=2,{x} (y={y}); rank-two entry match, 3047 checks each; invariant 12*(6)-tree defect {ref}",flush=True)
