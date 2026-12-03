"""Independent rational Volterra rows, bounded interpolation, and real Sturm counts."""
import argparse,ast,json,re
from pathlib import Path
from flint import fmpq_poly as Q,fmpq
ap=argparse.ArgumentParser()
ap.add_argument('--repo',type=Path,required=True)
ap.add_argument('--lean-dir',type=Path,help='optional staged native source directory')
a=ap.parse_args();ai=a.repo.resolve()/'ai-generated'
nat=a.lean_dir or ai/'lean/RKCert/ReviewedNative'
coef=json.loads((ai/'research/sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/candidates.json').read_text())['factors']
d,e,l=(Q(coef[k]) for k in ('d7','d28','L'))
leaves={}
for k in range(2):
    f=(nat/('SDIRK8DelayedCorners%d.lean'%k)).read_text()
    for n,x,y,s in re.findall(r'def leaf([01])([01])([01]) : ZP:=([^\n]+)',f):
        key=tuple(map(int,(n,x,y)));assert key not in leaves
        leaves[key]=Q(ast.literal_eval(s))
assert len(leaves)==8 and max(p.degree() for p in leaves.values())<=21
one=Q([1]);t=Q([0,1])
def sample(g):
    def prop(h,n):
        for _ in range(n):h=h.integral()-g*h
        return h
    def val(h):return 40320*h.integral()(1)
    tall=val(prop(one,7));u2=prop(one,2);u3=prop(one,3);u4=prop(one,4)
    def cov(x,y):
        z=fmpq(3*y+g-1,2)
        def observe(ax,cz):
            h=one
            for i in range(7):
                h=(t-x)*h if ax and i==2 else (t-z)*h if cz and i==3 else prop(h,1)
            return val(h)
        return 2*(tall*observe(1,1)-observe(1,0)*observe(0,1))
    def delays(x,y):
        front=(t-x)*u2
        alpha=val(prop(front,4));beta=val(prop((t-y)*u4,2))
        v=tall*front-alpha*u3
        def w(h):return tall*val(prop((t-y)*h,2))-beta*val(prop(h,3))
        return w(v),w(t*v)
    rows=[[],[],[]]
    for x,y in [(0,0),(1,0),(0,1),(1,1)]:
        j,k=delays(x,y)
        assert j==leaves[0,x,y](g) and k==leaves[1,x,y](g)
        for row,z in zip(rows,[cov(x,y),j,k]):row.append(z)
    return [[d0-b-c+a,b-a,c-a,a] for a,b,c,d0 in rows]
def det3(mat):
    (a,b,c),(d,e,f),(h,i,j)=mat
    return a*(e*j-f*i)-b*(d*j-f*h)+c*(d*i-e*h)
for g in range(-58,59):
    m=sample(g)
    dd=[(-1)**i*det3([r[:i]+r[i+1:] for r in m]) for i in range(4)]
    assert dd[0]*dd[3]-dd[1]*dd[2]==-5800621768704*g**12*l(g)**4*d(g)**2*e(g)
print('direct polynomial integration: 117 original rational diagonal slices, 8 delayed corners per slice, all agree with literal Lean data')
print('all 117 full affine minor identities hold; determinant degree at most 116 before cancellation, right side degree 82')
def variations(xs):
    seq=[v>0 for v in xs if v];return sum(a!=b for a,b in zip(seq,seq[1:]))
def counts(p):
    seq=[p,p.derivative()]
    while True:
        r=-(seq[-2]%seq[-1])
        if not r:break
        seq.append(r/abs(r.leading_coefficient()))
    assert seq[-1].degree()==0 and p(0)!=0
    n=variations([(-1)**q.degree()*q.leading_coefficient() for q in seq])
    z=variations([q(0) for q in seq]);h=variations([q.leading_coefficient() for q in seq])
    return (n-z,z-h),(n,z,h)
assert d.gcd(e).degree()==0
for p,num in [(d,3),(e,10)]:
    pair,v=counts(p);assert pair==(0,num) and p.degree() in (7,28)
    print('Sturm d%d:'%p.degree(),'variations (-infinity,0,+infinity)',v,'negative/positive distinct roots',pair)
print('disjoint, squarefree degree-7 and degree-28 roots: exactly 13 real diagonal candidates, all positive; no existence claim')
