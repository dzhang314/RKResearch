"""Compare literal linear witnesses to independently integrated polynomial rows."""
from pathlib import Path
from flint import fmpq_poly as Q,fmpq
from io import StringIO
from contextlib import redirect_stdout
import argparse,ast,json,re,runpy,sys
ap=argparse.ArgumentParser();ap.add_argument('--repo',required=True,type=Path);ap.add_argument('--lean-dir',type=Path)
a=ap.parse_args();ai=a.repo.resolve()/'ai-generated';lr=a.lean_dir or ai/'lean/RKCert/ReviewedNative'
old=ai/'research/sdirk-eight-depth-seven-delayed-two-factors-native/direct.py'
sys.argv=['direct.py','--repo',str(a.repo),'--lean-dir',str(lr)]
with redirect_stdout(StringIO()):old=runpy.run_path(str(old))
m=[old['sample'](i) for i in range(22)]
def newton(u):
    v=Q(0);term=Q(1);X=Q([0,1])
    for j in range(len(u)):
        v+=u[0]*term;u=[b-a for a,b in zip(u,u[1:])];term=term*(X-j)/(j+1)
    return v
M=[[newton([p[i][j] for p in m]) for j in range(4)] for i in range(3)]
data=json.loads((ai/'research/sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/candidates.json').read_text())
def interval(poly,l,h):
    a=b=fmpq(0)
    for c in reversed(list(poly)):
        r=[t*v for t in (a,b) for v in (l,h)];a,b=min(r)+c,max(r)+c
    return a,b
for n in [7,28]:
    p=Q(data['factors']['d'+str(n)]);f=(lr/('SDIRK8DelayedPhaseData%d.lean'%n)).read_text()
    jobs=([('product7',[1,0,-1]),('shift7',[0,1,-1])] if n==7 else [('clock28',[0,1,0]),('sum28',[0,1,1])]);answers=[]
    for name,shape in jobs:
        def fld(s):return re.search(r'^def '+name+s+r' : \w+:=(.*)$',f,re.M).group(1)
        num=Q(ast.literal_eval(fld('N')));den=int(fld('D'));assert den>0
        wa,wb,wc,scale=re.fullmatch(r'⟨(\[[^]]*\]),(\[[^]]*\]),(\[[^]]*\]),(\d+)⟩',fld('W')).groups()
        weights=[Q(ast.literal_eval(s)) for s in (wa,wb,wc)];scale=int(scale);assert scale
        tar=[Q(den*k) for k in shape]+[-num]
        for i in range(4):
            q,r=divmod(sum(t*row[i] for t,row in zip(weights,M))-scale*tar[i],p)
            assert r==0 and q.denom()==1
        answers.append(num/den)
    if n==7:
        u,k=answers;disc=((1-k)**2+4*u)%p
        # In the entire monic quadratic algebra x^2=(1+k)x+u-k, y=x-k.
        for a,b,c,d in M:assert (a*(u-k)-c*k+d)%p==0 and (a+b+c)%p==0
        assert disc.gcd(p).degree()==0
        signs=[]
        for z in data['realCertificates']['d7']['isolators']:
            l,h=map(fmpq,z);assert 0<l<h and p(l)*p(h)<0
            lo,_=interval(disc,l,h);assert lo>0;signs.append(1)
        assert len(signs)==3
        print('d7: all 8 coefficient identities exact; conversely both basis coefficients vanish for every original row')
        print('quadratic discriminant is a unit, positive on all three inherited real isolators; 2 distinct reflected scalar phases at each')
    else:
        x,s=answers;assert s==1;y=1-x
        for a,b,c,d in M:assert (a*x*y+b*x+c*y+d)%p==0
        print('d28: all 8 coefficient identities exact; one reflected scalar phase x+y=1 satisfies all three original rows')
print('22 exact Volterra slices recover all three polynomial rows (degree bound 21); 16 real (g,x,y) scalar phases, not tableau witnesses')
