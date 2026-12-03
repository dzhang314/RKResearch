"""Independent elimination: sample literal Sylvester resultants in the clock."""
from pathlib import Path
import argparse,re,ast,json
from flint import fmpq_poly as Q,fmpz_poly as Z
ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,required=True);ap.add_argument('--lean-dir',type=Path)
a=ap.parse_args();ai=a.repo.resolve()/'ai-generated';src=a.lean_dir or ai/'lean/RKCert/ReviewedNative'
co=json.loads((ai/'research/sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/candidates.json').read_text())['factors']
def field(f,k):return re.search(r'^def '+k+r' : \w+:=(.*)$',f,re.M).group(1)
def polynomial(f,k):return Z(ast.literal_eval(field(f,k)))
def newton(u):
    x=Q([0,1]);t=Q(1);s=Q(0)
    for n in range(len(u)):
        s+=int(u[0])*t;t=t*(x-n)/(n+1);u=[b-a for a,b in zip(u,u[1:])]
    assert s.denom()==1;return Z([int(t) for t in s])
for d in [7,28]:
    phase=(ai/('lean/RKCert/ReviewedNative/SDIRK8DelayedPhaseData%d.lean'%d)).read_text()
    cert=(src/('SDIRK8BilateralGuard%d.lean'%d)).read_text()
    if d==7:
        K=polynomial(phase,'shift7N');U=polynomial(phase,'product7N');n=int(field(phase,'product7D'))
        A=-n-2*K;B=2*K-U
    else:
        n=int(field(phase,'clock28D'));A=-polynomial(phase,'clock28N');B=Z(0)
    cols=[[] for _ in range(7)];p=Z(co['d'+str(d)])
    for g in range(88):
        x=Z([0,1]);q=Z([int(B(g)),int(A(g)),n])
        t=x-g;c=t**3-6*g*t**2+3*g*g*t+4*g**3
        # The cubic norm uses n² times the original Sylvester determinant.
        values=[Z([1,-20,90,-140,70])(1-g),1-2*g,Z([1,-6,7])(g),q(g),q(1-g),
                n*(2-g)**2+3*A(g)*(2-g)+9*B(g),n*n*q.resultant(c)]
        for v,col in zip(values,cols):col.append(v)
    for key,col in zip(['gauss','half','donor','source','sink','next','cubic'],cols):
        q=newton(col);i=polynomial(cert,key+str(d)+'I');m=int(field(cert,key+str(d)+'D'))
        assert m and not (q*i-m)%p
        assert q.gcd(p).degree()==0
    print('d%d:'%d,'all seven original-field guard units verified by 88 true evaluations and exact integer division; cubic resultant degree',newton(cols[-1]).degree())
print('degree bound 3*27+2*3=87 for the original clock resultant; no residue specialization or tableau coefficient reduction')
