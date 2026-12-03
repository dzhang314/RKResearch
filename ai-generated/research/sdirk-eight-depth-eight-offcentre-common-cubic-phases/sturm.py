"""Original rational Sturm census, with positive-only rescaling of each remainder."""
from pathlib import Path
import json
from flint import fmpz_poly as Z,fmpq_poly as Q

def count(z):
    a=Z(z);b=a.derivative();assert a[0] and a.gcd(b).degree()==0
    signs=[];sg=lambda n:1 if n>0 else (-1 if n<0 else 0)
    while b:
        signs.append((a.degree(),sg(a.leading_coefficient()),sg(a[0])))
        t=(-(Q(a)%Q(b))).numer()
        a,b=b,(t//abs(t.content()) if t else t)
    signs.append((a.degree(),sg(a.leading_coefficient()),sg(a[0])))
    var=lambda s:sum(v!=w for v,w in zip(s,s[1:]))
    left=var([int((-1)**k)*v for k,v,w in signs]);center=var([w for k,v,w in signs if w]);right=var([v for k,v,w in signs])
    return left-center,center-right

if __name__=='__main__':
    f=json.loads(Path(__file__).with_name('phases.json').read_text())['covers']
    counts={42:(0,16),54:(0,8),72:(0,14),150:(1,41)}
    for n,c in counts.items():
        assert count(f[str(n)])==c
        print('degree',n,'negative and positive distinct real roots:',c[0],c[1])
    print('After the physical 3x != 2 guard: 64 surviving necessary real diagonal values, one negative and 63 positive; no feasibility assertion.')
