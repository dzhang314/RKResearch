"""Independently rebuild the whole new rank pencil from ordinary integrals; replay all old physical separating fibres."""
from pathlib import Path
import os,json
from fractions import Fraction as Q
from math import factorial
from importlib.machinery import SourceFileLoader
from flint import fmpz_mat as Mat,fmpz_poly as Z,nmod_poly as P

R=Path(__file__).resolve().parent
public=Path(os.environ.get('RK_PUBLIC_RESEARCH',R.parent))
old=SourceFileLoader('earlierPhysicalFive',str(public/'sdirk-eight-depth-nine-both-heads-live/direct.py')).load_module()
rank=json.loads((R.parent/'sdirk-eight-depth-eight-adjacent-singleton-rank-pencils'/'original.json').read_text())
def hop(g,f):
    o=[Q(0)]*(len(f)+1)
    for i,c in enumerate(f):o[i]-=g*c;o[i+1]+=c/(i+1)
    return o
def mark(q,f):return [a-q*b for a,b in zip([Q(0)]+f,f+[Q(0)])]
def h(g,t):
    n=hop(g,[Q(1)]);a=mark(g*(1+t),n);b=hop(g,n);k=4*t-(1+2*t-t*t)*(2-t)
    return [2*(3*t-2)*i-2*k*j for i,j in zip(a,b)]
def bil(f,b):return sum(x*y*Q(40320*factorial(i)*factorial(j),factorial(i+j+1)) for i,x in enumerate(f)for j,y in enumerate(b))
def lit(g,u,v):
    f=h(g,u);w=hop(g,f);s=hop(g,w);b=hop(g,[Q(1)]);v1=mark(g*(1+v),b)
    rows=[hop(g,hop(g,b)),hop(g,v1),mark(g*(1+2*v),v1)]
    T=[[bil(a,r)for a in [w,s,mark(0,w)]] for r in rows]
    assert all(t.denominator==1 for r in T for t in r)
    m=bil(hop(g,s),h(g,v))/(-4);l=Q(int(Mat([[int(t)for t in r]for r in T]).det()),7168*g**5)
    assert m.denominator==l.denominator==1;return int(m),int(l)
def interp(z):
    p=[Q(0)]*len(z);v=[Q(1)]
    for i in range(len(p)):
        for j,a in enumerate(v):p[j]+=a*z[0]
        v=[(a-i*b)/(i+1) for a,b in zip([Q(0)]+v,v+[Q(0)])]
        z=[b-a for a,b in zip(z,z[1:])]
    assert all(q.denominator==1 for q in p);return list(map(int,p))
def sec(g,u):
    v=[lit(g,u,j)for j in range(4)]
    return [interp(list(a))for a in zip(*v)]
def syl(a,b):return int(Mat([[0]*j+v[::-1]+[0]*(2-j)for v in (a,b)for j in range(3)]).det())
def main():
    for u in (1,2):
        other=Z([sum(a*u**j for (k,j,t),a in rank['projections'][1][0] if k==i) for i in range(43)])
        for g in range(1,50):
            m,l=sec(g,u)
            assert syl(m,l)==56*g**2*int(other(g))
        records=[q for q in old.data if q['u']==u];target=Z([0,1])**(12 if u==1 else 24)
        for q in records:target*=Z(q['diagonal'])**(2 if len(q['diagonal'])==4 else 1)
        assert other*target.leading_coefficient()==target*other.leading_coefficient()
        print('lost ratio',u,'49 independent original integer padded 6x6 evaluations reproduce entire short section, including all factor multiplicities.')
        for r in records:
            g0,p=r['g'],r['p'];G=P(r['diagonal'],p);assert G.degree()==len(r['diagonal'])-1 and G(g0)==0 and G.derivative()(g0)
            m,l=[P([int(v)%p for v in q],p)for q in sec(g0,u)];assert m.degree()==l.degree()==3
            h=P([1],p)
            for d in r['parts']:
                v=P(d['v'],p);assert v.factor()[1]==[(v,1)];h*=v
                old.fiber(r,d)
            assert m.gcd(l)==h and h.gcd(h.derivative()).degree()==0
            print('p,g',p,g0,'whole original common M,L opposite fibre:',[len(t['v'])-1 for t in r['parts']],'; literal six-site row recovery, both square and both nodal checks passed.')
    print('No degree-162/204 or 72/90 auxiliary resultant, other-head visibility assumption, or positive weight premise.')
if __name__=='__main__':main()
