"""Independent scalar integration and literal ten-stage support checks."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
from importlib.machinery import SourceFileLoader
from itertools import product
from random import Random

root=Path(__file__).resolve().parent
a=SourceFileLoader('original_chain_pencil_controls',str(root.parent/'sdirk-eight-offcentre-physical-rank-pencils-native'/'direct.py')).load_module()
def hop(p,g):
    return [x/(i or 1)-g*y for i,(x,y)in enumerate(zip([Q(0)]+p,p+[Q(0)]))]
def head(g,t):
    n=hop([Q(1)],g);a0=[v-(g+t)*w for v,w in zip([Q(0)]+n,n+[Q(0)])];b0=hop(n,g)
    # Native coefficient uses the dimensional shift t, not t/g.
    return [g*g*(3*t-2*g)*j-(4*g*g*t-(g*g+2*g*t-t*t)*(2*g-t))*k for j,k in zip(a0,b0)]
def integral(p,r):
    return sum(z*v*Q(factorial(i)*factorial(j),factorial(i+j+1))for i,z in enumerate(p)for j,v in enumerate(r))
def literal_slide():
    count=0
    for g in map(Q,(-3,-1,1,2,4)):
        for t,u in product(map(Q,(-2,0,1,3)),repeat=2):
            h=head(g,t);r=head(g,u)
            def word(s):
                p=h
                for k in s:p=hop(p,g)if k=='N'else [Q(0)]+p
                return integral(p,r)
            assert word('NCN')-word('CNN')==word('NNN')+2*g*word('NN')+g*g*word('N')
            count+=1
    # Check the operator coefficient on every monomial separately, without
    # identifying the commutator of two arbitrary tableau matrices with J^2.
    for g in map(Q,(-4,-1,1,2,3)):
        for i in range(9):
            p=[Q(0)]*i+[Q(1)];n=hop(p,g);nn=hop(n,g);nnn=hop(nn,g)
            left=hop([Q(0)]+n,g);right=hop(hop([Q(0)]+p,g),g)
            assert [v-z for v,z in zip(left,right)]==[a0+2*g*b0+g*g*c0 for a0,b0,c0 in zip(nnn,nn+[Q(0)],n+[Q(0)]*2)]
    print(count,'exact two-ended scalar integration checks and 45 individual monomial operator checks passed.')
def graph():
    rng=Random(9190204);both=twice=scan=boundary=discrepancy=0
    for j in range(360):
        n,c,r,b,p,l,x,y,P,V=a.fixture(None,j,rng);nr=a.tr(n)
        h=x[3]==0;v=y[6]==0;D=a.dot(y,a.mul(n,a.mul(n,x)))
        if h and not v and x[4]:
            assert D==y[6]*n[6][5]*n[5][4]*x[4]!=0;twice+=1
        if v and not h and y[5]:
            assert D==y[5]*n[5][4]*n[4][3]*x[3]!=0;twice+=1
        if h and v:
            both+=1
            def w(s):
                q=x
                for k in s:q=a.mul(n,q)if k=='N'else [t*z for t,z in zip(c,q)]
                return a.dot(y,q)
            assert not any(w(s)for s in ('NN','NNN','NCN','CNN'))
            assert w('N')==y[5]*n[5][4]*x[4]
            if w('N'):discrepancy+=1
            else:
                assert x[4]==0 or y[5]==0;boundary+=1
        # Independent support-only controls for the initial and reflected final
        # five sites: starting vectors need not be genuine order-eight heads.
        f=[0]*5+[rng.randrange(-3,4)for _ in range(5)]
        z=[rng.randrange(-3,4)for _ in range(5)]+[0]*5
        for mask in product((0,1),repeat=4):
            ff=f;zz=z
            for i,m in enumerate(mask):
                ff=[(cc-c[5+i])*q for cc,q in zip(c,ff)]if m else a.mul(n,ff)
                zz=[(rr-r[4-i])*q for rr,q in zip(r,zz)]if m else a.mul(nr,zz)
            assert not any(a.mul(n,ff)) and not any(a.mul(nr,zz));scan+=2
    assert both and twice and discrepancy and boundary and discrepancy+boundary==both
    print('360 literal matrix fixtures;',scan,'one-sided five-slot masks;',twice,'nonzero two-hop singleton products.')
    print(both,'both-delayed graph-only fixtures:',discrepancy,'violate the scalar commutator,',boundary,'miss at least one five-site window. No order assumed of fixtures.')
if __name__=='__main__':literal_slide();graph()
