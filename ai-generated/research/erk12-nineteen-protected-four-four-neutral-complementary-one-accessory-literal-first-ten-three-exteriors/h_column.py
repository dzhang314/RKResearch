"""The repeated h-peer column, calibrated at a, in the five folded reflected readings."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/
    "erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-one-raw-later"))
from exactbase import *
from replay import d4
from polynomial import P0
from itertools import permutations
def model(perm,order):
    clear();a,q,c,d,e=[roots[k] for k in perm];hon=dict(H=q,C=c,D=d,E=e)
    s={j:Q(1-i) for j,i in hon.items()}|dict(I=Q(T));z,t,u,y,x=[s[j] for j in 'IHCDE']
    nd=[K(0),*roots,K(1)]
    def card(i,nd):
        f=monic(k for k in nd if k!=i);return [v/ev(f,i) for v in f]
    b={j:Q(J(card(i,nd),K(1))) for j,i in hon.items()}|dict(I=Q(0))
    ff=monic(nd[:-1]);fa=monic(i for i in nd if i!=q and i!=1);dp=ev(fa,q);Gf=lambda i:J(ff,i)
    k={j:Q((J(fa,i)-Gf(i)*J(fa,a)/Gf(a))/dp) for j,i in hon.items()}
    o=dict(H=Q(0),D=b['D']*y*y*(y/x-Q(K(3)/2)),E=-b['E']*x*x/2,I=Q(1))
    assert k['C'] and k['H'] and (y-u)*o['D']*k['D']+(x-u)*o['E']*k['E']
    o['C']=-sum(o[j]*k[j]*(s[j]-z) for j in 'DE')/(k['C']*(u-z))
    k['I']=-sum(o[j]*k[j] for j in 'CDE')
    sr={j:o[j]/(s[j]-t) for j in 'ICDE'}
    sr['H']=-sum(sr[j]*k[j] for j in 'ICDE')/k['H']
    for gv in [o['C'],sr['H'],*(z-s[j] for j in hon)]:en(gv.n)
    A0={(i,j):Q(0) for i in s for j in s}
    def rhs(j):return [b[j]*s[j]**2/2+o[j],b[j]*s[j]**3/3+Q(2)*x*o[j]/3]
    A0['E','D']=rhs('D')[0]/(b['E']*x)
    assert not b['E']*x*x*A0['E','D']-rhs('D')[1]
    ed=[(order[i],order[j]) for i in range(3) for j in range(i)]
    def lag(i,r,nodes):
        ret=Q(1)
        for j in nodes:
            if j!=i:ret*=(r-s[j])/(s[i]-s[j])
        return ret
    def test(taps):
        A=dict(A0)
        for ij,v in zip(ed,taps):A[ij]=v
        for j in order:
            v0,v1=rhs(j);v0-=sum(b[i]*s[i]*A[i,j] for i in order);v1-=sum(b[i]*s[i]**2*A[i,j] for i in order)
            A['D',j]=(v1-x*v0)/((y-x)*b['D']*y)
            A['E',j]=(v0-b['D']*y*A['D',j])/(b['E']*x)
        def adv(j,v):return sum(A[j,i]*v[i] for i in s)
        def col(j,v):return sum(A[i,j]*v[i] for i in s)
        def off(j,row,nodes):
            return row[j]/sr[j]-sum(lag(i,s[j],nodes)*row[i]/sr[i] for i in nodes)
        def rr(n):return {j:sum(b[i]*s[i]**(n-1)*A[i,j] for i in s)-b[j]*s[j]**n/n for j in s}
        om={j:col(j,o) for j in s};r4=rr(4);r5=rr(5)
        res={}
        for j in 'CH':
            res['Om'+j]=off(j,om,'IDE');res['r4'+j]=off(j,r4,'IDE')
        res['r5']=off('H',r5,'ICDE')
        return res
    v0=test([0]*len(ed));cols=[]
    for l in range(len(ed)):
        e0=[0]*len(ed);e0[l]=1
        v1=test(e0);cols.append({k:v1[k]-v0[k] for k in v0})
    return {k:[w[k] for w in cols]+[v0[k]] for k in v0}
def aspoly(f):
    cc=[{} for _ in range(f.degrees()[0]+1)]
    for (i,j,k),v in f.terms():
        assert j==0;cc[i][k]=v
    return P0([K(fmpq_poly([r.get(i,0) for i in range(max(r)+1)])) if r else K(0) for r in cc])
def run(p,order):
    rows=model(p,order)
    no=['OmC','r4C','OmH','r4H','r5']
    sel={'CHI':['r4H','0124'],'CIH':['0123','0124'],'HCI':['r4C','0234'],'HIC':['0123','1234'],
         'ICH':['0123','1234'],'IHC':['0123','0134']}[order]
    def poly(s):
        if s.isdigit():return d4([[Q(v) for v in rows[no[int(i)]]] for i in s])
        assert not any(rows[s][:-1]);return sat(Q(rows[s][-1]).n)
    fs=[aspoly(poly(s)) for s in sel];gg=fs[0].gcd(fs[1]);assert gg.degree()==0
    print('PASS',''.join(map(str,p)),order,*sel,'degrees',*[f.degree() for f in fs],'unit gcd over K',flush=True)
if __name__=='__main__':
    for p in orbits()[int(sys.argv[1]) if len(sys.argv)>1 else 0:int(sys.argv[2]) if len(sys.argv)>2 else 15]:
        for o in permutations('CHI'):run(p,''.join(o))
