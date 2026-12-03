"""Literal matrices, scalar Volterra integration, and independent padded integer elimination."""
from fractions import Fraction as Q
from functools import reduce
from importlib.machinery import SourceFileLoader
from math import gcd
from pathlib import Path
from random import Random
from itertools import combinations,product

d=Path(__file__).resolve().parent
a=SourceFileLoader('literal_stage_fixtures',str(d.parent/'sdirk-eight-offcentre-physical-rank-pencils-native'/'direct.py')).load_module()
b=SourceFileLoader('literal_integrals',str(d.parent/'sdirk-eight-nine-chain-joint-delay-impossible-native'/'direct.py')).load_module()
def model(g,p,s):
    for k in s:p=b.hop(p,g)if k=='N'else [Q(0)]+p
    return p
def slides():
    n=0
    for g in map(Q,(-3,-1,1,2,4)):
        for t,u in product(map(Q,(-2,0,1,3)),repeat=2):
            f=b.head(g,t);r=b.head(g,u)
            def w(s):return b.integral(model(g,f,s),r)
            e=w('NNN')+2*g*w('NN')+g*g*w('N')
            assert w('NNC')-w('NCN')==e==w('NCN')-w('CNN')
            def h(s):return b.integral(model(g,f,s),[Q(1)])
            assert h('NNNNC')-h('NCNNN')==3*(h('NNNNN')+2*g*h('NNNN')+g*g*h('NNN'))
            n+=1
    print(n,'pairs of dimensional trial shifts: both sandwich clock slides and one-ended cubic slide by direct rational integration.')
def trim(a):
    a=list(a)
    while a and not a[-1]:a.pop()
    return a
def prim(a):
    a=trim(a)
    if not a:return []
    g=reduce(gcd,a,0)
    if a[-1]<0:g=-g
    return [x//g for x in a]
def pgcd(a,b):
    a,b=prim(a),prim(b)
    while b:
        while len(a)>=len(b):
            p=a[-1];q=b[-1];k=len(a)-len(b)
            a=prim([q*z-(0 if j<k else p*b[j-k])for j,z in enumerate(a)])
        a,b=b,a
    return prim(a)
def interp(values,base):
    out=[Q(0)]*len(values);p=[Q(1)];v=list(map(Q,values))
    for j in range(len(values)):
        for k,c in enumerate(p):out[k]+=v[0]*c
        v=[y-x for x,y in zip(v,v[1:])]
        p=[(x-(base+j)*y)/(j+1)for x,y in zip([Q(0)]+p,p+[Q(0)])]
    out=trim(out)
    assert all(z.denominator==1 for z in out)
    return [int(z) for z in out]
def det(M):
    M=[r[:]for r in M];sign=prev=1
    for j in range(len(M)-1):
        k=next((k for k in range(j,len(M))if M[k][j]),None)
        if k is None:return 0
        if k!=j:M[j],M[k]=M[k],M[j];sign=-sign
        t=M[j][j]
        for r in M[j+1:]:
            for h in range(j+1,len(M)):
                q,rem=divmod(t*r[h]-r[j]*M[j][h],prev);assert not rem;r[h]=q
        prev=t
    return sign*M[-1][-1]
def resultant(f,h):
    # Six columns, padded original cubics. No specialized leading term is divided out.
    M=[]
    for v in (f,h):
        for off in range(3):
            row=[0]*6;row[off:off+len(v)]=v;M.append(row)
    return det(M)
def eliminate():
    rr=[[],[],[]]
    for g in range(1,42):
        v=[[],[],[]]
        for x in range(4):
            p=b.head(Q(g),Q(g*x))
            for j in range(1,6):
                p=b.hop(p,Q(g))
                if j>=3:v[j-3].append(80640*b.integral(p,[Q(1)])/g**3)
        polys=[interp(col,0)for col in v]
        for tbl,(aa,bb) in zip(rr,combinations(polys,2)):tbl.append(resultant(aa,bb))
    # After dividing the actual head by g^3 it has g-degree <=2 and x-degree <=3.
    # The j further hops add <=j to g degree. Thus each original 6x6 determinant
    # has degree <=3*(j+2)+3*(k+2)<=39. The 41 values fix it over Q.
    res=[prim(interp(t,1)) for t in rr]
    assert [len(f)-1 for f in res]==[25,28,31]
    assert reduce(pgcd,res)==[0,0,0,0,1]
    print('Three original normalized tall cubics from direct integration: padded resultant degrees 25/28/31; exact primitive gcd g^4.')
def word(n,c,h,r,s):
    for k in s:h=a.mul(n,h)if k=='N'else [y*z for y,z in zip(c,h)]
    return a.dot(r,h)
def literal():
    rng=Random(8345208)
    for m in (3,4,5):
        count=[0]*5;forced=[0]*3
        for j in range(160):
            n,c,rc,weights,p,l,x,y,P,V=a.fixture(m,j,rng)
            pre,gap,end={3:('N','',''),4:('','N',''),5:('','','N')}[m]
            W=lambda left,right:word(n,c,x,y,pre+left+gap+right+end)
            den=W('','N');u=W('C','N');v=W('N','C')
            lp,rp={3:(4,5),4:(3,5),5:(3,4)}[m]
            assert den==W('N','') and u==den*c[p[lp]] and v==den*c[p[rp]]
            assert den*den*W('C','C')-den*(u*W('','C')+v*W('C',''))+u*v*W('','')==0
            count[0]+=1;count[1]+=j%2;count[2]+=0 in weights;count[3]+=den!=0;count[4]+=c[p[lp]]==c[p[rp]]
            if m==4:continue
            # Deliberate support-only stress test. Construct both kinds of loss on
            # the same genuine strict physical matrix; fabricated heads are NOT
            # represented as true accelerated heads of an order-eight tableau.
            if m==3:q=n;clock=c;levels=l;row=y[:];output=weights
            else:q=a.tr(n);clock=rc;levels=[8-k for k in l];row=x[:];output=[1]*10
            t1,t2=[i for i,h in enumerate(levels)if h==3];four=levels.index(4);five=levels.index(5)
            assert q[five][four] and (q[four][t1] or q[four][t2])
            if not row[five]:row[five]=1
            h=[rng.randrange(-4,5)if k>=5 else 0 for k in levels]
            h[t1]=q[four][t2]*q[five][four];h[t2]=-q[four][t1]*q[five][four]
            qt=a.mul(q,h)
            assert qt[four]==0 and qt[five]%q[five][four]==0
            h[four]=-qt[five]//q[five][four]+1
            def W0(s):return word(q,clock,h,row,s)
            assert not any(W0(s) for s in ('NN','NNN','NNC','NCN')) and W0('N')!=0
            forced[0]+=1
            h[four]-=1;qh=a.mul(q,h)
            assert W0('N')==0 and not any(v for v,k in zip(qh,levels)if k<6)
            assert not any(word(q,clock,h,output,s)for s in ('NNNN','NNNNN','NNNNC','NCNNN'))
            forced[1]+=1;forced[2]+=word(q,clock,h,output,'NNN')!=0
        print('attained',m,'matrices, retimed extra, silent individual output, D nonzero, collided recovered clocks:',count)
        if m!=4:
            assert forced[2]>0
            print('oriented constructed controls: D=0 but one-hop live; both vanish and strict head confined to three levels; third tall still live:',forced)
    print('No fixture is asserted to satisfy order eight; the scalar slide is not an identity of arbitrary physical matrices.')
if __name__=='__main__':slides();eliminate();literal()
