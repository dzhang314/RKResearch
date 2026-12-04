"""Real 16-stage beta-2 inlet through order ten using a rank-two defect span."""
from pathlib import Path
from os import environ
from hashlib import sha256
from functools import cache
from math import prod
import importlib.util,sys
sys.dont_write_bytecode=True
research=Path(environ.get('RK_RESEARCH_DIR',str(Path(__file__).resolve().parents[1])))
src=research/'erk12-child4-raw-e-width9-inlet'/'verify.py'
assert sha256(src.read_bytes()).hexdigest()=='1c1469f1aa4b41ba4e08ef32069a15d858e9ffdbeb60c64c2ff5b54c232b95f2'
sp=importlib.util.spec_from_file_location('saved_early_inlet',src)
W=importlib.util.module_from_spec(sp)
sp.loader.exec_module(W)
P,Q,QM,Algebra=W.P,W.Q,W.QM,W.Algebra
Z,O=W.Z,W.O
A11,q3,q4,qq5,I=W.A11,W.q3,W.q4,W.qq5,W.I
linsols,add,grow_layers=W.linsols,W.add,W.grow_layers
II=I+[8,9,10];F11,U11=P.engine(A11);c0=P.clocks(A11)
T5=[t for S in P.layers[:5]for t in sorted(S)]
def from11(m):
    p,k=linsols(QM([[F11(t)[i]for i in II]for t in T5]),[P.beta(P.size(t)-1,m)for t in T5])
    assert p is not None and len(k)==1
    return P.lift(11,II,p),P.lift(11,II,k[0])
p6,k6=from11(6);p7,k7=from11(7)
assert p6[-1]==0 and 11880*p7[-1]+q3[-1]==0 and k6[-1]==k7[-1]==0
assert P.check(A11,p6,6,5)==P.unscaled(A11,p6,6,5)==17
assert P.check(A11,p7,7,5)==P.unscaled(A11,p7,7,5)==17
DD=[U11(((),(),()))[i]-c0[i]**4 for i in II]
H0=[U11(((),(),(),()))[i]-c0[i]**5 for i in II]
H3=[U11(((),(((),),)))[i]-c0[i]**5 for i in II]

HH=[[U11(t)[i]-c0[i]**5 for i in II]for t in P.layers[4]]
CD=[c0[i]*d for i,d in zip(II,DD,strict=True)]
assert QM([DD,CD]).rank()==2==QM([DD,CD]+HH).rank()
assert all([U11(t)[i]-c0[i]**4 for i in II]==DD for t in P.layers[3])
from flint import arb,ctx
ctx.prec=915
# Refine the pinned earlier algebraic root before giving ball enclosures.
lo,hi=P.lower,P.upper
for _ in range(140):
    mid=(lo+hi)/2
    sig=P.gate(mid)*P.gate(lo)
    assert sig!=0
    if sig<0:hi=mid
    else:lo=mid
P.lower,P.upper=lo,hi
SC=[v.encl()for v in c0]
p6a,p7a,*high=[[v.encl()for v in a]for a in (p6,p7,qq5,q4,q3)]
DF=[v.encl()for v in DD]
Bm=[P.beta(0,m).encl()for m in (6,5,4,3,2)]
F0=arb(0)
def div(x,y):
    assert not y.contains(0)
    return x/y
def tail(z):
    x=arb(Q(21,50));y=arb(Q(-7,100))
    w=1-div(arb(Q(7,99)),(1-x)*(1-y)*(1-z))
    cs=SC+[x,y,z,w]
    d=DF[:];s=p7a
    masses=[];weights=[]
    for j,t in enumerate((x,y,z,w)):
        n=11+j
        r=[p6a,*high][j]
        v=[div((1-t)*(r[i]if i<len(r)else F0)-(7-j)*s[i],cs[i]-t)for i in range(n)]
        m=Bm[j]-sum(v,F0)
        JJ=II+list(range(11,n))
        d=d+[div(-sum((v[i]*dd for i,dd in zip(JJ,d,strict=True)),F0),m)]
        s=v+[m];masses.append(m);weights.append(s)
    assert s[10].contains(0)
    JJ=II+list(range(11,15))
    eq=sum((s[i]*d0*d0 for i,d0 in zip(JJ,d,strict=True)),F0)
    return eq,(cs,d,s,masses,weights,JJ)
l,r=Q(-130038166,10**9),Q(-130038164,10**9)
valL,_=tail(arb(l));valR,_=tail(arb(r))
assert valL*valR<0
print('rational sign bracket for third appended nonunit',l,r,valL.str(12),valR.str(12))
for _ in range(112):
    m=(l+r)/2
    q0,_=tail(arb(m))
    assert not q0.contains(0)
    if q0*valL<0:r=m
    else:l=m;valL=q0
t=arb((l+r)/2,(r-l)/2)
Qsq,details=tail(t)
assert Qsq.contains(0)
cs,d,s,ms,weights,JJ=details
bb=[div(3*s[i],1-cs[i])if i!=10 else F0 for i in JJ]
M=Bm[-1]-sum(bb,F0)
d0=d[II.index(10)]
S=-sum((a*b for a,b in zip(bb,d,strict=True)),F0)
E=sum((a*b*b for a,b in zip(bb,d,strict=True)),F0)
spl=div(-(E*M+S*S),M*d0*d0-E-2*S*d0)
q16=M-spl
assert abs(q16)>arb('1e-5') and abs(spl)>arb('1e-5')
dn=div(S-spl*d0,q16)
bb[II.index(10)]=spl
bb=bb+[q16]
assert sum((a*b*b for a,b in zip(bb,d+[dn],strict=True)),F0).contains(0)
B2=[F0]*16
for i,v in zip(JJ+[15],bb,strict=True): B2[i]=v
assert all(abs(g)>arb('1e-7')for g in ms+[q16])
print('nonunit endpoints and both unit weights',*[x.str(9)for x in cs[-4:]],spl.str(9),q16.str(9))

# Independently replay the actual strict rows over their certified box.
A0=[[a.encl()for a in row]for row in A11]
P.A=arb
s=p7a
NN=[];VV=[]
for q in weights:
    A0=add(A0,q,s)
    assert (sum(A0[-1],F0)-cs[len(A0)-1]).contains(0)
    NN.append(A0);VV.append(q)
    s=q
A16=add(A0,B2,s)
assert (sum(A16[-1],F0)-1).contains(0)
NN.append(A16);VV.append(B2)
grow_layers(10)
def tree_enclosures(M,q,m,k,chosen=None):
    ff,_=P.engine(M)
    @cache
    def phi(t):
        g=[phi(s)for s in t]
        return [prod((P.dot(v,u[:i])for u in g),start=arb(1))for i,v in enumerate(M)]
    n=0;mx=0
    for j, S in enumerate(P.layers[:k],1):
        e0=P.beta(j-1,m)
        for t in S:
            if chosen is not None and t not in chosen:continue
            v=P.dot(q,ff(t))-e0
            w=P.dot(q,phi(t))-e0*j/P.density(t)
            assert v.contains(0) and w.contains(0)
            assert abs(v)<arb('1e-16') and abs(w)<arb('1e-16')
            mx=max(mx,float(v.abs_upper()),float(w.abs_upper()))
            n+=1
    return n,mx
for M,q,m,k,N in zip(NN,VV,(6,5,4,3,2),(6,7,8,9,10),(37,85,200,486,1205),strict=True):
    n,mx=tree_enclosures(M,q,m,k);assert n==N
    print('width',len(M),'beta',m,'original and normalized profile enclosures',n,'maximum radius bound',format(mx,'.2e'))
for shape,want in (([1,4,4],10),([4,5],36)):
    chosen={t for t in P.layers[9]if sorted(map(P.size,t))==shape}
    n,mx=tree_enclosures(A16,B2,2,10,chosen)
    assert n==want
    print('mixed original order-ten child sizes',shape,'checked',n,'in both recursions, maximum bound',format(mx,'.2e'))
print('rank-two size-five defect closure plus real sign gate, no ordinary ERK order claim')
