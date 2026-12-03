"""Plain integer polynomial, literal Volterra integral, and exact rational Sturm controls."""
from pathlib import Path
from ast import literal_eval
from fractions import Fraction as F
from itertools import combinations
from math import factorial as fact
import re

R=Path(__file__).resolve().parent;S=R.parents[1]/'lean/RKCert/ReviewedNative'
def norm(p):
    p=list(p)
    while p and not p[-1]:p.pop()
    return p
def add(a,b):
    return norm([(a[i]if i<len(a)else 0)+(b[i]if i<len(b)else 0)for i in range(max(len(a),len(b)))])
def scale(a,k):return norm([k*z for z in a])
def times(a,b):
    t=[0]*(len(a)+len(b))
    for i,p in enumerate(a):
        for j,q in enumerate(b):t[i+j]+=p*q
    return norm(t)
def val(v,x):
    z=0
    for t in reversed(v):z=t+x*z
    return z
def sec(txt,key):
    m=re.search(r'^def '+key+r' : Seq\n(.*?)^  \| _=>\[\]',txt,re.M|re.S)
    assert m,key
    return {int(i):literal_eval(p)for i,p in re.findall(r'^  \| (\d+)=>(\[.*?\])$',m[1],re.M)}
def line(txt,key):
    return literal_eval(re.search(r'^def '+key+r' : ZP := (\[.*?\])$',txt,re.M)[1])
def remain(a,b):
    p=list(map(F,a))
    while len(p)>=len(b):
        q=p[-1]/b[-1];n=len(p)-len(b)
        for i,c in enumerate(b):p[n+i]-=q*c
        p=norm(p)
    return p
def sturm(p):
    seq=[p,[j*p[j]for j in range(1,len(p))]]
    while q:=remain(seq[-2],seq[-1]):seq.append(scale(q,-1))
    assert len(seq[-1])==1
    def changes(t):
        v=[x>0 for x in t if x];return sum(a!=b for a,b in zip(v,v[1:]))
    return [changes([f[-1]*((-1)**(len(f)-1)if sign==-1 else 1)if sign else f[0]for f in seq])for sign in (-1,0,1)]

def hop(g,p):return add(scale(p,-g),[0]+[F(a,i+1)for i,a in enumerate(p)])
def mark(e,p):return add(scale(p,-e),[0]+p)
def pair(a,b):return sum(z*w*F(fact(i)*fact(j),fact(i+j+1))for i,z in enumerate(a)for j,w in enumerate(b))
def det(A):
    a,b,c=A;return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-c[(i+1)%3]*b[(i+2)%3])for i in range(3))
forms=[];terms=0
for u,head in [(1,[0,1]),(2,[1])]:
    txt=(S/f'SDIRK8ShortPencilData{u}.lean').read_text()
    mass=sec((S/f'SDIRK8ShortFaceData{u}.lean').read_text(),f'm{u}')
    bank={(int(i),int(j),int(k)):literal_eval(p)for i,j,k,p in re.findall(r'^  \| (\d+),(\d+),(\d+)=>(\[.*?\])$',txt,re.M)}
    L,U,V=(sec(txt,f'pencil{s}{u}')for s in ['L','U','V'])
    target,f3,f12=(line(txt,f'pencil{s}{u}')for s in ['Target','Three','Twelve'])
    for j in range(6):
        row=[]
        for A,B in ((mass,U),(L,V)):
            for i,q in A.items():row=add(row,times(q,B.get(j-i,[])))
        assert row==(target if j==0 else [])
    c=14450688 if u==1 else 22759833600
    assert target==scale([0]*7+times(f3,f12),c)
    print('ratio',u,': six undivided integer coefficient rows and exact g^7 f3 f12 factorization, no division by a specialization.')
    for g in list(range(1,12))+[F(-2,5)]:
        for y in (0,1,2,3,F(-3,7)):
            h=hop(g,[1]);a=mark(g*(1+y),h);v=hop(g,head)
            Rr=[hop(g,hop(g,h)),hop(g,a),mark(g*(1+2*y),a)];Cc=[v,hop(g,v),mark(0,v)]
            T=[[40320*pair(col,row)for col in Cc]for row in Rr]
            assert all(t==sum(val(bank.get((i,j,k),[]),g)*y**k for k in range(4))for i,row in enumerate(T)for j,t in enumerate(row))
            assert det(T)==sum(val(q,g)*y**k for k,q in L.items());terms+=9
    for f in (f3,f12):
        v=sturm(f);forms.append(f);assert v[0]==v[1]and v[1]-v[2]==(3 if len(f)==4 else 6)
        print('ratio',u,'degree',len(f)-1,'Sturm variations at -infinity, zero, +infinity:',v)
for f,h in combinations(forms,2):
    f,h=map(list,(f,h))
    while h:f,h=h,remain(f,h)
    assert len(f)==1
print(terms,'literal original mono-head elementary integrals agree with all specialized integer tables.')
print('All six pairwise GCDs constant; eighteen distinct positive real roots in the conditional union, no negative or zero roots. No existence asserted.')
