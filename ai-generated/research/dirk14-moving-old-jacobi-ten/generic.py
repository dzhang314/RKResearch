"""Exact rational-function old8 read of all rooted stages through seven."""
from pathlib import Path
import json
from functools import cache
from itertools import product,combinations_with_replacement
from math import prod
from sympy import QQ,Rational,Matrix
from sympy.polys.fields import field
from sympy.polys.matrices import DomainMatrix
p=Path(__file__).with_name('old8.json')
data=json.loads(p.read_text())
K,r=field('r',QQ);I,O=K.one,K.zero
def E(f):
    s=O
    for t in reversed(f):s=s*r+I*QQ.convert(Rational(t))
    return s
def rat(t):return E(t[0])/E(t[1])
c=[rat(t)for t in data['c']]
A=[[rat(t)for t in row]for row in data['A']]
def dot(u,v):return sum((a*b for a,b in zip(u,v)),O)
def cp(c,p):return [I if not p else t**p for t in c]
assert all(dot(w,[I]*8)==t for w,t in zip(A,c))
assert all(A[i][j]==O for i in range(8)for j in range(i+1,8))
h=[dot(w,cp(c,2))-t**3/3 for w,t in zip(A,c)]
assert h==[O,I/384,-I/48,I/128,-I/84,O,-(r+1)*(3*r+5)/(6*(3*r-2)*(16*r-5)),O]
assert c==[O,I/4,I/2,3*I/4,I,I,-I,r]
readi=[0,5,7]
for i in readi:
    for k in range(6):assert dot(A[i],cp(c,k))==c[i]**(k+1)/(k+1)
    for k in range(3):assert dot(A[i],[a*b for a,b in zip(h,cp(c,k))])==O
assert [dot(A[i],cp(c,6))-c[i]**7/7 for i in readi]==[O,I/2688,
 r**3*(320*r**6-768*r**5-20*r**4+1561*r**3-1687*r*r+693*r-98)/(2688*(5*r*r-5*r+1))]
@cache
def parts(n,k=1):
    return [()] if not n else [(j,*v)for j in range(k,n+1)for v in parts(n-j,j)]
X1=[1,2,3]
W=[]
for i in range(8):
    W.append([prod(((c[i]-c[k])/(c[j]-c[k])for k in X1 if k!=j),start=I)
                   for j in X1])
Qrows=[[h0*u for u in w]for h0,w in zip(h,W)]
levels=[[]];at=[];gams=[];G7=[]
for n in range(1,8):
    levels.append([])
    for p0 in parts(n-1):
        for tt in product(*[combinations_with_replacement(levels[k],p0.count(k))for k in sorted(set(p0))]):
            tags=[j for v in tt for j in v]
            g=n*prod(gams[j]for j in tags)
            val=[prod((at[j][i]for j in tags),start=I)for i in range(8)]
            er=[a-b*(n*I/g)for a,b in zip(val,cp(c,n-1))]
            assert all(er[ii]==O for ii in readi)
            if n<=6:
                d=[er[ii]/h[ii]for ii in X1]
                assert er==[dot(row,d)for row in Qrows]
            G7.append(er)
            levels[n].append(len(gams));gams.append(g);at.append([dot(w,val)for w in A])
assert len(G7)==85
print('generic old eight: all 85 rooted profiles and exact lower decoder nuisance')
dirty=[1,2,3,4,6]
r0=QQ.convert(Rational(9,50))
def eva(f):return f.numer.evaluate(r.numer,r0)/f.denom.evaluate(r.numer,r0)
M=Matrix([[QQ.to_sympy(eva(row[i]))for row in G7]for i in dirty])
cs=M.rref()[1];assert len(cs)==5
Q=[[G7[j][i]for j in cs]for i in dirty]
F=DomainMatrix(Q,(5,5),K.to_domain()).det()
from sympy import factor
assert cs==(6,10,19,39,62)
want=5*(r+1)*(3*r+5)*(170*r*r-165*r+36)/(1623497637888*(3*r-2)**2*(16*r-5)**2)
assert F==want
print("exact generic five-dirty pivot and two literal leading-coordinate integration defects")
