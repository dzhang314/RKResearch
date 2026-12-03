"""Literal exact controls, independent of the generated proofs and not used for field transfer."""
from ast import literal_eval
from fractions import Fraction as F
from pathlib import Path
import re

S=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'
actual=(S/'SDIRK8FortyTwoNonGaussian.lean').read_text()
public=(S/'SDIRK8DepthSevenRealDiagonals.lean').read_text()
def data(src,name):
    return literal_eval(re.search(r'def '+name+r' : (?:ZP|List Int) := (\[[^\n]+\])',src).group(1))
def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]+=x*y
    return v
G=data(actual,'f');P=data(public,'d42')
U,V=mul(data(actual,'left'),G),mul(data(actual,'right'),P)
D=int(re.search(r'def den : ℤ := (\d+)',actual).group(1))
assert len(U)==len(V)==46 and [x+y for x,y in zip(U,V)]==[D]+[0]*45 and D!=0
assert G==[1,-20,90,-140,70] and all(sum(F(a,i+j+1) for i,a in enumerate(G))==0 for j in range(4))
print('46 original integer Bezout coefficients; nonzero constant bits',D.bit_length(),'; four Hilbert probes exactly zero')
def mv(a,x,p):return [sum(i*j for i,j in zip(row,x))%p for row in a]
def sub(a,b,p):return [(x-y)%p for x,y in zip(a,b)]
twins=examples=0
for p in (43,59,67,73,79,83,89,97,101,103,107,109):
    xs=[x for x in range(p) if (x**3-6*x*x+3*x+4)%p==0]
    count=0
    for x in xs:
        y=(x*x-2*x-1)*pow(2,-1,p)%p; z=x*y*pow(2,-1,p)%p
        for a in (3,4,5,6,7,8):
            b=(2-a)%p;B=(1+a*b)%p
            det=(a*b*b-a*a*b)%p
            if not det or not B:continue
            v=(a*z-a*a*y)*pow(det,-1,p)%p;u=(b*b*y-b*z)*pow(det,-1,p)%p
            N=[[0]*4,[a,0,0,0],[b,0,0,0],[(x-u-v)%p,u,v,0]]
            for g in (2,7,13):
                A=[[g*(n+int(i==j))%p for j,n in enumerate(row)] for i,row in enumerate(N)]
                c=mv(A,[1]*4,p);d=sub([2*w for w in mv(A,c,p)],[w*w for w in c],p)
                assert d==[g*g%p,B*g*g%p,B*g*g%p,0]
                h=[(c1-g)%p for c1 in c];M=[[g*n%p for n in row] for row in N]
                assert all((g*g*hh*dd-B*g*g*nd)%p==0 for hh,dd,nd in zip(h,d,mv(M,d,p)))
                mh=mv(M,h,p);rhs=[(a+b*c)%p for a,b,c in zip(mv(M,mh,p),h,mh)]
                assert [2*j%p for j in mv(M,[t*t for t in h],p)]==rhs
                assert mh[-1]!=0 and (h[-1]**3-6*g*h[-1]**2+3*g*g*h[-1]+4*g**3)%p==0
                count+=1
    if count:twins+=1
    examples+=count
assert twins>=6 and examples>=150
print('literal true two-donor stencils:',examples,'over',twins,'prime fields; all nonzero-scale cuts verified')
