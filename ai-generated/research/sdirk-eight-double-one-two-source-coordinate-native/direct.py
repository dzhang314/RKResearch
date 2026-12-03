"""Exact integer late-shift proof; literal four/five-row tests of the quartic restriction and repeated-Gamma branch."""
from ast import literal_eval
from pathlib import Path
import re
S=Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'
def doc(n):return (S/(n+'.lean')).read_text()
def integer(t,name):return int(re.search(r'def '+name+r' : ℤ := (\d+)',t).group(1))
def plist(t,name):return literal_eval(re.search(r'def '+name+r' : (?:List Int|ZP) := (\[[^\n]+\])',t).group(1))
def mul(p,q):
    v=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):v[i+j]+=x*y
    return v
f=doc('SDIRK8SevenLateNonSource');p=plist(doc('SDIRK8DepthSevenRealDiagonals'),'d42')
c=doc('SDIRK8FortyTwoClockData');s=integer(c,'carrierScale')
cs=[literal_eval(x) for x in re.findall(r'^  \| [0-3_] => (\[[^\n]+\])',c,re.M)]
a=[1];assert len(cs)==5
for q in cs:
    x=[-u for u in q]
    x[0]+=s;x[1]-=s;a=mul(a,x)
    while a and not a[-1]:a.pop()
inv=plist(f,'invShift');v=integer(f,'shiftUnit');lhs=mul(a,inv);lhs[0]-=v
assert (len(a),len(inv),len(lhs),v.bit_length())==(166,42,207,2115)
slots=len(lhs)-len(p)+1
for h in reversed(range(slots)):
    k,r=divmod(lhs[h+len(p)-1],p[-1]);assert not r
    for i,x in enumerate(p):lhs[h+i]-=k*x
assert not any(lhs)
print('five literal reflected ordinary shifts: degrees 165, 41, 206; 165 integral quotient slots; nonzero unit 2115 bits')
def rank(a,p):
    m=[r[:] for r in a];k=0
    for j in range(len(m[0])):
        r=next((i for i in range(k,len(m)) if m[i][j]%p),None)
        if r is None:continue
        m[r],m[k]=m[k],m[r];d=pow(m[k][j]%p,-1,p);m[k]=[(d*t)%p for t in m[k]]
        for i in range(k+1,len(m)):
            f=m[i][j];m[i]=[(x-f*y)%p for x,y in zip(m[i],m[k])]
        k+=1
    return k
def mv(a,v,p):return [sum(x*y for x,y in zip(row,v))%p for row in a]
count=[0,0]
for p in (17,23,31,41,47,71,73,79,89,97):
    roots=[t for t in range(p) if (t*t-2*t-1)%p==0]
    assert len(roots)==2
    for a,b in (roots,roots[::-1]):
        det=(a*b*b-a*a*b)%p;assert det
        for x in (1,2,3,4):
            if x in roots:continue
            for dirty in (False,True):
                for flip in (False,True):
                    h=[0,a,b,*([0,x] if flip else [x,0])];N=[[0]*5 for _ in h];N[1][0]=a;N[2][0]=b
                    chosen=h.index(x,3)
                    for i,t in enumerate(h[3:],3):
                        Y=7 if (not t and dirty) else (t*t-2*t-1)*pow(2,-1,p)%p
                        Z=t*Y*pow(2,-1,p)%p
                        assert Y
                        l=(b*b*Y-b*Z)*pow(det,-1,p)%p;m=(a*Z-a*a*Y)*pow(det,-1,p)%p
                        N[i][:3]=[(t-l-m)%p,l,m]
                    for g in (2,5):
                        M=[[g*t%p for t in row] for row in N]
                        A=[[(g*int(i==j)+t)%p for j,t in enumerate(row)] for i,row in enumerate(M)]
                        one=[1]*5;c=mv(A,one,p);hh=[(t-g)%p for t in c];mh=mv(M,hh,p)
                        delta=[(2*d-c1*c1)%p for d,c1 in zip(mv(A,c,p),c)]
                        assert [(s*d)%p for s,d in zip(hh,delta)]==[0]*5
                        cols=[one,hh,[t*t%p for t in hh],mh]
                        def R(col):
                            ac=mv(A,col,p);ca=mv(A,[x*y%p for x,y in zip(c,col)],p);aa=mv(A,ac,p)
                            return [(x*y-u-v)%p for x,y,u,v in zip(c,ac,ca,aa)]
                        Q=[list(v) for v in zip(*map(R,cols))];q=[d*(d-g*g)%p for d in delta]
                        keep=[0,1,2,chosen]
                        assert rank([Q[i] for i in keep],p)==4 and [q[i]for i in keep]==[0]*4
                        assert rank([t+[y] for t,y in zip(Q,q)],p)==4+int(dirty)
                        assert bool(q[7-chosen])==dirty
                        count[dirty]+=1
print('literal repeated-source-clock tests: pure source only',count[0],'; dirty repeated receiver rejected by physical rank four',count[1])
