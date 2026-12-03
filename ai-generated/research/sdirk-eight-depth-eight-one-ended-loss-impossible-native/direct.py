"""Reconstruct the ordinary word readings directly; inspect the literal frozen native witnesses."""
import argparse,ast,hashlib,json,re
from functools import cache
from pathlib import Path
from sympy import Poly,Rational,expand,symbols

ap=argparse.ArgumentParser();ap.add_argument('--sources',type=Path);op=ap.parse_args()
source=op.sources or Path(__file__).resolve().parents[2]/'lean/RKCert/ReviewedNative'
g,x=symbols('g x');t=g*x
@cache
def model(w,k):
    if not w:return Rational(1,k)
    head,r=w[0],w[1:]
    if head=='N':return expand(model(r,k+1)/k-g*model(r,k))
    assert head=='C'
    return expand(model(r,k+1)-(g+t)*model(r,k))
def ordinary(n):
    prefix=g**2*(3*t-2*g)*model('NC'+'N'*n,1)
    tap=4*t*g*g-(g*g+2*g*t-t*t)*(2*g-t)
    return Poly(expand(80640*(prefix-tap*model('NN'+'N'*n,1)))/g**3,g,x,domain='ZZ')
def tall_polys():
    a,b,c,d,e=[ordinary(i) for i in range(1,6)]
    s=a*d*d-2*b*c*d+c**3
    r=-c*d*d+2*c*c*d*g+2*c**3*g**2-3*b*c*d*g**2-4*b*d*d*g
    return [e.exquo_ground(2),s.exquo_ground(28672),r.exquo_ground(28672)]
def bank(file):
    text=(source/('SDIRK8Lost'+file+'.lean')).read_text()
    data={}
    for n,rows in re.findall(r'^def (\w+) : ℕ→ZP\n((?:  \| \d+ => \[[^\n]*\]\n)+)',text,re.M):
        data[n]=[ast.literal_eval(a) for a in re.findall(r'=> (\[[^\n]*\])',rows)]
    for n,row in re.findall(r'^def (\w+) : ZP := (\[[^\n]*\])$',text,re.M):data[n]=ast.literal_eval(row)
    return data
def at(P,t):
    y=0
    for c in reversed(P):y=y*t+c
    return y
def add(A,B):
    v=[(A[i] if i<len(A) else 0)+(B[i] if i<len(B) else 0) for i in range(max(len(A),len(B)))]
    while v and v[-1]==0:v.pop()
    return v
def mul(A,B):
    if not A or not B:return []
    c=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):c[i+j]+=a*b
    return c
def product_entry(A,B,i):
    v=[]
    for j,a in enumerate(A):
        if 0<=i-j<len(B):v=add(v,mul(a,B[i-j]))
    return v
def bareiss(M):
    M=[c[:] for c in M];n=len(M);sign=1;old=1
    for k in range(n-1):
        if M[k][k]==0:
            j=next((i for i in range(k+1,n) if M[i][k]),None)
            if j is None:return 0
            M[k],M[j]=M[j],M[k];sign=-sign
        p=M[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                num=M[i][j]*p-M[i][k]*M[k][j]
                M[i][j],r=divmod(num,old);assert r==0
        old=p
    return sign*M[-1][-1]
def syl(A,B):
    m=len(A)-1;n=len(B)-1;rows=[]
    for p,k in [(A,n),(B,m)]:
        for j in range(k):rows.append([0]*j+list(reversed(p))+[0]*(k-1-j))
    return bareiss(rows)
D={}
for f in ['OriginalPolys','SWitness','RWitness','ScalarImpossible']:D.update(bank(f))
for n,p in zip(['L','S','R'],tall_polys()):
    coeff={(i,j):a for j,v in enumerate(D[n]) for i,a in enumerate(v) if a}
    assert coeff=={i:int(a) for i,a in p.as_dict().items()}
print('literal normalized two-prefix ordinary tree words recover all three original primitive bivariate polynomials')
for n,val in [('S',75),('R',84)]:
    u,v,rr=D['u'+n],D['v'+n],D['res'+n]
    assert len(D['L'])==4 and len(D[n])==10 and len(u)==9 and len(v)==3
    for i in range(12):
        assert add(product_entry(D['L'],u,i),product_entry(D[n],v,i))==(rr if i==0 else [])
    assert len(rr)==val+1 and rr[:12]==[0]*12 and rr[12]!=0
    # With fixed x degrees 3,9, the g-degree upper bound is
    # 9 deg_g L+3 deg_g Q by the two Sylvester row families.
    limit=9*7+3*max(len(z)-1 for z in D[n])
    den=None
    for h in [1]+[i for i in range(limit+1) if i!=1]:
        s=syl([at(z,h) for z in D['L']],[at(z,h) for z in D[n]])
        t=at(rr,h)
        if den is None:
            assert t!=0
            den,k=divmod(s,t);assert den>0 and k==0
        assert den*t==s
    print(n,'all 12 literal coefficient identities and',limit+1,'exact fixed-size Sylvester evaluations; full degree',val,'and exact g-adic order 12')
m=D['finalTarget'];assert len(m)==13 and m[:12]==[0]*12 and m[-1]>0
assert add(mul(D['lastS'],D['resS']),mul(D['lastR'],D['resR']))==m
print('the final original univariate convolution gives only a nonzero integer times g^12, constant bit length',m[-1].bit_length())
print('independently parsed frozen integer arrays SHA256:',hashlib.sha256(json.dumps(D,sort_keys=True,separators=(',',':')).encode()).hexdigest())
