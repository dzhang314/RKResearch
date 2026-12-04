"""Exact reflection of all three integral SDIRK8 clock matrices."""
from pathlib import Path
from itertools import product
from flint import fmpz_mpoly_ctx
import re, ast, os
from hashlib import sha256
n=Path(os.environ['RK_NATIVE_DIR'])
Z=fmpz_mpoly_ctx.get(('g','u','v'));g,u,v=Z.gens()
zero=Z.constant(0)
def table(w):
    name=('SDIRK8MarkedCell'+w if 'N'in w else 'SDIRK8RegularWordCell'+(w or 'Empty'))+'Data.lean'
    buf=(n/name).read_bytes()
    data={(int(i),int(j)):ast.literal_eval(z) for j,i,z in re.findall(r'^  \| (\d),(\d)=>(\[[^\n]*\])$',buf.decode(),re.M)}
    assert len(data)==16
    return Z.from_dict({(k,i,j):a for (i,j),coeff in data.items() for k,a in enumerate(coeff) if a})
T={''.join(w):table(''.join(w)) for k in range(4) for w in product('NC', repeat=k)}
def swap(p):return Z.from_dict({(k,b,a):c for (k,a,b),c in p.to_dict().items()})
def eq(p):return p.compose(g,u,u)
def blocks(m):
    e=['N','C',''];B=[[T[x+m+y]for x in e]for y in e]
    B[1]=[x-y for x,y in zip(B[2],B[1])];return B
B,K,Tm=[blocks(m)for m in ('','C','N')]
for i,j in product(range(3),repeat=2):
    assert B[i][j]==swap(B[j][i]) and Tm[i][j]==swap(Tm[j][i])
    assert K[i][j]+swap(K[j][i])==B[i][j]
print('27 original matrix-entry identities over Z[g,u,v]: B,T fixed; clock goes to B-K on simultaneous transpose and opening swap')
def polar(m,t):return m[0]*t[3]+t[0]*m[3]-m[1]*t[2]-t[1]*m[2]
def shifted(M,a,d):
    return [M[0][0],M[0][1]-a*M[0][2],M[1][0]-d*M[2][0],M[1][1]-a*M[1][2]-d*M[2][1]+a*d*M[2][2]]
def evaluate(a,d):
    t=shifted(Tm,a,d)
    return [t[0]*t[3]-t[1]*t[2],polar(shifted(B,a,d),t),polar(shifted(K,a,d),t)]
r,s,k=[[a,b-a,c-a,d-b-c+a]for a,b,c,d in zip(*(evaluate(a,d) for a,d in [(0,0),(1,0),(0,1),(1,1)]))]
for n,m in [(0,0),(1,2),(2,1),(3,3)]:
    assert swap(r[m])==r[n] and swap(s[m])==s[n] and swap(k[m])+k[n]==s[n]
vA=[eq(2*x-y) for x,y in zip(k,s)]
assert vA[0].is_zero() and vA[3].is_zero() and vA[1]==-vA[2]
cf=vA[1];guard=g*g*u**3*(u-1)**2*(u-2);d=cf//guard
assert d*guard==cf;dd=d//d.content(); print('equal-opening anti-clock factor:',d.content(),' primitive bidegree ',dd.degrees(),' terms ',len(dd),' coefficient max bits ',max(abs(int(x)).bit_length()for x in dd.coeffs()))
print('first and last primitive terms in lex order:',dd.terms().__next__() if hasattr(dd.terms(),'__next__') else dd.terms()[0],list(dd.terms())[-1])
# Compare native normalization to the separately published unscaled integral rows.
import sys
from functools import reduce
oldpath=Path(os.environ['RK_NATIVE_DIR']).parent.parent.parent/'research'/'sdirk-eight-depth-nine-first-ratios-algebraically-dependent'
sys.path.insert(0,str(oldpath))
import algebra as old
q,rows=old.core(g,u,u)
mon=g**4*u**6*(u-1)**4*(u-2)**2
D=reduce(lambda x,y:x.gcd(y),[p//mon for p in q]);D=D//D.content()
assert all(r[i].compose(g,u,u)*16==rows[0][i] for i in range(4))
assert all(s[i].compose(g,u,u)*16==rows[1][i] for i in range(4))
assert all(k[i].compose(g,u,u)*16==rows[2][i] for i in range(4))
assert dd==-D
assert cf==-112*guard*D
print('native equal-opening leading factor is exactly -112 g^2 u^3 (u-1)^2 (u-2) D. The old rows are 16 times the native rows; D is the same positive-leading repeated (7,6) carrier.')
# A priori input complexity of the single packed coefficient comparison
# without cancellation (magnitudes add under subtraction).
def rawBound(w):
    name=('SDIRK8MarkedCell'+w if 'N'in w else 'SDIRK8RegularWordCell'+(w or 'Empty'))+'Data.lean'
    buf=(Path(os.environ['RK_NATIVE_DIR'])/name).read_text()
    arr=[ast.literal_eval(z)for z in re.findall(r'^  \| \d,\d=>(\[[^\n]*\])$',buf,re.M)]
    return (sum(abs(a) for z in arr for a in z),max(len(z)-1 for z in arr))
def addR(x,y):return (x[0]+y[0],max(x[1],y[1]))
def mulR(x,y):return (x[0]*y[0],x[1]+y[1])
def bblock(m,i,j):
    end=['N','C','']
    v=lambda i:rawBound(end[j]+m+end[i])
    return addR(v(2),v(1)) if i==1 else v(i)
def boundpolar(i,j):
    f=lambda m,a,b:bblock(m,a,b)
    return reduce(addR,[mulR(f('C',0,0),f('N',i,j)),mulR(f('N',0,0),f('C',i,j)),mulR(f('C',0,j),f('N',i,0)),mulR(f('N',0,j),f('C',i,0))])
lhs=addR(boundpolar(1,2),boundpolar(2,1))
denm=sum(abs(int(x))for x in D.coeffs());rhs=(112*4*3*denm,2+7)
print('full subtraction-free coefficient magnitude',lhs[0]+rhs[0],'bits',(lhs[0]+rhs[0]).bit_length(),'maximum diagonal circuit degree',max(lhs[1],rhs[1]))
assert max(lhs[1],rhs[1])<24 and lhs[0]+rhs[0]<2**80
