from pathlib import Path
from hashlib import sha256
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations, permutations
from math import gcd,lcm
from collections import Counter
from flint import fmpz_mod_mpoly_ctx,fmpz_mod_poly_ctx

base=Path(__file__).resolve().parent.parent
src=base/'erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree'/'replay.py'
assert sha256((src.parent/'SHA256SUMS').read_bytes()).hexdigest()=='9b09487d7e7e4683298b17b8a44e0c3952873fa3407001dc5c9cf2006e86933b'
assert sha256(src.read_bytes()).hexdigest()=='8b6956da57ae6c185f29d99c563f4fc19fb3ee641e83794f2178bda097796e17'
z={'__file__':str(src)}
with redirect_stdout(StringIO()):
 exec(compile(src.read_text().split('\nfrom fractions import Fraction',1)[0],str(src),'exec'),z)
m,ns,rf=z['M'],z['ns'],z['rd'](z['g']['Fcurve']).n
assert rf.degrees()==(126,36)
def primitive(Q):
 ds=[q.to_dict()for q in Q]
 den=lcm(*(int(c.denominator)for d in ds for c in d.values()))
 xs=[{ij:int(c.numerator)*(den//int(c.denominator))for ij,c in d.items()}for d in ds]
 co=gcd(*(c for d in xs for c in d.values()))
 assert co!=0
 return [{ij:c//co for ij,c in d.items()}for d in xs],(den,co)
Ms,(den,co)=primitive([v for row in m for v in row])
[F],_=primitive([rf])
Gs=[primitive([v])[0][0]for v in ns]
def reshape(L):
 assert len(L)==12
 return [list(L[i:i+3])for i in range(0,12,3)]
def det(A):
 s=0
 for js in permutations(range(len(A))):
    v=1
    for i,j in enumerate(js):v*=A[i][j]
    s+=(-1 if sum(a>b for i,a in enumerate(js)for b in js[i+1:])%2 else 1)*v
 return s
def mins(A,k):
 return [det([[A[i][j]for j in J]for i in I])for I in combinations(range(len(A)),k)for J in combinations(range(len(A[0])),k)]
def rank(A,p):
 work=[list(a%p for a in row)for row in A]
 lead=0
 for j in range(len(work[0])):
    if lead==len(work):break
    w=next((i for i in range(lead,len(work))if work[i][j]!=0),None)
    if w is None:continue
    work[lead],work[w]=work[w],work[lead]
    u=pow(work[lead][j],-1,p)
    for i in range(lead+1,len(work)):
       a=u*work[i][j]%p
       if a:work[i]=[(k-a*l)%p for k,l in zip(work[i],work[lead])]
    lead+=1
 return lead
shr=reshape(Ms)
flat=[{(c,)+ij:v for c,d in enumerate(row)for ij,v in d.items()}for row in shr]
ks=sorted(set().union(*(set(row)for row in flat)))
for p0 in (47,101):
 assert all(any(c%p0!=0 for d in row for c in d.values())for row in shr)
 assert all(any(c%p0!=0 for row in shr for c in row[j].values())for j in range(3))
 for q in ns:
    nums=[c*den**3/co**3 for c in q.to_dict().values()]
    assert all(c.denominator==1 for c in nums)
    assert any(int(c.numerator)%p0!=0 for c in nums)
 assert rank([[row.get(k,0)for k in ks]for row in flat],p0)==4
print('common integer matrix: all rows, columns and maximal minors primitive at 47 and 101; both coefficient-row ranks are 4')

p=47
CM=fmpz_mod_mpoly_ctx.get(('t','r'),p,'lex')
P=fmpz_mod_poly_ctx(p)
X=P.gen()
fm=CM.from_dict({ij:v%p for ij,v in F.items()})
gm=[CM.from_dict({ij:v%p for ij,v in G.items()})for G in Gs]
lead={i:z for (i,j),z in F.items()if j==36}
assert lead
def ev(d,t,r,m0,dt=0,dr=0):
 return sum(z*(i if dt else 1)*(j if dr else 1)*pow(t,int(i)-dt,m0)*pow(r,int(j)-dr,m0)
             for (i,j),z in d.items() if i>=dt and j>=dr)%m0
def chart(t,r):
 f=ev(F,t,r,p*p)
 ft=ev(F,t,r,p,dt=1);fr=ev(F,t,r,p,dr=1)
 assert f%p==0
 m=reshape([ev(d,t,r,p*p)for d in Ms])
 assert all(z%p==0 for row in m for z in row)
 if ft==fr==0:return ('singular',None)
 mt=reshape([ev(d,t,r,p,dt=1)for d in Ms])
 mr=reshape([ev(d,t,r,p,dr=1)for d in Ms])
 if fr:
    free='t';A,B=mt,mr;fd,fa=ft,fr
 else:
    free='r';A,B=mr,mt;fd,fa=fr,ft
 h=-fd*pow(fa,-1,p)%p
 k=-(f//p)*pow(fa,-1,p)%p
 D=[[(a+h*b)%p for a,b in zip(s,u)]for s,u in zip(A,B)]
 if rank(D,p)<3:return ('thin',(free,rank(D,p)))
 C=[[(a//p+k*b)%p for a,b in zip(s,u)]for s,u in zip(m,B)]
 L=[[P(a)+X*b for a,b in zip(s,u)]for s,u in zip(C,D)]
 G=P(0)
 for j in mins(L,3):G=G.gcd(j)
 assert G.degree()==3 and free=='t'
 [(h0,e)]=G.factor()[1]
 assert h0.degree()==1 and e==3
 a=-int(h0[0])%p;b=(k+h*a)%p
 assert all(v(a)==0 for row in L for v in row)
 assert ev(F,t+p*a,r+p*b,p*p)==0
 assert all(ev(d,t+p*a,r+p*b,p*p)==0 for d in Ms)
 return ('flat',(a,b,str(G)))

checks=[]
for t in range(p):
 for r in range(p):
    if int(fm(t,r))%p!=0 or any(int(g(t,r))%p for g in gm):continue
    if sum(v*pow(t,i,p)for i,v in lead.items())%p==0:
        checks.append(((t,r),'leader-drop',None))
        continue
    tag,record=chart(t,r)
    checks.append(((t,r),tag,record))
counts=Counter(tag for _,tag,_ in checks)
assert counts=={'leader-drop':9,'singular':14,'thin':3,'flat':6}
print('rational F47 pairs: 32 = 9 evaluated-r-leader-drop + 14 singular F + 3 thin tangent + 6 flat integral jets')
for tag in ('leader-drop','singular','thin'):
 print(tag,[(pair,rec)if rec is not None else pair for pair,k,rec in checks if k==tag])
for pair,k,rec in checks:
 if k=='flat':print('smooth rank-zero:',pair,'first digits and monic gcd:',rec)
