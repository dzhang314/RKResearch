"""Check each original cubic, all 48 integer rows, quotient converse, and all real Y fibres."""
from pathlib import Path
from fractions import Fraction as Q
from math import lcm
from ast import literal_eval
import hashlib,json,lzma,re
r=Path(__file__).resolve().parent;src=r.parents[1]/'lean/RKCert/ReviewedNative'
tab=json.loads((r.parent/'sdirk-eight-depth-eight-adjacent-singleton-rank-pencils/original.json').read_text())
raw=lzma.decompress((r.parent/'sdirk-eight-nine-chain-lost-nine-pooled-squares/witness.json.xz').read_bytes())
assert hashlib.sha256(raw).hexdigest()=='285e573b121777db38484c2127f5103b2695d70edb89f4069d1f195241a9107b'
def trim(p):
 p=list(p)
 while p and not p[-1]:p.pop()
 return p
def add(p,q):return trim((p[i]if i<len(p)else 0)+(q[i]if i<len(q)else 0)for i in range(max(len(p),len(q))))
def scale(a,p):return trim(a*b for b in p)
def mul(p,q):
 u=[0]*max(0,len(p)+len(q)-1)
 for i,a in enumerate(p):
  for j,b in enumerate(q):u[i+j]+=a*b
 return trim(u)
def rem(a,b):
 p=list(map(Q,a));assert b
 while len(p)>=len(b):p=add(p,[0]*(len(p)-len(b))+scale(-p[-1]/b[-1],b))
 return p
def val(p,z):
 v=0
 for c in reversed(p):v=c+z*v
 return v
def scalar(s):return scale(Q(1,s[0]),s[1])
def columns(txt,tag):
 t=re.search(r'^def '+tag+r' : Seq\n(.*?)^  \| _=>\[\]',txt,re.M|re.S)[1]
 return {int(k):literal_eval(p)for k,p in re.findall(r'^  \| (\d+)=>(\[.*?\])$',t,re.M)}
def line(txt,tag):return literal_eval(re.search(r'^def '+tag+r' : ZP := (\[.*?\])$',txt,re.M)[1])
def sturm(p):
 if len(p)==1:return [p]
 v=[p,[k*p[k]for k in range(1,len(p))]]
 while t:=rem(v[-2],v[-1]):v.append(scale(-1,t))
 return v
def variations(s,x):
 a=[val(p,x)for p in s];a=[v>0 for v in a if v];return sum(i!=j for i,j in zip(a,a[1:]))
def intervals(f,h):
 M=Q(2)+max(abs(Q(t,f[-1]))for t in f[:-1]);m=1
 while m<=M or not val(h,-m) or not val(h,m):m*=2
 sf,sh=sturm(f),sturm(h);assert len(sf[-1])==1
 def num(st,l,u):return variations(st,l)-variations(st,u)
 todo=[(Q(-m),Q(m))];out=[]
 while todo:
  l,u=todo.pop();n=num(sf,l,u)
  if not n:continue
  if n==1 and not num(sh,l,u):
   sign=1 if val(h,l)>0 else -1;out.append((l,u,sign));continue
  m=(l+u)/2
  while not val(f,m) or not val(h,m):m=(l+m)/2
  todo.extend([(m,u),(l,m)])
 return sorted(out)
cases=json.loads(raw)
for x in (1,2):
 a,b=[c['G']for c in cases if c['x']==x]
 while b:a,b=b,rem(a,b)
 assert len(a)==1
total=0
for c in cases:
 x=c['x'];f=c['G'];d=len(f)-1;t=(src/f'SDIRK8NineFiber{x}D{d}.lean').read_text()
 p=(src/f'SDIRK8ShortPencilData{x}.lean').read_text();m=columns((src/f'SDIRK8ShortFaceData{x}.lean').read_text(),'m'+str(x));l=columns(p,'pencilL'+str(x));fName='pencil'+('Three'if d==3 else'Twelve')+str(x)
 assert line(p,fName)==f and f[0]!=0
 for k,v in enumerate((m,l)):
  initial=tab['forms'][2*k][0]
  for j in range(4):
   native=v[j];rawcol=trim(sum(a*x**b for (n,b,y),a in initial if n==i and y==j)for i in range(1+max(n for (n,_,_),_ in initial)))
   if k==0:assert native==scale(-4,rawcol)
   elif x==1:assert native==[0,0]+scale(896,rawcol)
   else:assert [0]+native==scale(14,rawcol)
 h=list(map(scalar,c['h']));den=lcm(*(z.denominator for p0 in h for z in p0))
 v=line(t,'numP');assert v==scale(-den,h[0])
 if d==3:
  s=line(t,'numS');assert s==scale(-den,h[1]) and 'def law : Law:=⟨'+str(den)+',numS,numP,by decide⟩'in t
  H=[v,s,[-den]];delta=add(mul(s,s),scale(4*den,v))
 else:
  H=[v,[-den]];delta=[1];assert 'def yr : Form:=atom '+str(den-1)+' numP []'in t
 u,v,w=[columns(t,nm)for nm in ('u','v','w')];sc=int(re.search(r'rowMod '+fName+r' w target (\d+) i',t)[1]);assert sc>0
 for j in range(12):
  left=[]
  for z,q in [(m,u),(l,v)]:
   for i,p0 in q.items():left=add(left,mul(p0,z.get(j-i,[])))
  assert left==add(mul(f,w.get(j,[])),scale(sc,H[j]if j<len(H)else []))
 # Both original cubics vanish identically on the COMPLETE monic Y-carrier.
 for z in (m,l):
  v=[rem(p0,f)for p0 in [z[j]for j in range(4)]]
  for i in reversed(range(len(h)-1,4)):
   v0=v[i]
   for j,p0 in enumerate(h):k=i-len(h)+1+j;v[k]=rem(add(v[k],scale(-1,mul(v0,p0))),f)
  assert not any(v)
 iv=intervals(f,delta);n=sum((2 if d==3 else 1)for lo,hi,s in iv if s>0);total+=n
 print('shift',x,'base degree',d,'opposite degree',len(h)-1,'12 exact integer polynomial rows, positive scalar',sc,'both exact original converse remainders zero.')
 print('isolating intervals (lower,upper,discriminant sign):',', '.join(f'({l},{u},{s:+d})'for l,u,s in iv),'; real pairs',n)
print('Total real labelled (phase, diagonal, opposite opening) solutions of the scalar restricted cubics:',total)
print('No complete tableau is asserted at any scalar point.')
