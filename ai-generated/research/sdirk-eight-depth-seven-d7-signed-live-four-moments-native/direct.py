"""Independent checker: literal integrals, two-point donor evaluations, moment recurrence, and Bezout."""
from pathlib import Path
import argparse,ast,gzip,hashlib,json,math,re,sys
from flint import fmpq_poly as Q,fmpq
sys.set_int_max_str_digits(0)
arg=argparse.ArgumentParser();arg.add_argument('--repo',required=True,type=Path);arg.add_argument('--sources',type=Path);arg.add_argument('--witness',type=Path,default=None);a=arg.parse_args()
ai=a.repo/'ai-generated';src=a.sources or ai/'lean/RKCert/ReviewedNative'
facs=json.loads((ai/'research/sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/candidates.json').read_text())['factors']
witness=a.witness or ai/'research/sdirk-eight-depth-seven-four-linear-defect-moments/original-witness.json.gz'
payload=gzip.decompress(witness.read_bytes());rec=json.loads(payload);assert [(r['d'],r['zeroR']) for r in rec]==[(7,True),(7,False),(28,True),(28,False)]
for row in rec[1:2]:
 assert row['d']==7 and row['zeroR'] is False
 d=row['d'];f=Q(facs['d'+str(d)])
 text=(src/f'SDIRK8DelayedPhaseData{d}.lean').read_text()
 def univar(key):
  get=lambda tag:re.search(r'^def '+key+tag+r' : \w+:=(.*)$',text,re.M)[1]
  return (Q(ast.literal_eval(get('N')))/int(get('D')))%f
 if d==7:
  sh=univar('shift7');pr=univar('product7');s=1+sh;t=pr-sh
 else:s=t=Q(0)
 class Pair:
  def __init__(self,u=0,v=0):
   if isinstance(u,Pair):self.c,self.v=u.c,u.v
   else:self.c,self.v=Q(u)%f,Q(v)%f
  def __add__(u,v):v=Pair(v);return Pair(u.c+v.c,u.v+v.v)
  __radd__=__add__
  def __neg__(v):return Pair(-v.c,-v.v)
  def __sub__(u,v):return u+-Pair(v)
  def __rsub__(u,v):return Pair(v)+-u
  def __mul__(u,v):
   v=Pair(v);w=u.v*v.v
   return Pair(u.c*v.c+t*w,u.c*v.v+u.v*v.c+s*w)
  __rmul__=__mul__
  def __eq__(u,v):v=Pair(v);return u.c==v.c and u.v==v.v
  def ratdiv(u,n):return Pair(u.c/n,u.v/n)
 def dec(v):
  n,m,k=v;assert n>0 and len(m)<=d and len(k)<=d and (d==7 or not k)
  assert math.gcd(n,*m,*k)==1 and all(not v or v[-1] for v in (m,k))
  return Pair(Q(m)/n,Q(k)/n)
 def data(k):return [dec(w) for w in row[k]]
 def evaluate(f,x):
  v=Pair()
  for k in reversed(f):v=x*v+k
  return v
 g=Pair(Q([0,1]));gg=g*g;one=Pair(1);zero=Pair()
 x=Pair(0,1) if d==7 else Pair(univar('clock28'));y=x-Pair(sh) if d==7 else 1-x
 def kernel(rev):
  def read(w):
   coeff=[one]
   for clock in w:
    nxt=[zero]*(1+len(coeff))
    for j,q in enumerate(coeff):
     if clock is None:nxt[j]-=g*q;nxt[j+1]+=q.ratdiv(j+1)
     else:nxt[j]-=clock*q;nxt[j+1]+=q
    coeff=nxt
   return 40320*sum((p.ratdiv(i+1) for i,p in enumerate(coeff)),zero)
  a=[None]*3;b=[None]*4;early=[None,None,x];late=[y,None,None]
  if rev:
   bracket=lambda w:read(a+b)*read(early+w)-read(early+b)*read(a+w)
   m=[(-1)**k*bracket([1-g]*k) for k in range(5)]
   Y=bracket([None,None]);C=-bracket([1-g,None,None]);H=1-g-y
  else:
   bracket=lambda w:read(b+a)*read(w+late)-read(b+late)*read(w+a)
   m=[bracket([g]*k) for k in range(5)]
   Y=bracket([None,None]);C=bracket([None,None,g]);H=x-g
  J=(3*H).ratdiv(2)
  z=(src/f'SDIRK8DonorFitD{d}{"R" if rev else "F"}Data.lean').read_text()
  n,aa,bb=re.search(r'^def v_root : Form:=atom ([0-9]+) (\[[-0-9,]*\]) (\[[-0-9,]*\])$',z,re.M).groups()
  B=zero if rev and row['zeroR'] else dec([int(n)+1,ast.literal_eval(aa),ast.literal_eval(bb)])
  q=data('late' if rev else 'early');inv=data('ni' if rev else 'mi');assert len(q)==4 and len(inv)==2 and q[:2]==[gg,B]
  for i,(h,j) in enumerate([(H,J),(J,H)]):
   M=m[4]-(2*g+j)*m[3]+(2*g*j+B-gg)*m[2]-(B-gg)*j*m[1]
   D=h*(h*h-2*g*h+B-gg)*(h-j);coef=(h-j)*M
   assert coef*inv[i]==1
   assert coef*q[2+i]==coef*(gg+2*g*h-h*h)+2*D*(C-j*Y)
  if rev:return [1-g,(2-4*g,-1+4*g-2*gg-B),1-g-H,1-g-J],q
  return [g,(4*g,-2*gg-B),g+H,g+J],q
 nodes,e=kernel(False);op,r=kernel(True);sites=nodes+op;P=data('hull');E=data('E');R=data('R')
 assert len(P)==11 and P[-1]==1 and len(E)<=10 and len(R)<=10
 def test(vals,target,site):
  if isinstance(site,Pair):assert evaluate(vals,site)==target;return
  sm,pr=site;u=v=zero
  for ci in vals[::-1]:u,v=ci+pr*v,u+sm*v
  assert (u,v)==(target,zero)
 for pol,expected in [(P,[zero]*8),(E,e+[zero]*4),(R,[zero]*4+r)]:
  for c,tar in zip(sites,expected):test(pol,tar,c)
 # Auxiliary linear functional on 1,t,...,t^12. First two coordinates
 # track the two unpaid moments; the last is the exact paid contribution.
 W=[[zero,zero,one.ratdiv(j+1)] for j in range(8)]+[[one,zero,zero],[zero,one,zero]]
 for k in range(10,13):W.append([-sum((P[i]*W[k-10+i][j] for i in range(10)),zero) for j in range(3)])
 rows=[[[sum((v*W[i+k][j] for i,v in enumerate(poly)),zero) for poly in (E,R)] for j in range(3)] for k in range(4)]
 assert rows==[[[dec(v) for v in ch] for ch in line] for line in row['rows']]
 A,B,U,V=map(data,['A','B','U','V'])
 assert (len(A),len(B),len(U),len(V))==((2,2,1,1) if row['zeroR'] else (4,4,3,3))
 for h in range(4):
  m=[[v+h*z for v,z in c] for c in rows]
  def minor(i):
   a,b,c=m[0];d0,e0,f0=m[1];g0,h0,k=m[i]
   return a*(e0*k-f0*h0)-b*(d0*k-f0*g0)+c*(d0*h0-e0*g0)
  assert evaluate(A,h)==minor(2) and evaluate(B,h)==minor(3)
 for k in range(max(len(A)+len(U),len(B)+len(V))-1):
  v=sum((u[i]*v[k-i] for u,v in [(A,U),(B,V)] for i in range(len(u)) if 0<=k-i<len(v)),zero)
  assert v==int(k==0)
 print('d%d'%d,'signed-zero' if row['zeroR'] else 'signed-live','literal integral contacts, 24 independent factor tests, 4 paid residual rows, coefficientwise Bezout 1')
canon=json.dumps(rec[1],separators=(',',':'),sort_keys=True).encode()
print('verified original unselected quadratic, d7 signed-live record',len(canon),hashlib.sha256(canon).hexdigest())
