"""Remove all crossing taps; four original linear defect moments with unknown late scale."""
import argparse,ast,gzip,hashlib,json,math,sys,re,importlib.util
sys.set_int_max_str_digits(0)
from pathlib import Path
from flint import fmpq_poly as Q
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--sources',type=Path);p.add_argument('--output',type=Path);a=p.parse_args()
ai=a.repo/'ai-generated';src=a.sources or ai/'lean/RKCert/ReviewedNative'
def runmod(name,loc):
 spec=importlib.util.spec_from_file_location(name,loc);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
old=runmod('five',ai/'research/sdirk-eight-depth-seven-bilateral-five-site-square-native/original.py')
records=[]
for d in (7,28):
 E,g,x,y=old.phase(a.repo,d)
 mod=Q(json.loads((ai/'research/sdirk-eight-ten-stage-depth-seven-finite-real-diagonals/candidates.json').read_text())['factors']['d'+str(d)])
 original_inverse=E.inv
 def exact_inverse(self):
  if self.b==0:
   c,inv,_=self.a.xgcd(mod);assert c==1
   return E(inv)
  return original_inverse(self)
 E.inv=exact_inverse
 def pack(v):
  n=math.lcm(int(v.a.denom()),int(v.b.denom()))
  return [n,list(map(int,v.a*n)),list(map(int,v.b*n))]
 def enc(w):return [pack(v) for v in w]
 def trim(f):
  f=list(f)
  while f and f[-1]==0:f.pop()
  return f
 def add(f,v):
  return trim([(f[j] if j<len(f) else E())+(v[j] if j<len(v) else E()) for j in range(max(len(f),len(v)))])
 def sc(f,t):return trim([t*s for s in f])
 def sub(f,v):return add(f,sc(v,E(-1)))
 def mul(f,v):
  t=[E()]*(len(f)+len(v))
  for i,u in enumerate(f):
   if u!=0:
    for j,s in enumerate(v):
     if s!=0:t[i+j]+=u*s
  return trim(t)
 def div(f,v):
  f=trim(f);v=trim(v);z=[E()]*max(0,len(f)-len(v)+1);unit=v[-1].inv()
  while len(f)>=len(v):
   j=len(f)-len(v);t=f[-1]*unit;z[j]=t;f=sub(f,[E()]*j+sc(v,t))
  return trim(z),f
 def xgcd(f,v):
  u,h=[E(1)],[];s,t=[],[E(1)]
  while v:
   b,z=div(f,v);f,v=v,z;u,h=h,sub(u,mul(b,h));s,t=t,sub(s,mul(b,t))
  k=f[-1].inv();return sc(f,k),sc(u,k),sc(s,k)
 def lin(x):return [-x,E(1)]
 def val(f,x):
  r=E()
  for z in f[::-1]:r=z+x*r
  return r
 def side(rev,Bzero):
  doc=(src/f'SDIRK8DonorFitD{d}{"R" if rev else "F"}Data.lean').read_text()
  def r(k):
   h=re.search(r'^def v_'+k+r' : Form:=atom ([0-9]+) (\[[-0-9,]*\]) (\[[-0-9,]*\])$',doc,re.M)
   return E(Q(ast.literal_eval(h[2]))/(int(h[1])+1),Q(ast.literal_eval(h[3]))/(int(h[1])+1))
  B=E() if Bzero else r('root');H=r('h');J=r('j');L=H-J;u=r('y0');v=r('y1')
  assert H==(1-g-y if rev else x-g) and J==3*H/2
  m=[r('m'+str(i)) for i in range(5)]
  vxi=v-J*u;vzi=H*u-v
  def D(h,j):return h*(h*h-2*g*h+B-g*g)*(h-j)
  def M(j):return m[4]-(2*g+j)*m[3]+(2*g*j+B-g*g)*m[2]-(B-g*g)*j*m[1]
  def k(h):return g*g+2*g*h-h*h
  def q(h,j,read):
   n=M(j)*L;assert n*n.inv()==1
   return k(h)+2*D(h,j)*read/n
  qq=[g*g,B,q(H,J,vxi),q(J,H,vzi)];knot=lambda h:1-g-h if rev else g+h
  factor=([1-4*g+2*g*g+B,4*g-2,E(1)] if rev else [2*g*g+B,-4*g,E(1)])
  fs=[lin(knot(0)),factor,lin(knot(H)),lin(knot(J))];return fs,qq,[(M(J)*L).inv(),(M(H)*(-L)).inv()]
 def interp(fs,w):
  F=[E(1)];r=[]
  for v,t in zip(fs,w):
   b=div(F,v)[1];gg,ii,_=xgcd(b,v);assert gg==[E(1)]
   u=div(mul(ii,sub([t],div(r,v)[1])),v)[1]
   r=add(r,mul(F,u));F=mul(F,v)
  assert len(F)==11 and F[-1]==1 and len(r)<=10
  for v,t in zip(fs,w):assert div(r,v)[1]==trim([t])
  return F,r
 def minors(rows,ids):
  from itertools import permutations
  r=[]
  for pp in permutations(range(3)):
   t=[E((-1)**sum(p>q for i,p in enumerate(pp) for q in pp[i+1:]))]
   for i,j in enumerate(pp):t=mul(t,rows[ids[i]][j])
   r=add(r,t)
  return r
 def bits(w):return max([0]+[max(int(v.p).bit_length(),int(v.q).bit_length()) for u in w for c in (u.a,u.b) for v in c])
 for zeroR in [True,False]:
  fs,qr,mi=side(False,False);ts,qs,ni=side(True,zeroR)
  P,e=interp(fs+ts,qr+[E()]*4);p,r=interp(fs+ts,[E()]*4+qs);assert p==P
  initE,initR=e,r
  def window(poly):
   poly=poly+[E()]*(10-len(poly));return [poly[8],poly[9],sum((poly[i]/(i+1) for i in range(8)),E())]
  rows=[]
  for k in range(4):
   rows.append([[s,t] for s,t in zip(window(e),window(r))])
   e=div([E()]+e,P)[1];r=div([E()]+r,P)[1]
  A=minors(rows,[0,1,2]);B=minors(rows,[0,1,3]);gg,Q1,Q2=xgcd(A,B)
  assert gg==[E(1)] and add(mul(Q1,A),mul(Q2,B))==[E(1)]
  mm=[len(A)-1,len(B)-1]
  assert mm==([1,1] if zeroR else [3,3])
  records.append(dict(d=d,zeroR=zeroR,early=enc(qr),late=enc(qs),mi=enc(mi),ni=enc(ni),hull=enc(P),E=enc(initE),R=enc(initR),rows=[[enc(q) for q in row] for row in rows],A=enc(A),B=enc(B),U=enc(Q1),V=enc(Q2)))
  print('d',d,'signed-zero' if zeroR else 'signed-live','degrees',mm,'Bezout degrees',len(Q1)-1,len(Q2)-1,'max interpolation/moments/dets/Bezout coefficient bits',bits(e+r),max(bits(l) for row in rows for l in row),bits(A+B),bits(Q1+Q2),flush=True)

data=(json.dumps(records,sort_keys=True,separators=(',',':'))+'\n').encode()
print('full original witness bytes',len(data),'SHA256',hashlib.sha256(data).hexdigest())
if a.output:
 with a.output.open('wb') as target:
  with gzip.GzipFile(filename='',mode='wb',mtime=0,fileobj=target) as f:f.write(data)
